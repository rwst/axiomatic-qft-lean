import QFT.Envelope.Core.SpacelikeExtension
import Mathlib.LinearAlgebra.Matrix.Adjugate

open scoped Topology BigOperators
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private def diffBasis4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, -1, 0, 0; 0, 1, -1, 0; 0, 0, 1, -1; 1, 1, 1, 1]

private lemma det_diffBasis4 : diffBasis4.det = 4 := by
  have hM0 : diffBasis4.submatrix Fin.succ (Fin.succAbove 0) =
      !![1, -1, 0; 0, 1, -1; 1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diffBasis4]
  have hM1 : diffBasis4.submatrix Fin.succ (Fin.succAbove 1) =
      !![0, -1, 0; 0, 1, -1; 1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diffBasis4, Fin.succAbove]
  let M0 : Matrix (Fin 3) (Fin 3) ℂ := !![1, -1, 0; 0, 1, -1; 1, 1, 1]
  have h0 : (diffBasis4.submatrix Fin.succ (Fin.succAbove 0)).det = 3 := by
    rw [hM0]; change M0.det = 3; rw [Matrix.det_fin_three]
    have e00 : M0 0 0 = 1 := rfl
    have e01 : M0 0 1 = -1 := rfl
    have e02 : M0 0 2 = 0 := rfl
    have e10 : M0 1 0 = 0 := rfl
    have e11 : M0 1 1 = 1 := rfl
    have e12 : M0 1 2 = -1 := rfl
    have e20 : M0 2 0 = 1 := rfl
    have e21 : M0 2 1 = 1 := rfl
    have e22 : M0 2 2 = 1 := rfl
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]; norm_num
  let M1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; 0, 1, -1; 1, 1, 1]
  have h1 : (diffBasis4.submatrix Fin.succ (Fin.succAbove 1)).det = 1 := by
    rw [hM1]; change M1.det = 1; rw [Matrix.det_fin_three]
    have e00 : M1 0 0 = 0 := rfl
    have e01 : M1 0 1 = -1 := rfl
    have e02 : M1 0 2 = 0 := rfl
    have e10 : M1 1 0 = 0 := rfl
    have e11 : M1 1 1 = 1 := rfl
    have e12 : M1 1 2 = -1 := rfl
    have e20 : M1 2 0 = 1 := rfl
    have e21 : M1 2 1 = 1 := rfl
    have e22 : M1 2 2 = 1 := rfl
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]; norm_num
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h00 : diffBasis4 0 0 = 1 := by simp [diffBasis4]
  have h01 : diffBasis4 0 1 = -1 := by simp [diffBasis4]
  have h02 : diffBasis4 0 2 = 0 := by simp [diffBasis4]
  have h03 : diffBasis4 0 3 = 0 := by simp [diffBasis4]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hval3, pow_zero, pow_one,
    h00, h01, h02, h03, h0, h1]
  norm_num

private lemma diffBasis4_mul_inv : diffBasis4 * diffBasis4⁻¹ = 1 :=
  Matrix.mul_nonsing_inv diffBasis4
    (by rw [det_diffBasis4]; exact isUnit_iff_ne_zero.mpr (by norm_num))

private lemma diffBasis4_inv_mul : diffBasis4⁻¹ * diffBasis4 = 1 :=
  Matrix.nonsing_inv_mul diffBasis4
    (by rw [det_diffBasis4]; exact isUnit_iff_ne_zero.mpr (by norm_num))

lemma gramDet4_permInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    gramDet4 (permInv4 π W) = gramDet4 W := by
  obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
  rw [← invariantMap4_perm π z, gramDet4_invariantMap4, gramDet4_invariantMap4]
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if π i = j then 1 else 0
  let M : Matrix (Fin 4) (Fin 4) ℂ := diffBasis4 * P * diffBasis4⁻¹
  let B : Matrix (Fin 3) (Fin 3) ℂ := M.submatrix Fin.castSucc Fin.castSucc
  have hPT_mul : Pᵀ * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Matrix.one_apply]
    have hsum : ∑ k : Fin 4, (if π k = i then (1 : ℂ) else 0) * (if π k = j then 1 else 0) =
        (if π (π.symm i) = i then (1 : ℂ) else 0) * (if π (π.symm i) = j then 1 else 0) := by
      rw [Finset.sum_eq_single (π.symm i)]
      · intro k _ hk
        have hne : π k ≠ i := fun h => hk (by rw [← h, π.symm_apply_apply])
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simpa only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, eq_comm] using hsum
  have hP_det_sq : P.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hPT_mul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  have hM_row3 : ∀ j : Fin 4, M 3 j = if (3 : Fin 4) = j then 1 else 0 := by
    intro j
    have hSP : ∀ k : Fin 4, (diffBasis4 * P) 3 k = diffBasis4 3 k := by
      intro k
      simp only [Matrix.mul_apply, P, Matrix.of_apply]
      have h1 : ∀ i : Fin 4, diffBasis4 3 i = 1 := fun i => by
        fin_cases i <;> simp [diffBasis4]
      simp_rw [h1, one_mul]
      have hsum : ∑ i : Fin 4, (if π i = k then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (π.symm k)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        · intro i _ hi
          have hne : π i ≠ k := fun h => hi (by rw [← h, π.symm_apply_apply])
          simp only [hne, ↓reduceIte]
        · intro h
          exact absurd (Finset.mem_univ _) h
      exact hsum
    dsimp [M]
    rw [Matrix.mul_apply]
    simp_rw [hSP]
    have h_inv := congrFun (congrFun diffBasis4_mul_inv 3) j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h_inv
  have hM_det : M.det = B.det := by
    rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
    have h0 : M 3 0 = 0 := by rw [hM_row3]; simp
    have h1 : M 3 1 = 0 := by rw [hM_row3]; simp
    have h2 : M 3 2 = 0 := by rw [hM_row3]; simp
    have h3 : M 3 3 = 1 := by rw [hM_row3]; simp
    rw [h0, h1, h2, h3]
    simp only [mul_zero, zero_mul, zero_add]
    have hpow : (-1 : ℂ) ^ (((3 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ)) = 1 := by norm_num
    rw [hpow, one_mul, one_mul]
    refine congrArg (Matrix.det : Matrix (Fin 3) (Fin 3) ℂ → ℂ) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB_det_sq : B.det ^ 2 = 1 := by
    have hdetM : M.det = P.det := by
      dsimp [M]
      rw [Matrix.det_mul, Matrix.det_mul]
      have h_inv_det : diffBasis4.det * diffBasis4⁻¹.det = 1 := by
        rw [← Matrix.det_mul, diffBasis4_mul_inv, Matrix.det_one]
      calc (diffBasis4.det * P.det) * diffBasis4⁻¹.det
          = P.det * (diffBasis4.det * diffBasis4⁻¹.det) := by ring
        _ = P.det := by rw [h_inv_det, mul_one]
    rw [← hM_det, hdetM]
    exact hP_det_sq
  have hdiff_act : ∀ (a : Fin 3) (μ : Fin 4),
      diffTuple4 (z ∘ π) a μ = ∑ b : Fin 3, B a b * diffTuple4 z b μ := by
    intro a μ
    let v : Fin 4 → ℂ := fun i => z i μ
    have hPv : P *ᵥ v = fun i => z (π i) μ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, v]
      rw [Finset.sum_eq_single (π i)]
      · simp only [↓reduceIte, one_mul]
      · intro j _ hj
        simp only [Ne.symm hj, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hSv : ∀ (w : Fin 4 → Fin 4 → ℂ) (c : Fin 3),
        (diffBasis4 *ᵥ (fun i => w i μ)) c.castSucc = diffTuple4 w c μ := by
      intro w c
      fin_cases c <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, diffBasis4, diffTuple4] <;> ring
    have hM_mul : M *ᵥ (diffBasis4 *ᵥ v) = diffBasis4 *ᵥ (P *ᵥ v) := by
      have hM_eq : M * diffBasis4 = diffBasis4 * P := by
        dsimp [M]; rw [Matrix.mul_assoc, diffBasis4_inv_mul, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hM_eq, ← Matrix.mulVec_mulVec]
    have ha := congrFun hM_mul a.castSucc
    rw [hPv] at ha
    change (M *ᵥ (diffBasis4 *ᵥ v)) a.castSucc =
      (diffBasis4 *ᵥ fun i => (z ∘ π) i μ) a.castSucc at ha
    rw [hSv (z ∘ π) a] at ha
    rw [← ha]
    have hM3 : M a.castSucc 3 = 0 := by
      have h_sum_diff : ∑ j : Fin 4, (M * diffBasis4) a.castSucc j = 4 * M a.castSucc 3 := by
        have hm0 : ∀ j : Fin 4, (M * diffBasis4) a.castSucc j =
            ∑ l : Fin 4, M a.castSucc l * diffBasis4 l j := fun j => rfl
        simp_rw [hm0]
        rw [Finset.sum_comm]
        have hcol : ∀ l : Fin 4, ∑ j : Fin 4, M a.castSucc l * diffBasis4 l j =
            if l = 3 then 4 * M a.castSucc 3 else 0 := by
          intro l
          rw [← Finset.mul_sum]
          fin_cases l
          · simp [diffBasis4, Fin.sum_univ_four]
          · simp [diffBasis4, Fin.sum_univ_four]
          · simp [diffBasis4, Fin.sum_univ_four]
          · simp [diffBasis4, Fin.sum_univ_four]; ring
        simp_rw [hcol]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h_sum_rhs : ∑ j : Fin 4, (diffBasis4 * P) a.castSucc j = 0 := by
        have h_row : ∀ j : Fin 4, (diffBasis4 * P) a.castSucc j =
            ∑ k : Fin 4, diffBasis4 a.castSucc k * (if π k = j then 1 else 0) :=
          fun j => rfl
        simp_rw [h_row]
        rw [Finset.sum_comm]
        have h1 : ∀ k : Fin 4, ∑ j : Fin 4,
            diffBasis4 a.castSucc k * (if π k = j then (1 : ℂ) else 0) =
              diffBasis4 a.castSucc k := by
          intro k
          rw [Finset.sum_eq_single (π k)]
          · simp only [↓reduceIte, mul_one]
          · intro j _ hj; simp only [Ne.symm hj, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]
        fin_cases a <;> simp [diffBasis4, Fin.sum_univ_four]
      have h4 : (4 : ℂ) * M a.castSucc 3 = 0 := by
        rw [← h_sum_diff]
        calc ∑ j : Fin 4, (M * diffBasis4) a.castSucc j
            = ∑ j : Fin 4, (diffBasis4 * P) a.castSucc j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hM_eq : M * diffBasis4 = diffBasis4 * P := by
                dsimp [M]; rw [Matrix.mul_assoc, diffBasis4_inv_mul, Matrix.mul_one]
              rw [hM_eq]
          _ = 0 := h_sum_rhs
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
    change ∑ j : Fin 4, M a.castSucc j * (diffBasis4 *ᵥ v) j = _
    rw [Fin.sum_univ_four, hM3, zero_mul, add_zero]
    have h_rhs : (∑ b : Fin 3, B a b * diffTuple4 z b μ) =
        B a 0 * diffTuple4 z 0 μ + B a 1 * diffTuple4 z 1 μ + B a 2 * diffTuple4 z 2 μ :=
      Fin.sum_univ_three _
    rw [h_rhs, ← hSv z 0, ← hSv z 1, ← hSv z 2]
    rfl
  have hG_eq : gramMatrix4 (z ∘ π) = B * gramMatrix4 z * Bᵀ := by
    ext a b
    dsimp [gramMatrix4]
    have ha : diffTuple4 (z ∘ π) a = ∑ c : Fin 3, B a c • diffTuple4 z c := by
      ext μ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hdiff_act a μ
    have hb : diffTuple4 (z ∘ π) b = ∑ d : Fin 3, B b d • diffTuple4 z d := by
      ext μ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hdiff_act b μ
    rw [ha, hb]
    have hbil_sum_l : ∀ (c : Fin 3 → ℂ) (u : Fin 3 → Fin 4 → ℂ) (w : Fin 4 → ℂ),
        complexMinkowskiBilin (∑ k : Fin 3, c k • u k) w =
          ∑ k : Fin 3, c k * complexMinkowskiBilin (u k) w := by
      intro c u w
      simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => mul_assoc _ _ _
    have hbil_sum_r : ∀ (c : Fin 3 → ℂ) (u : Fin 4 → ℂ) (w : Fin 3 → Fin 4 → ℂ),
        complexMinkowskiBilin u (∑ k : Fin 3, c k • w k) =
          ∑ k : Fin 3, c k * complexMinkowskiBilin u (w k) := by
      intro c u w
      simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have h1 : ∀ μ : Fin 4, ∑ ν : Fin 4, minkowskiMetric μ ν * ∑ k : Fin 3, c k * w k ν =
          ∑ k : Fin 3, c k * ∑ ν : Fin 4, minkowskiMetric μ ν * w k ν := by
        intro μ
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun ν _ => by ring
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hbil_sum_l]
    simp_rw [hbil_sum_r, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by
      simp only [Matrix.of_apply]
      ring
  rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc (B.det * (gramMatrix4 z).det) * B.det
      = B.det ^ 2 * (gramMatrix4 z).det := by ring
    _ = (gramMatrix4 z).det := by rw [hB_det_sq, one_mul]

private def parityProj4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ :=
  (1 / 2 : ℂ) • (1 + Matrix.of (fun α β => Tm R 4 (-1, -1) α β))

private lemma tm_neg_one_neg_one_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) :
    Matrix.of (fun α β => Tm R 4 (-1, -1) α β) *
      Matrix.of (fun α β => Tm R 4 (-1, -1) α β) = 1 := by
  ext α β
  rw [Matrix.mul_apply]
  have h1 : ∀ γ : Fin 4 → ι,
      Matrix.of (fun a b => Tm R 4 (-1, -1) a b) α γ *
        Matrix.of (fun a b => Tm R 4 (-1, -1) a b) γ β =
      Tm R 4 (-1, -1) α γ * Tm R 4 (-1, -1) γ β := fun _ => rfl
  simp_rw [h1, ← Tm_mul]
  have hsq : ((-1 : SL2C), (-1 : SL2C)) * ((-1 : SL2C), (-1 : SL2C)) = 1 := by
    refine Prod.ext ?_ ?_ <;>
    · apply Subtype.ext
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hsq, Tm_one]
  rfl

private lemma parityProj4_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) :
    parityProj4 R * parityProj4 R = parityProj4 R := by
  let T : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ := Matrix.of (fun α β => Tm R 4 (-1, -1) α β)
  have hT2 : T * T = 1 := tm_neg_one_neg_one_sq R
  change ((1 / 2 : ℂ) • (1 + T)) * ((1 / 2 : ℂ) • (1 + T)) = (1 / 2 : ℂ) • (1 + T)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext α β
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hT2, smul_eq_mul]
  ring

private lemma parityProj4_mulVec_of_permutedExtendedTube {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E))
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube 4) :
    parityProj4 R *ᵥ (fun α => wightmanPermutedTubeExt R W η E 4 α z) =
      fun α => wightmanPermutedTubeExt R W η E 4 α z := by
  have h_phi : spinorPhi ((-1 : SL2C), (-1 : SL2C)) = 1 := by
    rw [Geometry.PolarDecomposition.spinorPhi_neg_neg (1 : SL2C) (1 : SL2C)]
    exact map_one spinorPhi
  ext α
  have hcov := wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm (-1, -1) α hz
  have h1 : (1 : SpecialSpecialComplexLorentzGroup) • z = z := by
    ext i μ
    change ((1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ z i) μ = z i μ
    rw [Matrix.one_mulVec]
  rw [h_phi, h1] at hcov
  change (∑ β : Fin 4 → ι, ((1 / 2 : ℂ) * ((1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) α β +
    Tm R 4 (-1, -1) α β)) * wightmanPermutedTubeExt R W η E 4 β z) = _
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
  rw [← Finset.mul_sum]
  have hsum : ∑ β : Fin 4 → ι, Tm R 4 (-1, -1) α β * wightmanPermutedTubeExt R W η E 4 β z =
      wightmanPermutedTubeExt R W η E 4 α z := by
    dsimp [Tm]
    exact hcov.symm
  rw [hsum]
  ring

private def sl2cInvMat4 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma sl2cInvMat4_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cInvMat4 (M + N) = sl2cInvMat4 M + sl2cInvMat4 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2cInvMat4, add_comm]

private lemma mat2_mul_sl2cInvMat4 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M * sl2cInvMat4 M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cInvMat4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2cInvMat4_mul_mat2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cInvMat4 M * M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cInvMat4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2c_inv_coe4 (A : SL2C) : (A⁻¹).1 = sl2cInvMat4 A.1 := by
  have h1 : A.1 * (A⁻¹).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : sl2cInvMat4 A.1 * A.1 = 1 := by
    rw [sl2cInvMat4_mul_mat2, A.2, one_smul]
  calc (A⁻¹).1 = 1 * (A⁻¹).1 := (Matrix.one_mul _).symm
    _ = (sl2cInvMat4 A.1 * A.1) * (A⁻¹).1 := by rw [h2]
    _ = sl2cInvMat4 A.1 * (A.1 * (A⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = sl2cInvMat4 A.1 := by rw [h1, Matrix.mul_one]

private def polyPtMat (A B : Matrix (Fin 2) (Fin 2) ℂ) : PolyVar → ℂ :=
  Sum.elim (fun a => A a.1 a.2) (fun a => B a.1 a.2)

private def degA (m : PolyVar →₀ ℕ) : ℕ :=
  ∑ p : Fin 2 × Fin 2, m (Sum.inl p)

private def degB (m : PolyVar →₀ ℕ) : ℕ :=
  ∑ p : Fin 2 × Fin 2, m (Sum.inr p)

private lemma degA_add (m₁ m₂ : PolyVar →₀ ℕ) : degA (m₁ + m₂) = degA m₁ + degA m₂ := by
  dsimp [degA]
  simp only [Finset.sum_add_distrib]

private lemma degB_add (m₁ m₂ : PolyVar →₀ ℕ) : degB (m₁ + m₂) = degB m₁ + degB m₂ := by
  dsimp [degB]
  simp only [Finset.sum_add_distrib]

private lemma degA_single_inl (p : Fin 2 × Fin 2) : degA (Finsupp.single (Sum.inl p) 1) = 1 := by
  dsimp [degA]
  rw [Finset.sum_eq_single p]
  · simp only [Finsupp.single_eq_same]
  · intro q _ hq
    exact Finsupp.single_eq_of_ne (fun h => hq (Sum.inl.inj h))
  · intro h
    exact absurd (Finset.mem_univ p) h

private lemma degB_single_inl (p : Fin 2 × Fin 2) : degB (Finsupp.single (Sum.inl p) 1) = 0 := by
  dsimp [degB]
  refine Finset.sum_eq_zero fun q _ => ?_
  exact Finsupp.single_eq_of_ne (by simp)

private lemma degA_single_inr (p : Fin 2 × Fin 2) : degA (Finsupp.single (Sum.inr p) 1) = 0 := by
  dsimp [degA]
  refine Finset.sum_eq_zero fun q _ => ?_
  exact Finsupp.single_eq_of_ne (by simp)

private lemma degB_single_inr (p : Fin 2 × Fin 2) : degB (Finsupp.single (Sum.inr p) 1) = 1 := by
  dsimp [degB]
  rw [Finset.sum_eq_single p]
  · simp only [Finsupp.single_eq_same]
  · intro q _ hq
    exact Finsupp.single_eq_of_ne (fun h => hq (Sum.inr.inj h))
  · intro h
    exact absurd (Finset.mem_univ p) h

private def IsBihomogeneous (dA dB : ℕ) (P : MvPolynomial PolyVar ℂ) : Prop :=
  ∀ m ∈ P.support, degA m = dA ∧ degB m = dB

private lemma isBihomogeneous_zero (dA dB : ℕ) : IsBihomogeneous dA dB 0 := by
  intro m hm
  simp only [MvPolynomial.support_zero, Finset.notMem_empty] at hm

private lemma isBihomogeneous_add {dA dB : ℕ} {P Q : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous dA dB P) (hQ : IsBihomogeneous dA dB Q) :
    IsBihomogeneous dA dB (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma isBihomogeneous_sum {dA dB : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → MvPolynomial PolyVar ℂ) (hf : ∀ i ∈ s, IsBihomogeneous dA dB (f i)) :
    IsBihomogeneous dA dB (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isBihomogeneous_zero dA dB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBihomogeneous_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isBihomogeneous_mul {dA₁ dB₁ dA₂ dB₂ : ℕ} {P Q : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous dA₁ dB₁ P) (hQ : IsBihomogeneous dA₂ dB₂ Q) :
    IsBihomogeneous (dA₁ + dA₂) (dB₁ + dB₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hP m₁ hm₁
  have h2 := hQ m₂ hm₂
  exact ⟨by rw [degA_add, h1.1, h2.1], by rw [degB_add, h1.2, h2.2]⟩

private lemma isBihomogeneous_pow {dA dB : ℕ} {P : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous dA dB P) (k : ℕ) :
    IsBihomogeneous (k * dA) (k * dB) (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, zero_mul]
    intro m hm
    have hm0 : m = 0 := by
      have hsub : (1 : MvPolynomial PolyVar ℂ) = MvPolynomial.C 1 := rfl
      rw [hsub, MvPolynomial.support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      exact hm
    subst hm0
    exact ⟨by simp [degA], by simp [degB]⟩
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact isBihomogeneous_mul ih hP

private lemma eval_monomial_smul (m : PolyVar →₀ ℕ) (c cA cB : ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat (cA • A) (cB • B)) (MvPolynomial.monomial m c) =
      cA ^ degA m * cB ^ degB m *
        MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m c) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (m.prod fun x e => polyPtMat (cA • A) (cB • B) x ^ e) =
      cA ^ degA m * cB ^ degB m * (m.prod fun x e => polyPtMat A B x ^ e) := by
    have hpowA : cA ^ degA m = ∏ p : Fin 2 × Fin 2, cA ^ m (Sum.inl p) := by
      dsimp [degA]
      rw [Finset.prod_pow_eq_pow_sum]
    have hpowB : cB ^ degB m = ∏ p : Fin 2 × Fin 2, cB ^ m (Sum.inr p) := by
      dsimp [degB]
      rw [Finset.prod_pow_eq_pow_sum]
    have hm_split : ∀ f : PolyVar → ℂ,
        (m.prod fun x e => f x ^ e) =
          (∏ p : Fin 2 × Fin 2, f (Sum.inl p) ^ m (Sum.inl p)) *
            (∏ p : Fin 2 × Fin 2, f (Sum.inr p) ^ m (Sum.inr p)) := by
      intro f
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
      exact Fintype.prod_sum_type fun x => f x ^ m x
    rw [hm_split, hm_split, hpowA, hpowB]
    have hA : (∏ p : Fin 2 × Fin 2, polyPtMat (cA • A) (cB • B) (Sum.inl p) ^ m (Sum.inl p)) =
        (∏ p : Fin 2 × Fin 2, cA ^ m (Sum.inl p)) *
          (∏ p : Fin 2 × Fin 2, polyPtMat A B (Sum.inl p) ^ m (Sum.inl p)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [polyPtMat, Sum.elim_inl, Matrix.smul_apply, smul_eq_mul, mul_pow]
    have hB : (∏ p : Fin 2 × Fin 2, polyPtMat (cA • A) (cB • B) (Sum.inr p) ^ m (Sum.inr p)) =
        (∏ p : Fin 2 × Fin 2, cB ^ m (Sum.inr p)) *
          (∏ p : Fin 2 × Fin 2, polyPtMat A B (Sum.inr p) ^ m (Sum.inr p)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [polyPtMat, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul, mul_pow]
    rw [hA, hB]
    ring
  rw [hprod]
  ring

private lemma isBihomogeneous_eval_smul {dA dB : ℕ} {P : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous dA dB P) (cA cB : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat (cA • A) (cB • B)) P =
      cA ^ dA * cB ^ dB * MvPolynomial.eval (polyPtMat A B) P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hP m hm
  rw [eval_monomial_smul, hdeg.1, hdeg.2]

private def detAPoly : MvPolynomial PolyVar ℂ :=
  MvPolynomial.X (Sum.inl (0, 0)) * MvPolynomial.X (Sum.inl (1, 1)) -
    MvPolynomial.X (Sum.inl (0, 1)) * MvPolynomial.X (Sum.inl (1, 0))

private def detBPoly : MvPolynomial PolyVar ℂ :=
  MvPolynomial.X (Sum.inr (0, 0)) * MvPolynomial.X (Sum.inr (1, 1)) -
    MvPolynomial.X (Sum.inr (0, 1)) * MvPolynomial.X (Sum.inr (1, 0))

private lemma isBihomogeneous_X_inl (p : Fin 2 × Fin 2) :
    IsBihomogeneous 1 0 (MvPolynomial.X (R := ℂ) (Sum.inl p)) := by
  intro m hm
  have h_eq : m = Finsupp.single (Sum.inl p) 1 := by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    exact hm
  subst h_eq
  exact ⟨degA_single_inl p, degB_single_inl p⟩

private lemma isBihomogeneous_X_inr (p : Fin 2 × Fin 2) :
    IsBihomogeneous 0 1 (MvPolynomial.X (R := ℂ) (Sum.inr p)) := by
  intro m hm
  have h_eq : m = Finsupp.single (Sum.inr p) 1 := by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    exact hm
  subst h_eq
  exact ⟨degA_single_inr p, degB_single_inr p⟩

private lemma mvPoly_support_C_mul_subset (c : ℂ) (P : MvPolynomial PolyVar ℂ) :
    (MvPolynomial.C c * P).support ⊆ P.support := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Finsupp.support_smul

private lemma isBihomogeneous_detAPoly : IsBihomogeneous 2 0 detAPoly := by
  dsimp [detAPoly]
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (MvPolynomial.X (Sum.inl (0, 1) : PolyVar) *
    MvPolynomial.X (Sum.inl (1, 0) : PolyVar)), MvPolynomial.smul_eq_C_mul]
  refine isBihomogeneous_add
    (isBihomogeneous_mul (isBihomogeneous_X_inl (0, 0)) (isBihomogeneous_X_inl (1, 1))) ?_
  intro m hm
  have hm' : m ∈ (MvPolynomial.X (R := ℂ) (Sum.inl (0, 1) : PolyVar) *
      MvPolynomial.X (R := ℂ) (Sum.inl (1, 0) : PolyVar)).support :=
    mvPoly_support_C_mul_subset (-1 : ℂ) _ hm
  exact isBihomogeneous_mul (isBihomogeneous_X_inl (0, 1)) (isBihomogeneous_X_inl (1, 0)) m hm'

private lemma isBihomogeneous_detBPoly : IsBihomogeneous 0 2 detBPoly := by
  dsimp [detBPoly]
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (MvPolynomial.X (Sum.inr (0, 1) : PolyVar) *
    MvPolynomial.X (Sum.inr (1, 0) : PolyVar)), MvPolynomial.smul_eq_C_mul]
  refine isBihomogeneous_add
    (isBihomogeneous_mul (isBihomogeneous_X_inr (0, 0)) (isBihomogeneous_X_inr (1, 1))) ?_
  intro m hm
  have hm' : m ∈ (MvPolynomial.X (R := ℂ) (Sum.inr (0, 1) : PolyVar) *
      MvPolynomial.X (R := ℂ) (Sum.inr (1, 0) : PolyVar)).support :=
    mvPoly_support_C_mul_subset (-1 : ℂ) _ hm
  exact isBihomogeneous_mul (isBihomogeneous_X_inr (0, 1)) (isBihomogeneous_X_inr (1, 0)) m hm'

private lemma eval_detAPoly (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat A B) detAPoly = A.det := by
  dsimp [detAPoly]
  rw [map_sub, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X,
    MvPolynomial.eval_X, Matrix.det_fin_two]
  rfl

private lemma eval_detBPoly (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat A B) detBPoly = B.det := by
  dsimp [detBPoly]
  rw [map_sub, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X,
    MvPolynomial.eval_X, Matrix.det_fin_two]
  rfl

private def sl2cInvSubstPoly : PolyVar → MvPolynomial PolyVar ℂ
  | Sum.inl (0, 0) => MvPolynomial.X (Sum.inl (1, 1))
  | Sum.inl (0, 1) => -MvPolynomial.X (Sum.inl (0, 1))
  | Sum.inl (1, 0) => -MvPolynomial.X (Sum.inl (1, 0))
  | Sum.inl (1, 1) => MvPolynomial.X (Sum.inl (0, 0))
  | Sum.inr (0, 0) => MvPolynomial.X (Sum.inr (1, 1))
  | Sum.inr (0, 1) => -MvPolynomial.X (Sum.inr (0, 1))
  | Sum.inr (1, 0) => -MvPolynomial.X (Sum.inr (1, 0))
  | Sum.inr (1, 1) => MvPolynomial.X (Sum.inr (0, 0))

private lemma eval_sl2cInvSubstPoly (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : PolyVar) :
    MvPolynomial.eval (polyPtMat A B) (sl2cInvSubstPoly v) =
      polyPtMat (sl2cInvMat4 A) (sl2cInvMat4 B) v := by
  rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;>
    simp [sl2cInvSubstPoly, polyPtMat, sl2cInvMat4]

private lemma mvPoly_eval_bind₁ (f : PolyVar → MvPolynomial PolyVar ℂ) (x : PolyVar → ℂ)
    (P : MvPolynomial PolyVar ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun v => MvPolynomial.eval x (f v)) P :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) x f P

private def dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) : MvPolynomial PolyVar ℂ :=
  MvPolynomial.bind₁ sl2cInvSubstPoly
    (∏ i : Fin 4, Classical.choose (R.polynomial (β i) (α i)))

private lemma eval_dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) (g : SL2C × SL2C) :
    MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (dualPoly R α β) = Tm R 4 g⁻¹ β α := by
  dsimp [dualPoly]
  rw [mvPoly_eval_bind₁]
  have h_pt : (fun v => MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (sl2cInvSubstPoly v)) =
      polyPt g⁻¹ := by
    ext v
    rw [eval_sl2cInvSubstPoly]
    change polyPtMat (sl2cInvMat4 g.1.1) (sl2cInvMat4 g.2.1) v = polyPtMat (g.1⁻¹).1 (g.2⁻¹).1 v
    rw [sl2c_inv_coe4 g.1, sl2c_inv_coe4 g.2]
  rw [h_pt, map_prod]
  dsimp [Tm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hspec := Classical.choose_spec (R.polynomial (β i) (α i))
  change _ = R.σ (g.1⁻¹, g.2⁻¹) (β i) (α i)
  exact (hspec (g.1⁻¹, g.2⁻¹)).symm

private def evenTotalPart (P : MvPolynomial PolyVar ℂ) : MvPolynomial PolyVar ℂ :=
  ∑ m ∈ P.support.filter (fun m => Even (degA m + degB m)),
    MvPolynomial.monomial m (P.coeff m)

private lemma eval_evenTotalPart (P : MvPolynomial PolyVar ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat A B) (evenTotalPart P) =
      (1 / 2 : ℂ) *
        (MvPolynomial.eval (polyPtMat A B) P + MvPolynomial.eval (polyPtMat (-A) (-B)) P) := by
  have hneg : polyPtMat (-A) (-B) = polyPtMat ((-1 : ℂ) • A) ((-1 : ℂ) • B) := by
    ext v
    rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [polyPtMat]
  dsimp [evenTotalPart]
  rw [map_sum]
  conv_rhs =>
    rw [P.as_sum, map_sum, map_sum]
  rw [hneg]
  have hneg_term : ∀ m : PolyVar →₀ ℕ,
      MvPolynomial.eval (polyPtMat ((-1 : ℂ) • A) ((-1 : ℂ) • B))
          (MvPolynomial.monomial m (P.coeff m)) =
        (-1 : ℂ) ^ (degA m + degB m) *
          MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m (P.coeff m)) := by
    intro m
    rw [eval_monomial_smul, pow_add]
  simp_rw [hneg_term, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not P.support (fun m => Even (degA m + degB m))]
  have h_even_sum : ∑ m ∈ P.support.filter (fun m => Even (degA m + degB m)),
      (1 / 2 : ℂ) * (MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m (P.coeff m)) +
        (-1 : ℂ) ^ (degA m + degB m) *
          MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m (P.coeff m))) =
      ∑ m ∈ P.support.filter (fun m => Even (degA m + degB m)),
        MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m (P.coeff m)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hm).2
    have hpow : (-1 : ℂ) ^ (degA m + degB m) = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [hpow]
    ring
  have h_odd_sum : ∑ m ∈ P.support.filter (fun m => ¬ Even (degA m + degB m)),
      (1 / 2 : ℂ) * (MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m (P.coeff m)) +
        (-1 : ℂ) ^ (degA m + degB m) *
          MvPolynomial.eval (polyPtMat A B) (MvPolynomial.monomial m (P.coeff m))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hodd : Odd (degA m + degB m) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ := hodd
    have hpow : (-1 : ℂ) ^ (degA m + degB m) = -1 := by
      rw [hk, pow_add, pow_mul, pow_one]
      norm_num
    rw [hpow]
    ring
  rw [h_even_sum, h_odd_sum, add_zero]

private def evenEvenPart (P : MvPolynomial PolyVar ℂ) : MvPolynomial PolyVar ℂ :=
  ∑ m ∈ P.support.filter (fun m => Even (degA m + degB m) ∧ Even (degA m)),
    MvPolynomial.monomial m (P.coeff m)

private def oddOddPart (P : MvPolynomial PolyVar ℂ) : MvPolynomial PolyVar ℂ :=
  ∑ m ∈ P.support.filter (fun m => Even (degA m + degB m) ∧ ¬ Even (degA m)),
    MvPolynomial.monomial m (P.coeff m)

private lemma evenTotalPart_eq_add (P : MvPolynomial PolyVar ℂ) :
    evenTotalPart P = evenEvenPart P + oddOddPart P := by
  dsimp [evenTotalPart, evenEvenPart, oddOddPart]
  rw [← Finset.sum_filter_add_sum_filter_not
    (P.support.filter (fun m => Even (degA m + degB m))) (fun m => Even (degA m))]
  congr 1 <;> refine congrArg (Finset.sum · _) (by ext m; simp [Finset.mem_filter]; tauto)

private def maxBideg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) : ℕ :=
  Finset.univ.sup fun p : (Fin 4 → ι) × (Fin 4 → ι) =>
    (dualPoly R p.1 p.2).support.sup fun m => degA m + degB m

private lemma degA_le_maxBideg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) {m : PolyVar →₀ ℕ}
    (hm : m ∈ (dualPoly R α β).support) : degA m ≤ maxBideg R := by
  let f : (Fin 4 → ι) × (Fin 4 → ι) → ℕ :=
    fun p => (dualPoly R p.1 p.2).support.sup fun m => degA m + degB m
  have h1 : degA m ≤ degA m + degB m := Nat.le_add_right _ _
  have h2 : degA m + degB m ≤ f (α, β) :=
    @Finset.le_sup _ _ _ _ (dualPoly R α β).support (fun m => degA m + degB m) m hm
  have h3 : f (α, β) ≤ maxBideg R :=
    @Finset.le_sup _ _ _ _ Finset.univ f (α, β) (Finset.mem_univ (α, β))
  exact h1.trans (h2.trans h3)

private lemma degB_le_maxBideg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) {m : PolyVar →₀ ℕ}
    (hm : m ∈ (dualPoly R α β).support) : degB m ≤ maxBideg R := by
  let f : (Fin 4 → ι) × (Fin 4 → ι) → ℕ :=
    fun p => (dualPoly R p.1 p.2).support.sup fun m => degA m + degB m
  have h1 : degB m ≤ degA m + degB m := Nat.le_add_left _ _
  have h2 : degA m + degB m ≤ f (α, β) :=
    @Finset.le_sup _ _ _ _ (dualPoly R α β).support (fun m => degA m + degB m) m hm
  have h3 : f (α, β) ≤ maxBideg R :=
    @Finset.le_sup _ _ _ _ Finset.univ f (α, β) (Finset.mem_univ (α, β))
  exact h1.trans (h2.trans h3)

private def q0Hom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) : MvPolynomial PolyVar ℂ :=
  let K := maxBideg R
  ∑ m ∈ (dualPoly R α β).support.filter (fun m => Even (degA m + degB m) ∧ Even (degA m)),
    MvPolynomial.monomial m ((dualPoly R α β).coeff m) *
      detAPoly ^ (K - degA m / 2) * detBPoly ^ (K - degB m / 2)

private def q1Hom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) : MvPolynomial PolyVar ℂ :=
  let K := maxBideg R
  ∑ m ∈ (dualPoly R α β).support.filter (fun m => Even (degA m + degB m) ∧ ¬ Even (degA m)),
    MvPolynomial.monomial m ((dualPoly R α β).coeff m) *
      detAPoly ^ (K - degA m / 2) * detBPoly ^ (K - degB m / 2)

private lemma isBihomogeneous_q0Hom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) :
    IsBihomogeneous (2 * maxBideg R) (2 * maxBideg R) (q0Hom R α β) := by
  refine isBihomogeneous_sum _ _ fun m hm => ?_
  rcases Finset.mem_filter.mp hm with ⟨hm_supp, htot, hA⟩
  have hB : Even (degB m) := (Nat.even_add.mp htot).mp hA
  have hleA : degA m / 2 ≤ maxBideg R :=
    (Nat.div_le_self _ 2).trans (degA_le_maxBideg R α β hm_supp)
  have hleB : degB m / 2 ≤ maxBideg R :=
    (Nat.div_le_self _ 2).trans (degB_le_maxBideg R α β hm_supp)
  have hA2 : 2 * (degA m / 2) = degA m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hA)
  have hB2 : 2 * (degB m / 2) = degB m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hB)
  have hm_bi : IsBihomogeneous (degA m) (degB m)
      (MvPolynomial.monomial m ((dualPoly R α β).coeff m)) := by
    intro m' hm'
    have h_eq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
    subst h_eq
    exact ⟨rfl, rfl⟩
  have h_mul1 := isBihomogeneous_mul hm_bi
    (isBihomogeneous_pow isBihomogeneous_detAPoly (maxBideg R - degA m / 2))
  have h_mul2 := isBihomogeneous_mul h_mul1
    (isBihomogeneous_pow isBihomogeneous_detBPoly (maxBideg R - degB m / 2))
  have hd1 : degA m + (maxBideg R - degA m / 2) * 2 + (maxBideg R - degB m / 2) * 0 =
      2 * maxBideg R := by omega
  have hd2 : degB m + (maxBideg R - degA m / 2) * 0 + (maxBideg R - degB m / 2) * 2 =
      2 * maxBideg R := by omega
  rwa [hd1, hd2] at h_mul2

private lemma isBihomogeneous_q1Hom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) :
    IsBihomogeneous (2 * maxBideg R + 1) (2 * maxBideg R + 1) (q1Hom R α β) := by
  refine isBihomogeneous_sum _ _ fun m hm => ?_
  rcases Finset.mem_filter.mp hm with ⟨hm_supp, htot, hnA⟩
  have hA_odd : Odd (degA m) := Nat.not_even_iff_odd.mp hnA
  have hB_odd : Odd (degB m) := by
    by_contra hnB
    have hB_ev : Even (degB m) := Nat.not_odd_iff_even.mp hnB
    exact hnA ((Nat.even_add.mp htot).mpr hB_ev)
  have hleA : degA m / 2 ≤ maxBideg R :=
    (Nat.div_le_self _ 2).trans (degA_le_maxBideg R α β hm_supp)
  have hleB : degB m / 2 ≤ maxBideg R :=
    (Nat.div_le_self _ 2).trans (degB_le_maxBideg R α β hm_supp)
  have hA2 : 2 * (degA m / 2) + 1 = degA m := by
    rcases hA_odd with ⟨k, hk⟩; omega
  have hB2 : 2 * (degB m / 2) + 1 = degB m := by
    rcases hB_odd with ⟨k, hk⟩; omega
  have hm_bi : IsBihomogeneous (degA m) (degB m)
      (MvPolynomial.monomial m ((dualPoly R α β).coeff m)) := by
    intro m' hm'
    have h_eq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
    subst h_eq
    exact ⟨rfl, rfl⟩
  have h_mul1 := isBihomogeneous_mul hm_bi
    (isBihomogeneous_pow isBihomogeneous_detAPoly (maxBideg R - degA m / 2))
  have h_mul2 := isBihomogeneous_mul h_mul1
    (isBihomogeneous_pow isBihomogeneous_detBPoly (maxBideg R - degB m / 2))
  have hd1 : degA m + (maxBideg R - degA m / 2) * 2 + (maxBideg R - degB m / 2) * 0 =
      2 * maxBideg R + 1 := by omega
  have hd2 : degB m + (maxBideg R - degA m / 2) * 0 + (maxBideg R - degB m / 2) * 2 =
      2 * maxBideg R + 1 := by omega
  rwa [hd1, hd2] at h_mul2

private lemma eval_q0_q1_sl2c {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (α β : Fin 4 → ι) (g : SL2C × SL2C) :
    MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q0Hom R α β) +
      MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q1Hom R α β) =
      ∑ γ : Fin 4 → ι, Tm R 4 g⁻¹ β γ * parityProj4 R γ α := by
  have hdetA : MvPolynomial.eval (polyPtMat g.1.1 g.2.1) detAPoly = 1 := by
    rw [eval_detAPoly, g.1.2]
  have hdetB : MvPolynomial.eval (polyPtMat g.1.1 g.2.1) detBPoly = 1 := by
    rw [eval_detBPoly, g.2.2]
  have hq0 : MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q0Hom R α β) =
      MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (evenEvenPart (dualPoly R α β)) := by
    dsimp [q0Hom, evenEvenPart]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hdetA, hdetB, one_pow, one_pow, mul_one, mul_one]
  have hq1 : MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q1Hom R α β) =
      MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (oddOddPart (dualPoly R α β)) := by
    dsimp [q1Hom, oddOddPart]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hdetA, hdetB, one_pow, one_pow, mul_one, mul_one]
  rw [hq0, hq1, ← map_add, ← evenTotalPart_eq_add, eval_evenTotalPart]
  have hneg1 : -g.1.1 = ((-1 : SL2C) * g.1).1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change _ = (-1 : Matrix (Fin 2) (Fin 2) ℂ) * _
    rw [Matrix.neg_mul, Matrix.one_mul]
  have hneg2 : -g.2.1 = ((-1 : SL2C) * g.2).1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change _ = (-1 : Matrix (Fin 2) (Fin 2) ℂ) * _
    rw [Matrix.neg_mul, Matrix.one_mul]
  have h_pos := eval_dualPoly R α β g
  have h_neg : MvPolynomial.eval (polyPtMat (-g.1.1) (-g.2.1)) (dualPoly R α β) =
      Tm R 4 (((-1 : SL2C), (-1 : SL2C)) * g)⁻¹ β α := by
    have heq := eval_dualPoly R α β (((-1 : SL2C), (-1 : SL2C)) * g)
    change MvPolynomial.eval (polyPtMat (((-1 : SL2C) * g.1).1) (((-1 : SL2C) * g.2).1))
      (dualPoly R α β) = _ at heq
    rw [← heq, hneg1, hneg2]
  rw [h_pos, h_neg, _root_.mul_inv_rev, Tm_mul]
  have h_neg_inv : ((-1 : SL2C), (-1 : SL2C))⁻¹ = ((-1 : SL2C), (-1 : SL2C)) := by
    refine Prod.ext ?_ ?_ <;>
    · apply Subtype.ext
      change ((-1 : SL2C)⁻¹).1 = (-1 : SL2C).1
      rw [sl2c_inv_coe4]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2cInvMat4]
  rw [h_neg_inv]
  have h_p : ∑ γ : Fin 4 → ι, Tm R 4 g⁻¹ β γ * parityProj4 R γ α =
      (1 / 2 : ℂ) * (Tm R 4 g⁻¹ β α +
        ∑ γ : Fin 4 → ι, Tm R 4 g⁻¹ β γ * Tm R 4 (-1, -1) γ α) := by
    have h_left : ∀ γ : Fin 4 → ι, Tm R 4 g⁻¹ β γ * parityProj4 R γ α =
        (1 / 2 : ℂ) * (Tm R 4 g⁻¹ β γ * (1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) γ α +
          Tm R 4 g⁻¹ β γ * Tm R 4 (-1, -1) γ α) := fun γ => by
      change Tm R 4 g⁻¹ β γ * ((1 / 2 : ℂ) *
        ((1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) γ α + Tm R 4 (-1, -1) γ α)) = _
      ring
    simp only [h_left, ← Finset.mul_sum, Finset.sum_add_distrib, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact h_p.symm

private lemma poly_zero_on_matrices_of_det_ne_zero (P : MvPolynomial PolyVar ℂ)
    (hP : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det ≠ 0 → B.det ≠ 0 →
      MvPolynomial.eval (polyPtMat A B) P = 0)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat A B) P = 0 := by
  let pA : Polynomial ℂ :=
    Polynomial.C (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
      Polynomial.C (A 0 0 + A 1 1) * Polynomial.X + Polynomial.X ^ 2
  let pB : Polynomial ℂ :=
    Polynomial.C (B 0 0 * B 1 1 - B 0 1 * B 1 0) +
      Polynomial.C (B 0 0 + B 1 1) * Polynomial.X + Polynomial.X ^ 2
  have hpA_eval : ∀ t : ℂ, pA.eval t = (A + t • 1).det := fun t => by
    rw [Matrix.det_fin_two]
    simp only [pA, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    ring
  have hpB_eval : ∀ t : ℂ, pB.eval t = (B + t • 1).det := fun t => by
    rw [Matrix.det_fin_two]
    simp only [pB, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    ring
  have hpA_ne : pA ≠ 0 := by
    intro h0
    have hcoeff : pA.coeff 2 = 0 := by rw [h0]; simp
    have hc2 : pA.coeff 2 = 1 := by
      simp only [pA, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_X_pow]
      norm_num
    rw [hc2] at hcoeff
    exact one_ne_zero hcoeff
  have hpB_ne : pB ≠ 0 := by
    intro h0
    have hcoeff : pB.coeff 2 = 0 := by rw [h0]; simp
    have hc2 : pB.coeff 2 = 1 := by
      simp only [pB, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_X_pow]
      norm_num
    rw [hc2] at hcoeff
    exact one_ne_zero hcoeff
  let bad : Set ℂ := (pA.roots.toFinset : Set ℂ) ∪ (pB.roots.toFinset : Set ℂ)
  have hbad_fin : bad.Finite :=
    (pA.roots.toFinset.finite_toSet).union (pB.roots.toFinset.finite_toSet)
  let seq : ℕ → ℂ := fun n => (((n : ℝ) + 1)⁻¹ : ℝ)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have h1 : (((m : ℝ) + 1)⁻¹ : ℝ) = ((n : ℝ) + 1)⁻¹ := Complex.ofReal_injective hmn
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h1
    exact Nat.cast_injective (add_right_cancel h2)
  have h_pre_fin : (seq ⁻¹' bad).Finite := hbad_fin.preimage hseq_inj.injOn
  obtain ⟨N0, hN0⟩ := h_pre_fin.bddAbove
  let N : ℕ := N0 + 1
  have hN : ∀ n, seq n ∈ bad → n < N := fun n hn => Nat.lt_succ_of_le (hN0 hn)
  let f : ℂ → ℂ := fun t => MvPolynomial.eval (polyPtMat (A + t • 1) (B + t • 1)) P
  have hf_cont : Continuous f := by
    have h_all : ∀ Q : MvPolynomial PolyVar ℂ,
        Continuous (fun t : ℂ => MvPolynomial.eval (polyPtMat (A + t • 1) (B + t • 1)) Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.eval_C]
        exact continuous_const
      | add Q₁ Q₂ ih₁ ih₂ =>
        simp_rw [map_add]
        exact ih₁.add ih₂
      | mul_X Q₁ v ih₁ =>
        simp only [map_mul, MvPolynomial.eval_X]
        refine ih₁.mul ?_
        rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;>
        · simp only [polyPtMat, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]
          exact continuous_const.add (continuous_id.mul continuous_const)
    exact h_all P
  have h_ev : ∀ n : ℕ, N ≤ n → f (seq n) = 0 := by
    intro n hn
    have hnot : seq n ∉ bad := fun hmem => absurd (hN n hmem) (not_lt_of_ge hn)
    have hdA : (A + seq n • 1).det ≠ 0 := by
      rw [← hpA_eval]
      intro h0
      exact hnot (Or.inl (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hpA_ne).mpr h0))))
    have hdB : (B + seq n • 1).det ≠ 0 := by
      rw [← hpB_eval]
      intro h0
      exact hnot (Or.inr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hpB_ne).mpr h0))))
    exact hP (A + seq n • 1) (B + seq n • 1) hdA hdB
  have hseq_lim : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by rw [one_div]
    have hcomp :
        Tendsto (Complex.ofReal ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    exact hcomp
  have hf_lim : Tendsto (fun n => f (seq n)) atTop (𝓝 (f 0)) :=
    hf_cont.continuousAt.tendsto.comp hseq_lim
  have hf_zero : Tendsto (fun n => f (seq n)) atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => (h_ev n hn).symm⟩)
  have hf0 : f 0 = 0 := tendsto_nhds_unique hf_lim hf_zero
  simpa only [f, zero_smul, add_zero] using hf0

private lemma q0Hom_q1Hom_equivariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (h : SL2C × SL2C) (α β : Fin 4 → ι)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (polyPtMat (h.1.1 * A) (h.2.1 * B)) (q0Hom R α β) =
      ∑ γ : Fin 4 → ι, MvPolynomial.eval (polyPtMat A B) (q0Hom R γ β) * Tm R 4 h⁻¹ γ α ∧
    MvPolynomial.eval (polyPtMat (h.1.1 * A) (h.2.1 * B)) (q1Hom R α β) =
      ∑ γ : Fin 4 → ι, MvPolynomial.eval (polyPtMat A B) (q1Hom R γ β) * Tm R 4 h⁻¹ γ α := by
  let linVar : PolyVar → MvPolynomial PolyVar ℂ
    | Sum.inl (i, j) => ∑ k : Fin 2, MvPolynomial.C (h.1.1 i k) * MvPolynomial.X (Sum.inl (k, j))
    | Sum.inr (i, j) => ∑ k : Fin 2, MvPolynomial.C (h.2.1 i k) * MvPolynomial.X (Sum.inr (k, j))
  have hlin_eval : ∀ (P : MvPolynomial PolyVar ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      MvPolynomial.eval (polyPtMat X Y) (MvPolynomial.bind₁ linVar P) =
        MvPolynomial.eval (polyPtMat (h.1.1 * X) (h.2.1 * Y)) P := by
    intro P X Y
    rw [mvPoly_eval_bind₁]
    refine congrArg (fun f => MvPolynomial.eval f P) ?_
    ext v
    rcases v with ⟨i, j⟩ | ⟨i, j⟩
    · change MvPolynomial.eval (polyPtMat X Y)
        (∑ k : Fin 2, MvPolynomial.C (h.1.1 i k) * MvPolynomial.X (Sum.inl (k, j) : PolyVar)) =
        (h.1.1 * X) i j
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, polyPtMat,
        Sum.elim_inl, Matrix.mul_apply, Fin.sum_univ_two]
    · change MvPolynomial.eval (polyPtMat X Y)
        (∑ k : Fin 2, MvPolynomial.C (h.2.1 i k) * MvPolynomial.X (Sum.inr (k, j) : PolyVar)) =
        (h.2.1 * Y) i j
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, polyPtMat,
        Sum.elim_inr, Matrix.mul_apply, Fin.sum_univ_two]
  have hlin_bi : ∀ (dA dB : ℕ) (P : MvPolynomial PolyVar ℂ),
      IsBihomogeneous dA dB P → IsBihomogeneous dA dB (MvPolynomial.bind₁ linVar P) := by
    intro dA dB P hP
    have hP_bind : MvPolynomial.bind₁ linVar P =
        ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) *
          (m.prod fun x e => (linVar x) ^ e) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_finsuppProd]
      congr 1
      refine Finsupp.prod_congr fun x _ => ?_
      rw [map_pow, MvPolynomial.bind₁_X_right]
    rw [hP_bind]
    refine isBihomogeneous_sum _ _ fun m hm => ?_
    have hdeg := hP m hm
    have h_const : IsBihomogeneous 0 0 (MvPolynomial.C (P.coeff m)) := by
      intro m' hm'
      rw [MvPolynomial.support_C] at hm'
      split_ifs at hm' with h0
      · exact False.elim (Finset.notMem_empty _ hm')
      · rw [Finset.mem_singleton] at hm'
        subst hm'
        exact ⟨by simp [degA], by simp [degB]⟩
    have h_fprod : ∀ (s : Finset PolyVar),
        IsBihomogeneous (∑ v ∈ s, if Sum.isLeft v then m v else 0)
          (∑ v ∈ s, if Sum.isRight v then m v else 0)
          (∏ v ∈ s, (linVar v) ^ m v) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        intro m' hm'
        have h1 : (1 : MvPolynomial PolyVar ℂ) = MvPolynomial.C 1 := rfl
        rw [h1, MvPolynomial.support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm'
        subst hm'
        exact ⟨by simp [degA], by simp [degB]⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
        have ha_bi : IsBihomogeneous (if Sum.isLeft a then m a else 0)
            (if Sum.isRight a then m a else 0) ((linVar a) ^ m a) := by
          rcases a with ⟨i, j⟩ | ⟨i, j⟩
          · simp only [Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
            have hl : IsBihomogeneous 1 0 (linVar (Sum.inl (i, j))) := by
              refine isBihomogeneous_sum _ _ fun k _ => ?_
              intro m' hm'
              exact isBihomogeneous_X_inl (k, j) m' (mvPoly_support_C_mul_subset _ _ hm')
            simpa only [mul_one, mul_zero] using isBihomogeneous_pow hl (m (Sum.inl (i, j)))
          · simp only [Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
            have hr : IsBihomogeneous 0 1 (linVar (Sum.inr (i, j))) := by
              refine isBihomogeneous_sum _ _ fun k _ => ?_
              intro m' hm'
              exact isBihomogeneous_X_inr (k, j) m' (mvPoly_support_C_mul_subset _ _ hm')
            simpa only [mul_one, mul_zero] using isBihomogeneous_pow hr (m (Sum.inr (i, j)))
        have h_mul := isBihomogeneous_mul ha_bi ih
        simpa only [add_comm] using h_mul
    have h_prod := h_fprod m.support
    have h_dA : (∑ v ∈ m.support, if Sum.isLeft v then m v else 0) = degA m := by
      have hsub : (∑ v ∈ m.support, if Sum.isLeft v then m v else 0) =
          ∑ v : PolyVar, if Sum.isLeft v then m v else 0 :=
        Finset.sum_subset (Finset.subset_univ m.support) fun v _ hv => by
          simp [Finsupp.notMem_support_iff.mp hv]
      rw [hsub, Fintype.sum_sum_type]
      simp [degA]
    have h_dB : (∑ v ∈ m.support, if Sum.isRight v then m v else 0) = degB m := by
      have hsub : (∑ v ∈ m.support, if Sum.isRight v then m v else 0) =
          ∑ v : PolyVar, if Sum.isRight v then m v else 0 :=
        Finset.sum_subset (Finset.subset_univ m.support) fun v _ hv => by
          simp [Finsupp.notMem_support_iff.mp hv]
      rw [hsub, Fintype.sum_sum_type]
      simp [degB]
    rw [h_dA, h_dB, hdeg.1, hdeg.2] at h_prod
    have h_all := isBihomogeneous_mul h_const h_prod
    simpa only [zero_add, Finsupp.prod] using h_all
  let D0 : MvPolynomial PolyVar ℂ :=
    MvPolynomial.bind₁ linVar (q0Hom R α β) -
      ∑ γ : Fin 4 → ι, MvPolynomial.C (Tm R 4 h⁻¹ γ α) * q0Hom R γ β
  let D1 : MvPolynomial PolyVar ℂ :=
    MvPolynomial.bind₁ linVar (q1Hom R α β) -
      ∑ γ : Fin 4 → ι, MvPolynomial.C (Tm R 4 h⁻¹ γ α) * q1Hom R γ β
  have hD0_bi : IsBihomogeneous (2 * maxBideg R) (2 * maxBideg R) D0 := by
    dsimp [D0]
    rw [sub_eq_add_neg]
    refine isBihomogeneous_add (hlin_bi _ _ _ (isBihomogeneous_q0Hom R α β)) ?_
    intro m hm
    have hm' : m ∈ (∑ γ : Fin 4 → ι, MvPolynomial.C (Tm R 4 h⁻¹ γ α) * q0Hom R γ β).support := by
      rwa [← MvPolynomial.support_neg]
    refine isBihomogeneous_sum _ _ (fun γ _ => ?_) m hm'
    intro m' hm''
    exact isBihomogeneous_q0Hom R γ β m' (mvPoly_support_C_mul_subset _ _ hm'')
  have hD1_bi : IsBihomogeneous (2 * maxBideg R + 1) (2 * maxBideg R + 1) D1 := by
    dsimp [D1]
    rw [sub_eq_add_neg]
    refine isBihomogeneous_add (hlin_bi _ _ _ (isBihomogeneous_q1Hom R α β)) ?_
    intro m hm
    have hm' : m ∈ (∑ γ : Fin 4 → ι, MvPolynomial.C (Tm R 4 h⁻¹ γ α) * q1Hom R γ β).support := by
      rwa [← MvPolynomial.support_neg]
    refine isBihomogeneous_sum _ _ (fun γ _ => ?_) m hm'
    intro m' hm''
    exact isBihomogeneous_q1Hom R γ β m' (mvPoly_support_C_mul_subset _ _ hm'')
  have hD0_eval : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      MvPolynomial.eval (polyPtMat X Y) D0 =
        MvPolynomial.eval (polyPtMat (h.1.1 * X) (h.2.1 * Y)) (q0Hom R α β) -
          ∑ γ : Fin 4 → ι, MvPolynomial.eval (polyPtMat X Y) (q0Hom R γ β) *
            Tm R 4 h⁻¹ γ α := fun X Y => by
    dsimp [D0]
    rw [map_sub, hlin_eval, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, MvPolynomial.eval_C, mul_comm]
  have hD1_eval : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      MvPolynomial.eval (polyPtMat X Y) D1 =
        MvPolynomial.eval (polyPtMat (h.1.1 * X) (h.2.1 * Y)) (q1Hom R α β) -
          ∑ γ : Fin 4 → ι, MvPolynomial.eval (polyPtMat X Y) (q1Hom R γ β) *
            Tm R 4 h⁻¹ γ α := fun X Y => by
    dsimp [D1]
    rw [map_sub, hlin_eval, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, MvPolynomial.eval_C, mul_comm]
  have h_sl2c_sum : ∀ g : SL2C × SL2C,
      MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (D0 + D1) = 0 := by
    intro g
    rw [map_add, hD0_eval, hD1_eval]
    have h_hg := eval_q0_q1_sl2c R α β (h * g)
    change MvPolynomial.eval (polyPtMat (h.1.1 * g.1.1) (h.2.1 * g.2.1)) (q0Hom R α β) +
      MvPolynomial.eval (polyPtMat (h.1.1 * g.1.1) (h.2.1 * g.2.1)) (q1Hom R α β) =
      ∑ γ : Fin 4 → ι, Tm R 4 (h * g)⁻¹ β γ * parityProj4 R γ α at h_hg
    have h_rhs : ∑ γ : Fin 4 → ι,
        (MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q0Hom R γ β) +
          MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q1Hom R γ β)) * Tm R 4 h⁻¹ γ α =
        ∑ δ : Fin 4 → ι, Tm R 4 (h * g)⁻¹ β δ * parityProj4 R δ α := by
      simp_rw [eval_q0_q1_sl2c R _ β g, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h_left_comm : ∀ δ : Fin 4 → ι,
          ∑ γ : Fin 4 → ι, Tm R 4 (-1, -1) δ γ * Tm R 4 h⁻¹ γ α =
            ∑ γ : Fin 4 → ι, Tm R 4 h⁻¹ δ γ * Tm R 4 (-1, -1) γ α := by
        intro δ
        rw [← Tm_mul, ← Tm_mul]
        have h_eq_g : ((-1 : SL2C), (-1 : SL2C)) * h⁻¹ = h⁻¹ * ((-1 : SL2C), (-1 : SL2C)) := by
          rcases h with ⟨h1, h2⟩
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · change ((-1 : SL2C) * h1⁻¹).1 = (h1⁻¹ * (-1 : SL2C)).1
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
            change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * h1⁻¹.1 =
              h1⁻¹.1 * (-1 : Matrix (Fin 2) (Fin 2) ℂ)
            rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
          · change ((-1 : SL2C) * h2⁻¹).1 = (h2⁻¹ * (-1 : SL2C)).1
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
            change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * h2⁻¹.1 =
              h2⁻¹.1 * (-1 : Matrix (Fin 2) (Fin 2) ℂ)
            rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
        rw [h_eq_g]
      have h_sum_p : ∀ δ : Fin 4 → ι,
          ∑ γ : Fin 4 → ι, parityProj4 R δ γ * Tm R 4 h⁻¹ γ α =
            ∑ γ : Fin 4 → ι, Tm R 4 h⁻¹ δ γ * parityProj4 R γ α := by
        intro δ
        have h_comm_p : ∀ γ : Fin 4 → ι,
            parityProj4 R δ γ * Tm R 4 h⁻¹ γ α =
              (1 / 2 : ℂ) * ((1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) δ γ * Tm R 4 h⁻¹ γ α +
                Tm R 4 (-1, -1) δ γ * Tm R 4 h⁻¹ γ α) := fun γ => by
          change ((1 / 2 : ℂ) * ((1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) δ γ +
            Tm R 4 (-1, -1) δ γ)) * Tm R 4 h⁻¹ γ α = _
          ring
        have h_r : ∀ γ : Fin 4 → ι, Tm R 4 h⁻¹ δ γ * parityProj4 R γ α =
            (1 / 2 : ℂ) * (Tm R 4 h⁻¹ δ γ * (1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) γ α +
              Tm R 4 h⁻¹ δ γ * Tm R 4 (-1, -1) γ α) := fun γ => by
          change Tm R 4 h⁻¹ δ γ * ((1 / 2 : ℂ) *
            ((1 : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ) γ α + Tm R 4 (-1, -1) γ α)) = _
          ring
        simp only [h_comm_p, h_r, ← Finset.mul_sum, Finset.sum_add_distrib, Matrix.one_apply,
          ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h_left_comm]
      have h_inner : ∀ δ : Fin 4 → ι,
          ∑ γ : Fin 4 → ι, Tm R 4 g⁻¹ β δ * parityProj4 R δ γ * Tm R 4 h⁻¹ γ α =
            ∑ γ : Fin 4 → ι, (Tm R 4 g⁻¹ β δ * Tm R 4 h⁻¹ δ γ) * parityProj4 R γ α := by
        intro δ
        calc ∑ γ : Fin 4 → ι, Tm R 4 g⁻¹ β δ * parityProj4 R δ γ * Tm R 4 h⁻¹ γ α
            = Tm R 4 g⁻¹ β δ * ∑ γ : Fin 4 → ι, parityProj4 R δ γ * Tm R 4 h⁻¹ γ α := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => by ring
          _ = Tm R 4 g⁻¹ β δ * ∑ γ : Fin 4 → ι, Tm R 4 h⁻¹ δ γ * parityProj4 R γ α := by
              rw [h_sum_p]
          _ = ∑ γ : Fin 4 → ι, (Tm R 4 g⁻¹ β δ * Tm R 4 h⁻¹ δ γ) * parityProj4 R γ α := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => by ring
      simp_rw [h_inner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_mul, ← Tm_mul, ← _root_.mul_inv_rev]
    have h_split :
        (MvPolynomial.eval (polyPtMat (h.1.1 * g.1.1) (h.2.1 * g.2.1)) (q0Hom R α β) -
          ∑ γ : Fin 4 → ι, MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q0Hom R γ β) *
            Tm R 4 h⁻¹ γ α) +
        (MvPolynomial.eval (polyPtMat (h.1.1 * g.1.1) (h.2.1 * g.2.1)) (q1Hom R α β) -
          ∑ γ : Fin 4 → ι, MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q1Hom R γ β) *
            Tm R 4 h⁻¹ γ α) =
        (MvPolynomial.eval (polyPtMat (h.1.1 * g.1.1) (h.2.1 * g.2.1)) (q0Hom R α β) +
          MvPolynomial.eval (polyPtMat (h.1.1 * g.1.1) (h.2.1 * g.2.1)) (q1Hom R α β)) -
        ∑ γ : Fin 4 → ι, (MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q0Hom R γ β) +
          MvPolynomial.eval (polyPtMat g.1.1 g.2.1) (q1Hom R γ β)) * Tm R 4 h⁻¹ γ α := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      ring
    rw [h_split, h_hg, h_rhs, sub_self]
  have hD0_det : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.det ≠ 0 → Y.det ≠ 0 →
      MvPolynomial.eval (polyPtMat X Y) D0 = 0 := by
    intro X Y hX hY
    obtain ⟨cA, hcA_sq, hcA_ne⟩ := Geometry.complex_exists_sq_of_ne_zero (inv_ne_zero hX)
    obtain ⟨cB, hcB_sq, hcB_ne⟩ := Geometry.complex_exists_sq_of_ne_zero (inv_ne_zero hY)
    have hd1 : (cA • X).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hcA_sq, inv_mul_cancel₀ hX]
    have hd1' : ((-cA) • X).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, neg_sq, hcA_sq, inv_mul_cancel₀ hX]
    have hd2 : (cB • Y).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hcB_sq, inv_mul_cancel₀ hY]
    have hs1 := h_sl2c_sum (⟨cA • X, hd1⟩, ⟨cB • Y, hd2⟩)
    have hs2 := h_sl2c_sum (⟨(-cA) • X, hd1'⟩, ⟨cB • Y, hd2⟩)
    change MvPolynomial.eval (polyPtMat (cA • X) (cB • Y)) (D0 + D1) = 0 at hs1
    change MvPolynomial.eval (polyPtMat ((-cA) • X) (cB • Y)) (D0 + D1) = 0 at hs2
    rw [map_add, isBihomogeneous_eval_smul hD0_bi, isBihomogeneous_eval_smul hD1_bi] at hs1 hs2
    have hpow_even : (-cA) ^ (2 * maxBideg R) = cA ^ (2 * maxBideg R) := by
      rw [neg_pow, pow_mul]
      norm_num
    have hpow_odd : (-cA) ^ (2 * maxBideg R + 1) = -(cA ^ (2 * maxBideg R + 1)) := by
      rw [pow_succ, pow_succ, hpow_even]
      ring
    rw [hpow_even, hpow_odd] at hs2
    have h2 : 2 * (cA ^ (2 * maxBideg R) * cB ^ (2 * maxBideg R) *
        MvPolynomial.eval (polyPtMat X Y) D0) = 0 := by
      linear_combination hs1 + hs2
    have hprod_ne : 2 * cA ^ (2 * maxBideg R) * cB ^ (2 * maxBideg R) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hcA_ne)) (pow_ne_zero _ hcB_ne)
    exact (mul_eq_zero.mp (by linear_combination h2)).resolve_left hprod_ne
  have hD1_det : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.det ≠ 0 → Y.det ≠ 0 →
      MvPolynomial.eval (polyPtMat X Y) D1 = 0 := by
    intro X Y hX hY
    obtain ⟨cA, hcA_sq, hcA_ne⟩ := Geometry.complex_exists_sq_of_ne_zero (inv_ne_zero hX)
    obtain ⟨cB, hcB_sq, hcB_ne⟩ := Geometry.complex_exists_sq_of_ne_zero (inv_ne_zero hY)
    have hd1 : (cA • X).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hcA_sq, inv_mul_cancel₀ hX]
    have hd1' : ((-cA) • X).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, neg_sq, hcA_sq, inv_mul_cancel₀ hX]
    have hd2 : (cB • Y).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hcB_sq, inv_mul_cancel₀ hY]
    have hs1 := h_sl2c_sum (⟨cA • X, hd1⟩, ⟨cB • Y, hd2⟩)
    have hs2 := h_sl2c_sum (⟨(-cA) • X, hd1'⟩, ⟨cB • Y, hd2⟩)
    change MvPolynomial.eval (polyPtMat (cA • X) (cB • Y)) (D0 + D1) = 0 at hs1
    change MvPolynomial.eval (polyPtMat ((-cA) • X) (cB • Y)) (D0 + D1) = 0 at hs2
    rw [map_add, isBihomogeneous_eval_smul hD0_bi, isBihomogeneous_eval_smul hD1_bi] at hs1 hs2
    have hpow_even : (-cA) ^ (2 * maxBideg R) = cA ^ (2 * maxBideg R) := by
      rw [neg_pow, pow_mul]
      norm_num
    have hpow_odd : (-cA) ^ (2 * maxBideg R + 1) = -(cA ^ (2 * maxBideg R + 1)) := by
      rw [pow_succ, pow_succ, hpow_even]
      ring
    rw [hpow_even, hpow_odd] at hs2
    have h2 : 2 * (cA ^ (2 * maxBideg R + 1) * cB ^ (2 * maxBideg R + 1) *
        MvPolynomial.eval (polyPtMat X Y) D1) = 0 := by
      linear_combination hs1 - hs2
    have hprod_ne : 2 * cA ^ (2 * maxBideg R + 1) * cB ^ (2 * maxBideg R + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hcA_ne)) (pow_ne_zero _ hcB_ne)
    exact (mul_eq_zero.mp (by linear_combination h2)).resolve_left hprod_ne
  exact ⟨sub_eq_zero.mp (by
      rw [← hD0_eval]
      exact poly_zero_on_matrices_of_det_ne_zero D0 hD0_det A B),
    sub_eq_zero.mp (by
      rw [← hD1_eval]
      exact poly_zero_on_matrices_of_det_ne_zero D1 hD1_det A B)⟩

private def polBihom {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (P : MvPolynomial PolyVar ℂ)
    (As : ιA → Matrix (Fin 2) (Fin 2) ℂ)
    (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ sA : Finset ιA, ∑ sB : Finset ιB,
    (-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
      (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
      MvPolynomial.eval (polyPtMat (∑ i ∈ sA, As i) (∑ j ∈ sB, Bs j)) P

private lemma polBihom_linear_left_action {ιA ιB κ : Type*} [Fintype ιA] [Fintype ιB] [Fintype κ]
    (P : MvPolynomial PolyVar ℂ) (Q : κ → MvPolynomial PolyVar ℂ) (c : κ → ℂ)
    (A_h B_h : Matrix (Fin 2) (Fin 2) ℂ)
    (h_eq : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      MvPolynomial.eval (polyPtMat (A_h * A) (B_h * B)) P =
        ∑ γ : κ, MvPolynomial.eval (polyPtMat A B) (Q γ) * c γ)
    (As : ιA → Matrix (Fin 2) (Fin 2) ℂ) (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) :
    polBihom P (fun i => A_h * As i) (fun j => B_h * Bs j) =
      ∑ γ : κ, polBihom (Q γ) As Bs * c γ := by
  dsimp [polBihom]
  have hterm : ∀ (sA : Finset ιA) (sB : Finset ιB),
      MvPolynomial.eval (polyPtMat (∑ i ∈ sA, A_h * As i) (∑ j ∈ sB, B_h * Bs j)) P =
        ∑ γ : κ, MvPolynomial.eval (polyPtMat (∑ i ∈ sA, As i) (∑ j ∈ sB, Bs j)) (Q γ) * c γ := by
    intro sA sB
    rw [← Matrix.mul_sum, ← Matrix.mul_sum, h_eq]
  simp_rw [hterm, Finset.mul_sum]
  have hswap : ∀ sA : Finset ιA,
      ∑ sB : Finset ιB, ∑ γ : κ, (-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
        (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
        (MvPolynomial.eval (polyPtMat (∑ i ∈ sA, As i) (∑ j ∈ sB, Bs j)) (Q γ) * c γ) =
      ∑ γ : κ, ∑ sB : Finset ιB, (-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
        (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
        MvPolynomial.eval (polyPtMat (∑ i ∈ sA, As i) (∑ j ∈ sB, Bs j)) (Q γ) * c γ := by
    intro sA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun sB _ => by ring
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun sA _ => ?_
  rw [Finset.sum_mul]

private lemma polBihom_add {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (P Q : MvPolynomial PolyVar ℂ) (As : ιA → Matrix (Fin 2) (Fin 2) ℂ)
    (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) :
    polBihom (P + Q) As Bs = polBihom P As Bs + polBihom Q As Bs := by
  dsimp [polBihom]
  simp only [map_add, mul_add, Finset.sum_add_distrib]

private lemma polBihom_sum {ιA ιB κ : Type*} [Fintype ιA] [Fintype ιB]
    (s : Finset κ) (f : κ → MvPolynomial PolyVar ℂ)
    (As : ιA → Matrix (Fin 2) (Fin 2) ℂ) (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) :
    polBihom (∑ k ∈ s, f k) As Bs = ∑ k ∈ s, polBihom (f k) As Bs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polBihom]
  | insert a s ha ih => rw [Finset.sum_insert ha, polBihom_add, ih, Finset.sum_insert ha]

private lemma finset_alternating_superset_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ι) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset ι => ∀ r : ι, φ r ∈ s),
      (-1 : ℂ) ^ (Fintype.card ι - s.card) =
      if Function.Surjective φ then 1 else 0 := by
  by_cases hsurj : Function.Surjective φ
  · rw [ite_eq_left hsurj]
    have hfilt : Finset.univ.filter (fun s : Finset ι => ∀ r : ι, φ r ∈ s) = {Finset.univ} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs
        ext x
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨r, rfl⟩ := hsurj x
        exact hs r
      · rintro rfl r
        exact Finset.mem_univ _
    rw [hfilt, Finset.sum_singleton, Finset.card_univ, Nat.sub_self, pow_zero]
  · rw [ite_eq_right hsurj]
    have hnot : ∃ i₀ : ι, ∀ r : ι, φ r ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact hsurj hall
    obtain ⟨i₀, hi₀⟩ := hnot
    let S := Finset.univ.filter (fun s : Finset ι => ∀ r : ι, φ r ∈ s)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun s => i₀ ∈ s)]
    have hbij : ∑ s ∈ S.filter (fun s => i₀ ∈ s), (-1 : ℂ) ^ (Fintype.card ι - s.card) =
        - ∑ s ∈ S.filter (fun s => i₀ ∉ s), (-1 : ℂ) ^ (Fintype.card ι - s.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun s _ => s.erase i₀) ?_ ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsS, _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩,
          Finset.notMem_erase i₀ s⟩
        exact Finset.mem_erase.mpr ⟨hi₀ r, (Finset.mem_filter.mp hsS).2 r⟩
      · intro s₁ hs₁ s₂ hs₂ h
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        have h_ins := congrArg (insert i₀) h
        rwa [Finset.insert_erase h1, Finset.insert_erase h2] at h_ins
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htS, hti⟩
        refine ⟨insert i₀ t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun r => Finset.mem_insert_of_mem ((Finset.mem_filter.mp htS).2 r)⟩,
          Finset.mem_insert_self i₀ t⟩, Finset.erase_insert hti⟩
      · intro s hs
        have hsi : i₀ ∈ s := (Finset.mem_filter.mp hs).2
        have hcard : s.card ≤ Fintype.card ι := Finset.card_le_univ s
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hsi⟩
        have hdiff : Fintype.card ι - (s.erase i₀).card = (Fintype.card ι - s.card) + 1 := by
          rw [Finset.card_erase_of_mem hsi]
          omega
        rw [hdiff, pow_succ]
        ring
    rw [hbij, neg_add_cancel]

private lemma card_surjective_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Finset.univ.filter (Function.Surjective : (ι → ι) → Prop)).card =
      (Fintype.card ι).factorial := by
  let e : { φ : ι → ι // Function.Surjective φ } ≃ Equiv.Perm ι :=
    { toFun := fun φ => Equiv.ofBijective φ.1
        ⟨Finite.injective_iff_surjective.mpr φ.2, φ.2⟩
      invFun := fun σ => ⟨σ, σ.surjective⟩
      left_inv := fun _ => by ext x; rfl
      right_inv := fun _ => by ext x; rfl }
  have h1 : (Finset.univ.filter (Function.Surjective : (ι → ι) → Prop)).card =
      Fintype.card { φ : ι → ι // Function.Surjective φ } := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_perm]

private lemma polBihom_eq_of_prod_eq {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (P : MvPolynomial PolyVar ℂ) (c : ℂ)
    (pA : ιA → Fin 2 × Fin 2) (pB : ιB → Fin 2 × Fin 2)
    (h_eval : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      MvPolynomial.eval (polyPtMat X Y) P =
        c * (∏ r : ιA, X (pA r).1 (pA r).2) * (∏ s : ιB, Y (pB s).1 (pB s).2))
    (As : ιA → Matrix (Fin 2) (Fin 2) ℂ) (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) :
    polBihom P As Bs =
      c * (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
            ∏ r : ιA, As (φ r) (pA r).1 (pA r).2) *
          (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
            ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2) := by
  dsimp [polBihom]
  simp_rw [h_eval]
  have hA_sum : ∑ sA : Finset ιA, (-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
      ∏ r : ιA, (∑ i ∈ sA, As i) (pA r).1 (pA r).2 =
      ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
        ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 := by
    have h_exp : ∀ sA : Finset ιA,
        (∏ r : ιA, (∑ i ∈ sA, As i) (pA r).1 (pA r).2) =
          ∑ φ : ιA → ιA, if (∀ r : ιA, φ r ∈ sA) then
            ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 else 0 := by
      intro sA
      have h_app : ∀ r : ιA, (∑ i ∈ sA, As i) (pA r).1 (pA r).2 =
          ∑ i : ιA, if i ∈ sA then As i (pA r).1 (pA r).2 else 0 := by
        intro r
        simp only [Matrix.sum_apply, Finset.sum_ite_mem, Finset.univ_inter]
      simp_rw [h_app, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hφ : ∀ r : ιA, φ r ∈ sA
      · rw [ite_eq_left hφ]
        refine Finset.prod_congr rfl fun r _ => ite_eq_left (hφ r)
      · rw [ite_eq_right hφ]
        push Not at hφ
        obtain ⟨r₀, hr₀⟩ := hφ
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
    simp_rw [h_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_swap : ∀ φ : ιA → ιA,
        (∑ sA : Finset ιA, (-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
          if (∀ r : ιA, φ r ∈ sA) then ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 else 0) =
        (if Function.Surjective φ then 1 else 0) * ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 := by
      intro φ
      have h_ite : ∀ sA : Finset ιA,
          (-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
            (if (∀ r : ιA, φ r ∈ sA) then ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 else 0) =
          (if (∀ r : ιA, φ r ∈ sA) then (-1 : ℂ) ^ (Fintype.card ιA - sA.card) else 0) *
            ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 := by
        intro sA; split_ifs <;> ring
      simp_rw [h_ite, ← Finset.sum_mul, ← Finset.sum_filter, finset_alternating_superset_sum]
    simp_rw [h_swap, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hB_sum : ∑ sB : Finset ιB, (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
      ∏ s : ιB, (∑ j ∈ sB, Bs j) (pB s).1 (pB s).2 =
      ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
        ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 := by
    have h_exp : ∀ sB : Finset ιB,
        (∏ s : ιB, (∑ j ∈ sB, Bs j) (pB s).1 (pB s).2) =
          ∑ ψ : ιB → ιB, if (∀ s : ιB, ψ s ∈ sB) then
            ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 else 0 := by
      intro sB
      have h_app : ∀ s : ιB, (∑ j ∈ sB, Bs j) (pB s).1 (pB s).2 =
          ∑ j : ιB, if j ∈ sB then Bs j (pB s).1 (pB s).2 else 0 := by
        intro s
        simp only [Matrix.sum_apply, Finset.sum_ite_mem, Finset.univ_inter]
      simp_rw [h_app, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      by_cases hψ : ∀ s : ιB, ψ s ∈ sB
      · rw [ite_eq_left hψ]
        refine Finset.prod_congr rfl fun s _ => ite_eq_left (hψ s)
      · rw [ite_eq_right hψ]
        push Not at hψ
        obtain ⟨s₀, hs₀⟩ := hψ
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (ite_eq_right hs₀)
    simp_rw [h_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_swap : ∀ ψ : ιB → ιB,
        (∑ sB : Finset ιB, (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
          if (∀ s : ιB, ψ s ∈ sB) then ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 else 0) =
        (if Function.Surjective ψ then 1 else 0) * ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 := by
      intro ψ
      have h_ite : ∀ sB : Finset ιB,
          (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
            (if (∀ s : ιB, ψ s ∈ sB) then ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 else 0) =
          (if (∀ s : ιB, ψ s ∈ sB) then (-1 : ℂ) ^ (Fintype.card ιB - sB.card) else 0) *
            ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 := by
        intro sB; split_ifs <;> ring
      simp_rw [h_ite, ← Finset.sum_mul, ← Finset.sum_filter, finset_alternating_superset_sum]
    simp_rw [h_swap, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  calc ∑ sA : Finset ιA, ∑ sB : Finset ιB,
        (-1 : ℂ) ^ (Fintype.card ιA - sA.card) * (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
          (c * (∏ r : ιA, (∑ i ∈ sA, As i) (pA r).1 (pA r).2) *
            (∏ s : ιB, (∑ j ∈ sB, Bs j) (pB s).1 (pB s).2))
      = ∑ sA : Finset ιA, ((-1 : ℂ) ^ (Fintype.card ιA - sA.card) *
            ∏ r : ιA, (∑ i ∈ sA, As i) (pA r).1 (pA r).2) *
          (c * ∑ sB : Finset ιB, (-1 : ℂ) ^ (Fintype.card ιB - sB.card) *
            ∏ s : ιB, (∑ j ∈ sB, Bs j) (pB s).1 (pB s).2) := by
        refine Finset.sum_congr rfl fun sA _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun sB _ => by ring
    _ = _ := by
        rw [← Finset.sum_mul, hA_sum, hB_sum]
        ring

private lemma polBihom_monomial_perm {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (m : PolyVar →₀ ℕ) (c : ℂ)
    (hmA : degA m = Fintype.card ιA) (hmB : degB m = Fintype.card ιB)
    (As : ιA → Matrix (Fin 2) (Fin 2) ℂ) (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (pA : ιA → Fin 2 × Fin 2) (pB : ιB → Fin 2 × Fin 2),
      (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        MvPolynomial.eval (polyPtMat X Y) (MvPolynomial.monomial m c) =
          c * (∏ r : ιA, X (pA r).1 (pA r).2) * (∏ s : ιB, Y (pB s).1 (pB s).2)) ∧
      polBihom (MvPolynomial.monomial m c) As Bs =
        c * (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
              ∏ r : ιA, As (φ r) (pA r).1 (pA r).2) *
            (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
              ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2) := by
  let αA := Σ p : Fin 2 × Fin 2, Fin (m (Sum.inl p))
  let αB := Σ q : Fin 2 × Fin 2, Fin (m (Sum.inr q))
  have hcardA : Fintype.card ιA = Fintype.card αA := by
    rw [← hmA, Fintype.card_sigma]
    simp [degA]
  have hcardB : Fintype.card ιB = Fintype.card αB := by
    rw [← hmB, Fintype.card_sigma]
    simp [degB]
  let eA : ιA ≃ αA := Fintype.equivOfCardEq hcardA
  let eB : ιB ≃ αB := Fintype.equivOfCardEq hcardB
  let pA : ιA → Fin 2 × Fin 2 := fun r => (eA r).1
  let pB : ιB → Fin 2 × Fin 2 := fun s => (eB s).1
  have h_eval : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      MvPolynomial.eval (polyPtMat X Y) (MvPolynomial.monomial m c) =
        c * (∏ r : ιA, X (pA r).1 (pA r).2) * (∏ s : ιB, Y (pB s).1 (pB s).2) := by
    intro X Y
    rw [MvPolynomial.eval_monomial]
    have hm_split : (m.prod fun x e => polyPtMat X Y x ^ e) =
        (∏ p : Fin 2 × Fin 2, X p.1 p.2 ^ m (Sum.inl p)) *
          (∏ q : Fin 2 × Fin 2, Y q.1 q.2 ^ m (Sum.inr q)) := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
      exact Fintype.prod_sum_type fun x => polyPtMat X Y x ^ m x
    have hprodA : (∏ r : ιA, X (pA r).1 (pA r).2) =
        ∏ p : Fin 2 × Fin 2, X p.1 p.2 ^ m (Sum.inl p) := by
      rw [Fintype.prod_equiv eA (fun r => X (pA r).1 (pA r).2)
        (fun x => X x.1.1 x.1.2) (fun _ => rfl)]
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun p _ => by simp
    have hprodB : (∏ s : ιB, Y (pB s).1 (pB s).2) =
        ∏ q : Fin 2 × Fin 2, Y q.1 q.2 ^ m (Sum.inr q) := by
      rw [Fintype.prod_equiv eB (fun s => Y (pB s).1 (pB s).2)
        (fun x => Y x.1.1 x.1.2) (fun _ => rfl)]
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun q _ => by simp
    rw [hm_split, hprodA, hprodB]
    ring
  exact ⟨pA, pB, h_eval, polBihom_eq_of_prod_eq _ c pA pB h_eval As Bs⟩

private lemma polBihom_diag {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {P : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous (Fintype.card ιA) (Fintype.card ιB) P)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    polBihom P (fun _ : ιA => A) (fun _ : ιB => B) =
      ((Fintype.card ιA).factorial : ℂ) * ((Fintype.card ιB).factorial : ℂ) *
        MvPolynomial.eval (polyPtMat A B) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [polBihom_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hP m hm
  obtain ⟨pA, pB, h_eval, h_pol⟩ :=
    polBihom_monomial_perm m (P.coeff m) hdeg.1 hdeg.2 (fun _ : ιA => A) (fun _ : ιB => B)
  rw [h_pol, h_eval]
  simp only [Finset.sum_const, nsmul_eq_mul, card_surjective_self]
  ring

private def matUnit (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma polBihom_sum_expand {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] {P : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous (Fintype.card ιA) (Fintype.card ιB) P)
    (As : ιA → Matrix (Fin 2) (Fin 2) ℂ) (Bs : ιB → Matrix (Fin 2) (Fin 2) ℂ) :
    polBihom P As Bs =
      ∑ a : ιA → Fin 2, ∑ b : ιA → Fin 2, ∑ c : ιB → Fin 2, ∑ d : ιB → Fin 2,
        (∏ i : ιA, As i (a i) (b i)) * (∏ j : ιB, Bs j (c j) (d j)) *
          polBihom P (fun i => matUnit (a i) (b i)) (fun j => matUnit (c j) (d j)) := by
  conv_lhs => rw [P.as_sum]
  rw [polBihom_sum]
  conv_rhs =>
    arg 2; ext a; arg 2; ext b; arg 2; ext c; arg 2; ext d
    rw [P.as_sum, polBihom_sum, Finset.mul_sum]
  have h1 : ∀ m, (∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, ∑ z : ιB → Fin 2,
      ∑ w : ιB → Fin 2, (∏ i : ιA, As i (x i) (y i)) * (∏ j : ιB, Bs j (z j) (w j)) *
        polBihom (MvPolynomial.monomial m (P.coeff m))
          (fun i => matUnit (x i) (y i)) (fun j => matUnit (z j) (w j))) =
      polBihom (MvPolynomial.monomial m (P.coeff m)) As Bs := by
    intro m
    by_cases hm : m ∈ P.support
    · have hdeg := hP m hm
      obtain ⟨pA, pB, h_eval, h_pol⟩ := polBihom_monomial_perm m (P.coeff m) hdeg.1 hdeg.2 As Bs
      rw [h_pol]
      have h_pol_unit : ∀ (x y : ιA → Fin 2) (z w : ιB → Fin 2),
          polBihom (MvPolynomial.monomial m (P.coeff m))
            (fun i => matUnit (x i) (y i)) (fun j => matUnit (z j) (w j)) =
          P.coeff m * (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
              ∏ r : ιA, matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2) *
            (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
              ∏ s : ιB, matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2) := fun x y z w =>
        polBihom_eq_of_prod_eq _ (P.coeff m) pA pB h_eval
          (fun i => matUnit (x i) (y i)) (fun j => matUnit (z j) (w j))
      simp_rw [h_pol_unit]
      have hA_perm : ∀ (φ : ιA → ιA) (hφ : Function.Surjective φ),
          ∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2,
            (∏ i : ιA, As i (x i) (y i)) *
              (∏ r : ιA, matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2) =
            ∏ r : ιA, As (φ r) (pA r).1 (pA r).2 := by
        intro φ hφ
        let σ := Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr hφ, hφ⟩
        have h_bij : ∀ (x y : ιA → Fin 2),
            (∏ i : ιA, As i (x i) (y i)) *
              (∏ r : ιA, matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2) =
            ∏ r : ιA, As (φ r) (x (φ r)) (y (φ r)) *
              matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2 := by
          intro x y
          rw [← Fintype.prod_equiv σ (fun r => As (φ r) (x (φ r)) (y (φ r)))
            (fun i => As i (x i) (y i)) (fun _ => rfl), Finset.prod_mul_distrib]
        simp_rw [h_bij]
        have h_single : ∀ x : ιA → Fin 2,
            (∑ y : ιA → Fin 2, ∏ r : ιA, As (φ r) (x (φ r)) (y (φ r)) *
              matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2) =
            ∏ r : ιA, As (φ r) (x (φ r)) (pA r).2 *
              (if x (φ r) = (pA r).1 then 1 else 0) := by
          intro x
          have h_re : (∑ y : ιA → Fin 2, ∏ r : ιA, As (φ r) (x (φ r)) (y r) *
              matUnit (x (φ r)) (y r) (pA r).1 (pA r).2) =
              ∑ y : ιA → Fin 2, ∏ r : ιA, As (φ r) (x (φ r)) (y (φ r)) *
              matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2 := by
            let eqv : (ιA → Fin 2) ≃ (ιA → Fin 2) :=
              { toFun := fun y => y ∘ σ
                invFun := fun y => y ∘ σ.symm
                left_inv := fun y => by ext r; simp
                right_inv := fun y => by ext r; simp }
            exact (Fintype.sum_equiv eqv _ _ (fun _ => rfl)).symm
          rw [← h_re, ← Fintype.prod_sum (fun r c => As (φ r) (x (φ r)) c *
            matUnit (x (φ r)) c (pA r).1 (pA r).2)]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (pA r).2]
          · simp [matUnit, eq_comm]
          · intro c _ hc; simp [matUnit, hc.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h_single]
        have h_re2 : (∑ x : ιA → Fin 2, ∏ r : ιA, As (φ r) (x (φ r)) (pA r).2 *
            (if x (φ r) = (pA r).1 then 1 else 0)) =
            ∑ x : ιA → Fin 2, ∏ r : ιA, As (φ r) (x r) (pA r).2 *
              (if x r = (pA r).1 then 1 else 0) := by
          let eqv : (ιA → Fin 2) ≃ (ιA → Fin 2) :=
            { toFun := fun x => x ∘ σ
              invFun := fun x => x ∘ σ.symm
              left_inv := fun x => by ext r; simp
              right_inv := fun x => by ext r; simp }
          exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
        rw [h_re2, ← Fintype.prod_sum (fun r c => As (φ r) c (pA r).2 *
          (if c = (pA r).1 then 1 else 0))]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (pA r).1]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB_perm : ∀ (ψ : ιB → ιB) (hψ : Function.Surjective ψ),
          ∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
            (∏ j : ιB, Bs j (z j) (w j)) *
              (∏ s : ιB, matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2) =
            ∏ s : ιB, Bs (ψ s) (pB s).1 (pB s).2 := by
        intro ψ hψ
        let σ := Equiv.ofBijective ψ ⟨Finite.injective_iff_surjective.mpr hψ, hψ⟩
        have h_bij : ∀ (z w : ιB → Fin 2),
            (∏ j : ιB, Bs j (z j) (w j)) *
              (∏ s : ιB, matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2) =
            ∏ s : ιB, Bs (ψ s) (z (ψ s)) (w (ψ s)) *
              matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2 := by
          intro z w
          rw [← Fintype.prod_equiv σ (fun s => Bs (ψ s) (z (ψ s)) (w (ψ s)))
            (fun j => Bs j (z j) (w j)) (fun _ => rfl), Finset.prod_mul_distrib]
        simp_rw [h_bij]
        have h_single : ∀ z : ιB → Fin 2,
            (∑ w : ιB → Fin 2, ∏ s : ιB, Bs (ψ s) (z (ψ s)) (w (ψ s)) *
              matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2) =
            ∏ s : ιB, Bs (ψ s) (z (ψ s)) (pB s).2 *
              (if z (ψ s) = (pB s).1 then 1 else 0) := by
          intro z
          have h_re : (∑ w : ιB → Fin 2, ∏ s : ιB, Bs (ψ s) (z (ψ s)) (w s) *
              matUnit (z (ψ s)) (w s) (pB s).1 (pB s).2) =
              ∑ w : ιB → Fin 2, ∏ s : ιB, Bs (ψ s) (z (ψ s)) (w (ψ s)) *
              matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2 := by
            let eqv : (ιB → Fin 2) ≃ (ιB → Fin 2) :=
              { toFun := fun w => w ∘ σ
                invFun := fun w => w ∘ σ.symm
                left_inv := fun w => by ext s; simp
                right_inv := fun w => by ext s; simp }
            exact (Fintype.sum_equiv eqv _ _ (fun _ => rfl)).symm
          rw [← h_re, ← Fintype.prod_sum (fun s c => Bs (ψ s) (z (ψ s)) c *
            matUnit (z (ψ s)) c (pB s).1 (pB s).2)]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (pB s).2]
          · simp [matUnit, eq_comm]
          · intro c _ hc; simp [matUnit, hc.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h_single]
        have h_re2 : (∑ z : ιB → Fin 2, ∏ s : ιB, Bs (ψ s) (z (ψ s)) (pB s).2 *
            (if z (ψ s) = (pB s).1 then 1 else 0)) =
            ∑ z : ιB → Fin 2, ∏ s : ιB, Bs (ψ s) (z s) (pB s).2 *
              (if z s = (pB s).1 then 1 else 0) := by
          let eqv : (ιB → Fin 2) ≃ (ιB → Fin 2) :=
            { toFun := fun z => z ∘ σ
              invFun := fun z => z ∘ σ.symm
              left_inv := fun z => by ext s; simp
              right_inv := fun z => by ext s; simp }
          exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
        rw [h_re2, ← Fintype.prod_sum (fun s c => Bs (ψ s) c (pB s).2 *
          (if c = (pB s).1 then 1 else 0))]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single (pB s).1]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h_fact : ∀ x y z w : _ → Fin 2,
          (∏ i : ιA, As i (x i) (y i)) * (∏ j : ιB, Bs j (z j) (w j)) *
            (P.coeff m *
              (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
                ∏ r : ιA, matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2) *
              (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
                ∏ s : ιB, matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2)) =
          P.coeff m *
            (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
              (∏ i : ιA, As i (x i) (y i)) *
                (∏ r : ιA, matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2)) *
            (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
              (∏ j : ιB, Bs j (z j) (w j)) *
                (∏ s : ιB, matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2)) := by
        intro x y z w
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => by ring
      simp_rw [h_fact]
      let fA : (ιA → ιA) → (ιA → Fin 2) → (ιA → Fin 2) → ℂ := fun φ x y =>
        (∏ i : ιA, As i (x i) (y i)) *
          (∏ r : ιA, matUnit (x (φ r)) (y (φ r)) (pA r).1 (pA r).2)
      let fB : (ιB → ιB) → (ιB → Fin 2) → (ιB → Fin 2) → ℂ := fun ψ z w =>
        (∏ j : ιB, Bs j (z j) (w j)) *
          (∏ s : ιB, matUnit (z (ψ s)) (w (ψ s)) (pB s).1 (pB s).2)
      have h_split_sum :
          (∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, ∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
            P.coeff m *
              (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
              (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop), fB ψ z w)) =
          P.coeff m *
            (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
              ∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, fA φ x y) *
            (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
              ∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2, fB ψ z w) := by
        have h_mul_dist :
            (∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, ∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
              P.coeff m *
                (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
                (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop), fB ψ z w)) =
            P.coeff m *
              (∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2,
                ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
              (∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
                ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop), fB ψ z w) := by
          have hA_sum : ∀ x y : ιA → Fin 2,
              (∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
                P.coeff m *
                  (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
                  (∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
                    fB ψ z w)) =
              P.coeff m *
                (∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
                (∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
                  ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
                    fB ψ z w) := by
            intro x y
            symm
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
          simp_rw [hA_sum]
          have h_pull1 : ∀ x : ιA → Fin 2,
              (∑ y : ιA → Fin 2,
                (P.coeff m *
                  ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
                (∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
                  ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
                    fB ψ z w)) =
              (∑ y : ιA → Fin 2, P.coeff m *
                ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) *
                (∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
                  ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
                    fB ψ z w) :=
            fun x => (Finset.sum_mul _ _ _).symm
          simp_rw [h_pull1]
          rw [← Finset.sum_mul]
          congr 1
          have h_pull : ∀ x : ιA → Fin 2,
              (∑ y : ιA → Fin 2, P.coeff m *
                ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) =
              P.coeff m * ∑ y : ιA → Fin 2,
                ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y :=
            fun x => (Finset.mul_sum _ _ _).symm
          simp_rw [h_pull, ← Finset.mul_sum]
        have h_swapA :
            (∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2,
              ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) =
            ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
              ∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, fA φ x y := by
          have h1 : ∀ x : ιA → Fin 2,
              (∑ y : ιA → Fin 2,
                ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop), fA φ x y) =
              ∑ φ ∈ Finset.univ.filter (Function.Surjective : (ιA → ιA) → Prop),
                ∑ y : ιA → Fin 2, fA φ x y := fun x => Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
        have h_swapB :
            (∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2,
              ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop), fB ψ z w) =
            ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
              ∑ z : ιB → Fin 2, ∑ w : ιB → Fin 2, fB ψ z w := by
          have h1 : ∀ z : ιB → Fin 2,
              (∑ w : ιB → Fin 2,
                ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop), fB ψ z w) =
              ∑ ψ ∈ Finset.univ.filter (Function.Surjective : (ιB → ιB) → Prop),
                ∑ w : ιB → Fin 2, fB ψ z w := fun z => Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
        rw [h_mul_dist, h_swapA, h_swapB]
      rw [h_split_sum]
      refine congrArg₂ (· * ·) (congrArg (P.coeff m * ·) ?_) ?_
      · refine Finset.sum_congr rfl fun φ hφ => hA_perm φ (Finset.mem_filter.mp hφ).2
      · refine Finset.sum_congr rfl fun ψ hψ => hB_perm ψ (Finset.mem_filter.mp hψ).2
    · have hc0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [hc0, polBihom]
  have h2 : ∑ m ∈ P.support,
      (∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, ∑ z : ιB → Fin 2,
        ∑ w : ιB → Fin 2, (∏ i : ιA, As i (x i) (y i)) * (∏ j : ιB, Bs j (z j) (w j)) *
          polBihom (MvPolynomial.monomial m (P.coeff m))
            (fun i => matUnit (x i) (y i)) (fun j => matUnit (z j) (w j))) =
      ∑ x : ιA → Fin 2, ∑ y : ιA → Fin 2, ∑ z : ιB → Fin 2,
        ∑ w : ιB → Fin 2, ∑ m ∈ P.support,
          (∏ i : ιA, As i (x i) (y i)) * (∏ j : ιB, Bs j (z j) (w j)) *
            polBihom (MvPolynomial.monomial m (P.coeff m))
              (fun i => matUnit (x i) (y i)) (fun j => matUnit (z j) (w j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  rw [← h2]
  exact Finset.sum_congr rfl fun m _ => (h1 m).symm

private def jMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private lemma jMat_mul_jMat : jMat * jMat = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2c_mul_jMat_mul_transpose (A : SL2C) : A.1 * jMat * A.1ᵀ = jMat := by
  have hd := A.2
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  · ring
  · linear_combination hd
  · linear_combination -hd
  · ring

private lemma sl2c_transpose_mul_jMat_mul (A : SL2C) : A.1ᵀ * jMat * A.1 = jMat := by
  have hd := A.2
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  · ring
  · linear_combination hd
  · linear_combination -hd
  · ring

private lemma jMat_mul_transpose_eq_sl2cInvMat_mul_jMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    jMat * Mᵀ = sl2cInvMat4 M * jMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jMat, sl2cInvMat4, Matrix.mul_apply, Fin.sum_univ_two]

private lemma transpose_mul_jMat_eq_jMat_mul_sl2cInvMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Mᵀ * jMat = jMat * sl2cInvMat4 M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jMat, sl2cInvMat4, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sd_complexMinkowskiBilin_explicit (u v : Fin 4 → ℂ) :
    complexMinkowskiBilin u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp [complexMinkowskiBilin, dotProduct, Matrix.mulVec, minkowskiMetric, Fin.sum_univ_four]
  ring

private lemma vec_to_spinor_polarize_bilin (u v : Fin 4 → ℂ) :
    vec_to_spinor u * sl2cInvMat4 (vec_to_spinor v) +
      vec_to_spinor v * sl2cInvMat4 (vec_to_spinor u) =
      (2 * complexMinkowskiBilin u v) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsum : (vec_to_spinor (u + v)) * sl2cInvMat4 (vec_to_spinor (u + v)) =
      (complexMinkowskiSq (u + v)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mat2_mul_sl2cInvMat4, vec_to_spinor_det, complexMinkowskiSq_explicit]
  have hu : vec_to_spinor u * sl2cInvMat4 (vec_to_spinor u) =
      complexMinkowskiSq u • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mat2_mul_sl2cInvMat4, vec_to_spinor_det, complexMinkowskiSq_explicit]
  have hv : vec_to_spinor v * sl2cInvMat4 (vec_to_spinor v) =
      complexMinkowskiSq v • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mat2_mul_sl2cInvMat4, vec_to_spinor_det, complexMinkowskiSq_explicit]
  have hbil : complexMinkowskiSq (u + v) =
      complexMinkowskiSq u + 2 * complexMinkowskiBilin u v + complexMinkowskiSq v := by
    rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, complexMinkowskiSq_explicit,
      sd_complexMinkowskiBilin_explicit]
    simp only [Pi.add_apply]
    ring
  rw [vec_to_spinor_add, sl2cInvMat4_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hu, hv, hbil] at hsum
  ext i j
  have hij := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  linear_combination hij

private lemma sl2cInvMat_vec_to_spinor_polarize_bilin (u v : Fin 4 → ℂ) :
    sl2cInvMat4 (vec_to_spinor u) * vec_to_spinor v +
      sl2cInvMat4 (vec_to_spinor v) * vec_to_spinor u =
      (2 * complexMinkowskiBilin u v) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsum : sl2cInvMat4 (vec_to_spinor (u + v)) * vec_to_spinor (u + v) =
      (complexMinkowskiSq (u + v)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sl2cInvMat4_mul_mat2, vec_to_spinor_det, complexMinkowskiSq_explicit]
  have hu : sl2cInvMat4 (vec_to_spinor u) * vec_to_spinor u =
      complexMinkowskiSq u • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sl2cInvMat4_mul_mat2, vec_to_spinor_det, complexMinkowskiSq_explicit]
  have hv : sl2cInvMat4 (vec_to_spinor v) * vec_to_spinor v =
      complexMinkowskiSq v • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sl2cInvMat4_mul_mat2, vec_to_spinor_det, complexMinkowskiSq_explicit]
  have hbil : complexMinkowskiSq (u + v) =
      complexMinkowskiSq u + 2 * complexMinkowskiBilin u v + complexMinkowskiSq v := by
    rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, complexMinkowskiSq_explicit,
      sd_complexMinkowskiBilin_explicit]
    simp only [Pi.add_apply]
    ring
  rw [vec_to_spinor_add, sl2cInvMat4_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hu, hv, hbil] at hsum
  ext i j
  have hij := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  linear_combination hij

private def hodgeCol (z : Fin 4 → Fin 4 → ℂ) (k : Fin 4) : Fin 4 → ℂ :=
  fun μ => hodgeFrame4 z μ k

private lemma complexMinkowskiBilin_nondeg (v : Fin 4 → ℂ)
    (hv : ∀ u : Fin 4 → ℂ, complexMinkowskiBilin u v = 0) : v = 0 := by
  ext μ
  have h := hv (Pi.single μ 1)
  simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec] at h
  rw [Finset.sum_eq_single μ] at h
  · simp only [Pi.single_eq_same, one_mul] at h
    rw [Finset.sum_eq_single μ] at h
    · have hne : minkowskiMetric μ μ ≠ 0 := by fin_cases μ <;> simp [minkowskiMetric]
      exact (mul_eq_zero.mp h).resolve_left hne
    · intro ν _ hν
      have h0 : minkowskiMetric μ ν = 0 := by
        fin_cases μ <;> fin_cases ν <;> simp_all [minkowskiMetric]
      rw [h0, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro α _ hα
    rw [Pi.single_eq_of_ne hα, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma hodgeVec4_lorentz (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 4 → Fin 4 → ℂ) :
    hodgeVec4 (Λ • z) = Λ • hodgeVec4 z := by
  refine sub_eq_zero.mp (complexMinkowskiBilin_nondeg (hodgeVec4 (Λ • z) - Λ • hodgeVec4 z) ?_)
  intro u
  have h_sub_bil : complexMinkowskiBilin u (hodgeVec4 (Λ • z) - Λ • hodgeVec4 z) =
      complexMinkowskiBilin u (hodgeVec4 (Λ • z)) -
        complexMinkowskiBilin u (Λ • hodgeVec4 z) := by
    simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, Pi.sub_apply, Fin.sum_univ_four]
    ring
  rw [h_sub_bil]
  let w : Fin 4 → ℂ := Λ⁻¹ • u
  have hu : Λ • w = u := smul_inv_smul Λ u
  rw [← hu]
  have h_inv_bil : complexMinkowskiBilin (Λ • w) (Λ • hodgeVec4 z) =
      complexMinkowskiBilin w (hodgeVec4 z) := by
    change dotProduct (Λ.val.val *ᵥ w) (minkowskiMetric *ᵥ (Λ.val.val *ᵥ hodgeVec4 z)) =
      dotProduct w (minkowskiMetric *ᵥ hodgeVec4 z)
    calc dotProduct (Λ.val.val *ᵥ w) (minkowskiMetric *ᵥ (Λ.val.val *ᵥ hodgeVec4 z))
        = (w ᵥ* Λ.val.valᵀ) ⬝ᵥ (minkowskiMetric *ᵥ (Λ.val.val *ᵥ hodgeVec4 z)) := by
          rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (Λ.val.valᵀ *ᵥ (minkowskiMetric *ᵥ (Λ.val.val *ᵥ hodgeVec4 z))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ ((Λ.val.valᵀ * minkowskiMetric * Λ.val.val) *ᵥ hodgeVec4 z) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ (minkowskiMetric *ᵥ hodgeVec4 z) := by rw [Λ.2.1]
  rw [h_inv_bil]
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun μ k => if k = 0 then diffTuple4 (Λ • z) 0 μ
      else if k = 1 then diffTuple4 (Λ • z) 1 μ
      else if k = 2 then diffTuple4 (Λ • z) 2 μ
      else (Λ • w) μ
  let A₀ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun μ k => if k = 0 then diffTuple4 z 0 μ
      else if k = 1 then diffTuple4 z 1 μ
      else if k = 2 then diffTuple4 z 2 μ
      else w μ
  have hA_eq : A₁ = Λ.val.val * A₀ := by
    ext μ k
    change A₁ μ k = ∑ ν : Fin 4, Λ.val.val μ ν * A₀ ν k
    have h_diff : ∀ a : Fin 3, diffTuple4 (Λ • z) a = Λ.val.val *ᵥ diffTuple4 z a := by
      intro a
      fin_cases a <;>
      · simp only [diffTuple4]
        change Λ.val.val *ᵥ _ - Λ.val.val *ᵥ _ = Λ.val.val *ᵥ (_ - _)
        rw [← Matrix.mulVec_sub]
    fin_cases k
    · simp [A₁, A₀, h_diff 0, Matrix.mulVec, dotProduct]
    · simp [A₁, A₀, h_diff 1, Matrix.mulVec, dotProduct]
    · simp [A₁, A₀, h_diff 2, Matrix.mulVec, dotProduct]
    · simp [A₁, A₀]
      rfl
  have hdetA : A₁.det = A₀.det := by
    rw [hA_eq, Matrix.det_mul, Λ.2.2, one_mul]
  have hdet_bil : ∀ (w' : Fin 4 → Fin 4 → ℂ) (u' : Fin 4 → ℂ),
      (Matrix.of fun μ k => if k = 0 then diffTuple4 w' 0 μ
        else if k = 1 then diffTuple4 w' 1 μ
        else if k = 2 then diffTuple4 w' 2 μ
        else u' μ).det =
        -complexMinkowskiBilin u' (hodgeVec4 w') := by
    intro w' u'
    let M' : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun μ k =>
      if k = 0 then diffTuple4 w' 0 μ
      else if k = 1 then diffTuple4 w' 1 μ
      else if k = 2 then diffTuple4 w' 2 μ
      else u' μ
    change M'.det = _
    rw [Matrix.det_succ_column M' 3, Fin.sum_univ_four]
    have hsub : ∀ μ : Fin 4,
        (M'.submatrix μ.succAbove (3 : Fin 4).succAbove).det =
          (minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ)) * hodgeVec4 w' μ := by
      intro μ
      dsimp [hodgeVec4]
      have h_eq : M'.submatrix μ.succAbove (3 : Fin 4).succAbove =
          Matrix.of fun i a : Fin 3 => diffTuple4 w' a (μ.succAbove i) := by
        ext i a
        fin_cases a <;> rfl
      rw [h_eq]
      have hsq : minkowskiMetric μ μ * minkowskiMetric μ μ = 1 := by
        fin_cases μ <;> simp [minkowskiMetric]
      have hp : (-1 : ℂ) ^ (μ : ℕ) * (-1 : ℂ) ^ (μ : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (Matrix.of fun i a : Fin 3 => diffTuple4 w' a (μ.succAbove i)).det
          = (minkowskiMetric μ μ * minkowskiMetric μ μ) *
              ((-1 : ℂ) ^ (μ : ℕ) * (-1 : ℂ) ^ (μ : ℕ)) *
              (Matrix.of fun i a : Fin 3 => diffTuple4 w' a (μ.succAbove i)).det := by
            rw [hsq, hp, one_mul, one_mul]
        _ = minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) *
              (minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) *
                (Matrix.of fun i a : Fin 3 => diffTuple4 w' a (μ.succAbove i)).det) := by ring
    have hM3 : ∀ μ : Fin 4, M' μ 3 = u' μ := fun _ => rfl
    simp_rw [hsub, hM3]
    have hterm : ∀ μ : Fin 4,
        (-1 : ℂ) ^ ((μ : ℕ) + ((3 : Fin 4) : ℕ)) * u' μ *
            (minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) * hodgeVec4 w' μ) =
          -(minkowskiMetric μ μ * u' μ * hodgeVec4 w' μ) := by
      intro μ
      have hp : (-1 : ℂ) ^ ((μ : ℕ) + ((3 : Fin 4) : ℕ)) * (-1 : ℂ) ^ (μ : ℕ) = -1 := by
        have hval : ((3 : Fin 4) : ℕ) = 3 := rfl
        rw [hval, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℂ) ^ ((μ : ℕ) + ((3 : Fin 4) : ℕ)) * u' μ *
            (minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) * hodgeVec4 w' μ)
          = ((-1 : ℂ) ^ ((μ : ℕ) + ((3 : Fin 4) : ℕ)) * (-1 : ℂ) ^ (μ : ℕ)) *
              (minkowskiMetric μ μ * u' μ * hodgeVec4 w' μ) := by ring
        _ = -(minkowskiMetric μ μ * u' μ * hodgeVec4 w' μ) := by rw [hp, neg_one_mul]
    simp_rw [hterm]
    have hmul : ∀ μ : Fin 4,
        (minkowskiMetric *ᵥ hodgeVec4 w') μ = minkowskiMetric μ μ * hodgeVec4 w' μ := by
      intro μ
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single μ]
      · intro ν _ hν
        have h0 : minkowskiMetric μ ν = 0 := by
          fin_cases μ <;> fin_cases ν <;> simp_all [minkowskiMetric]
        rw [h0, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    change _ = -(u' ⬝ᵥ (minkowskiMetric *ᵥ hodgeVec4 w'))
    rw [dotProduct, Fin.sum_univ_four, hmul 0, hmul 1, hmul 2, hmul 3]
    ring
  rw [hdet_bil (Λ • z) (Λ • w), hdet_bil z w] at hdetA
  linear_combination -hdetA

private lemma hodgeCol_lorentz (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 4 → Fin 4 → ℂ) (k : Fin 4) :
    hodgeCol (Λ • z) k = Λ • hodgeCol z k := by
  fin_cases k
  · change diffTuple4 (Λ • z) 0 = Λ • diffTuple4 z 0
    change Λ.val.val *ᵥ z 0 - Λ.val.val *ᵥ z 1 = Λ.val.val *ᵥ (z 0 - z 1)
    rw [← Matrix.mulVec_sub]
  · change diffTuple4 (Λ • z) 1 = Λ • diffTuple4 z 1
    change Λ.val.val *ᵥ z 1 - Λ.val.val *ᵥ z 2 = Λ.val.val *ᵥ (z 1 - z 2)
    rw [← Matrix.mulVec_sub]
  · change diffTuple4 (Λ • z) 2 = Λ • diffTuple4 z 2
    change Λ.val.val *ᵥ z 2 - Λ.val.val *ᵥ z 3 = Λ.val.val *ᵥ (z 2 - z 3)
    rw [← Matrix.mulVec_sub]
  · exact hodgeVec4_lorentz Λ z

private lemma hodgeCol_add_const (c : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) (k : Fin 4) :
    hodgeCol (fun i => z i + c) k = hodgeCol z k := by
  have hdiff : diffTuple4 (fun i => z i + c) = diffTuple4 z := by
    ext a μ
    fin_cases a <;> simp [diffTuple4]
  fin_cases k
  · exact congrFun hdiff 0
  · exact congrFun hdiff 1
  · exact congrFun hdiff 2
  · ext μ
    change minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) *
      (Matrix.of fun i a : Fin 3 => diffTuple4 (fun j => z j + c) a (μ.succAbove i)).det = _
    rw [hdiff]
    rfl

private def symSpinorA (u v : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  vec_to_spinor u * jMat * (vec_to_spinor v)ᵀ - vec_to_spinor v * jMat * (vec_to_spinor u)ᵀ

private def symSpinorB (u v : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (vec_to_spinor u)ᵀ * jMat * vec_to_spinor v - (vec_to_spinor v)ᵀ * jMat * vec_to_spinor u

private def phiMatA (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match m with
  | 0 => jMat
  | 1 => symSpinorA (hodgeCol z 0) (hodgeCol z 3)
  | 2 => symSpinorA (hodgeCol z 1) (hodgeCol z 3)
  | 3 => symSpinorA (hodgeCol z 2) (hodgeCol z 3)

private def phiMatB (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match m with
  | 0 => jMat
  | 1 => symSpinorB (hodgeCol z 0) (hodgeCol z 3)
  | 2 => symSpinorB (hodgeCol z 1) (hodgeCol z 3)
  | 3 => symSpinorB (hodgeCol z 2) (hodgeCol z 3)

private def phiMatAB (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  vec_to_spinor (hodgeCol z m)

private lemma symSpinorA_lorentz (h : SL2C × SL2C) (u v : Fin 4 → ℂ) :
    symSpinorA (spinorPhi h • u) (spinorPhi h • v) = h.1.1 * symSpinorA u v * h.1.1ᵀ := by
  have hu : vec_to_spinor (spinorPhi h • u) = h.1.1 * vec_to_spinor u * h.2.1ᵀ := by
    change vec_to_spinor (spinorPhi_matrix h.1 h.2 *ᵥ u) = _
    rw [spinorPhi_matrix_mulVec]
    dsimp [spinor_action]
    rw [vec_to_spinor_right_inv]
  have hv : vec_to_spinor (spinorPhi h • v) = h.1.1 * vec_to_spinor v * h.2.1ᵀ := by
    change vec_to_spinor (spinorPhi_matrix h.1 h.2 *ᵥ v) = _
    rw [spinorPhi_matrix_mulVec]
    dsimp [spinor_action]
    rw [vec_to_spinor_right_inv]
  dsimp [symSpinorA]
  rw [hu, hv]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hjB : h.2.1ᵀ * jMat * h.2.1 = jMat := sl2c_transpose_mul_jMat_mul h.2
  have h1 : h.1.1 * vec_to_spinor u * h.2.1ᵀ * jMat *
      (h.2.1 * ((vec_to_spinor v)ᵀ * h.1.1ᵀ)) =
      h.1.1 * (vec_to_spinor u * jMat * (vec_to_spinor v)ᵀ) * h.1.1ᵀ := by
    calc h.1.1 * vec_to_spinor u * h.2.1ᵀ * jMat * (h.2.1 * ((vec_to_spinor v)ᵀ * h.1.1ᵀ))
        = h.1.1 * (vec_to_spinor u * (h.2.1ᵀ * jMat * h.2.1) * (vec_to_spinor v)ᵀ) * h.1.1ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hjB]
  have h2 : h.1.1 * vec_to_spinor v * h.2.1ᵀ * jMat *
      (h.2.1 * ((vec_to_spinor u)ᵀ * h.1.1ᵀ)) =
      h.1.1 * (vec_to_spinor v * jMat * (vec_to_spinor u)ᵀ) * h.1.1ᵀ := by
    calc h.1.1 * vec_to_spinor v * h.2.1ᵀ * jMat * (h.2.1 * ((vec_to_spinor u)ᵀ * h.1.1ᵀ))
        = h.1.1 * (vec_to_spinor v * (h.2.1ᵀ * jMat * h.2.1) * (vec_to_spinor u)ᵀ) * h.1.1ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hjB]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]

private lemma symSpinorB_lorentz (h : SL2C × SL2C) (u v : Fin 4 → ℂ) :
    symSpinorB (spinorPhi h • u) (spinorPhi h • v) = h.2.1 * symSpinorB u v * h.2.1ᵀ := by
  have hu : vec_to_spinor (spinorPhi h • u) = h.1.1 * vec_to_spinor u * h.2.1ᵀ := by
    change vec_to_spinor (spinorPhi_matrix h.1 h.2 *ᵥ u) = _
    rw [spinorPhi_matrix_mulVec]
    dsimp [spinor_action]
    rw [vec_to_spinor_right_inv]
  have hv : vec_to_spinor (spinorPhi h • v) = h.1.1 * vec_to_spinor v * h.2.1ᵀ := by
    change vec_to_spinor (spinorPhi_matrix h.1 h.2 *ᵥ v) = _
    rw [spinorPhi_matrix_mulVec]
    dsimp [spinor_action]
    rw [vec_to_spinor_right_inv]
  dsimp [symSpinorB]
  rw [hu, hv]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hjA : h.1.1ᵀ * jMat * h.1.1 = jMat := sl2c_transpose_mul_jMat_mul h.1
  have h1 : h.2.1 * ((vec_to_spinor u)ᵀ * h.1.1ᵀ) * jMat *
      (h.1.1 * vec_to_spinor v * h.2.1ᵀ) =
      h.2.1 * ((vec_to_spinor u)ᵀ * jMat * vec_to_spinor v) * h.2.1ᵀ := by
    calc h.2.1 * ((vec_to_spinor u)ᵀ * h.1.1ᵀ) * jMat * (h.1.1 * vec_to_spinor v * h.2.1ᵀ)
        = h.2.1 * ((vec_to_spinor u)ᵀ * (h.1.1ᵀ * jMat * h.1.1) * vec_to_spinor v) * h.2.1ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hjA]
  have h2 : h.2.1 * ((vec_to_spinor v)ᵀ * h.1.1ᵀ) * jMat *
      (h.1.1 * vec_to_spinor u * h.2.1ᵀ) =
      h.2.1 * ((vec_to_spinor v)ᵀ * jMat * vec_to_spinor u) * h.2.1ᵀ := by
    calc h.2.1 * ((vec_to_spinor v)ᵀ * h.1.1ᵀ) * jMat * (h.1.1 * vec_to_spinor u * h.2.1ᵀ)
        = h.2.1 * ((vec_to_spinor v)ᵀ * (h.1.1ᵀ * jMat * h.1.1) * vec_to_spinor u) * h.2.1ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hjA]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]

private lemma phiMatA_lorentz (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) :
    phiMatA (spinorPhi h • z) m = h.1.1 * phiMatA z m * h.1.1ᵀ := by
  fin_cases m
  · exact (sl2c_mul_jMat_mul_transpose h.1).symm
  · dsimp [phiMatA]; rw [hodgeCol_lorentz, hodgeCol_lorentz, symSpinorA_lorentz]
  · dsimp [phiMatA]; rw [hodgeCol_lorentz, hodgeCol_lorentz, symSpinorA_lorentz]
  · dsimp [phiMatA]; rw [hodgeCol_lorentz, hodgeCol_lorentz, symSpinorA_lorentz]

private lemma phiMatB_lorentz (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) :
    phiMatB (spinorPhi h • z) m = h.2.1 * phiMatB z m * h.2.1ᵀ := by
  fin_cases m
  · exact (sl2c_mul_jMat_mul_transpose h.2).symm
  · dsimp [phiMatB]; rw [hodgeCol_lorentz, hodgeCol_lorentz, symSpinorB_lorentz]
  · dsimp [phiMatB]; rw [hodgeCol_lorentz, hodgeCol_lorentz, symSpinorB_lorentz]
  · dsimp [phiMatB]; rw [hodgeCol_lorentz, hodgeCol_lorentz, symSpinorB_lorentz]

private lemma phiMatAB_lorentz (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) :
    phiMatAB (spinorPhi h • z) m = h.1.1 * phiMatAB z m * h.2.1ᵀ := by
  dsimp [phiMatAB]
  rw [hodgeCol_lorentz]
  change vec_to_spinor (spinorPhi_matrix h.1 h.2 *ᵥ hodgeCol z m) = _
  rw [spinorPhi_matrix_mulVec]
  dsimp [spinor_action]
  rw [vec_to_spinor_right_inv]

private lemma phiMatA_add_const (c : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) :
    phiMatA (fun i => z i + c) m = phiMatA z m := by
  fin_cases m <;> simp [phiMatA, hodgeCol_add_const]

private lemma phiMatB_add_const (c : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) :
    phiMatB (fun i => z i + c) m = phiMatB z m := by
  fin_cases m <;> simp [phiMatB, hodgeCol_add_const]

private lemma phiMatAB_add_const (c : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) (m : Fin 4) :
    phiMatAB (fun i => z i + c) m = phiMatAB z m := by
  simp [phiMatAB, hodgeCol_add_const]

private lemma hodgeCol_linearIndependent {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) :
    LinearIndependent ℂ (hodgeCol z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcol : (hodgeFrame4 z) *ᵥ c = 0 := by
    ext μ
    change ∑ k : Fin 4, hodgeCol z k μ * c k = 0
    have hcμ := congrFun hc μ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcμ
    simpa only [mul_comm] using hcμ
  by_contra hc_ne
  have h0 : (hodgeFrame4 z).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨c, fun h => hc_ne (fun i => congrFun h i), hcol⟩
  rw [det_hodgeFrame4_eq_gramDet4] at h0
  exact hdet h0

private lemma phiMatAB_span {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ u : Fin 4 → ℂ, M = ∑ m : Fin 4, u m • phiMatAB z m := by
  have hli : LinearIndependent ℂ (hodgeCol z) := hodgeCol_linearIndependent hdet
  have hsp : Submodule.span ℂ (Set.range (hodgeCol z)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hv : spinor_to_vec M ∈ Submodule.span ℂ (Set.range (hodgeCol z)) := by
    rw [hsp]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨u, hu⟩ := hv
  refine ⟨u, ?_⟩
  have hM := congrArg vec_to_spinor hu
  rw [vec_to_spinor_right_inv] at hM
  rw [← hM]
  have h_lin : ∀ (s : Finset (Fin 4)) (g : Fin 4 → Fin 4 → ℂ),
      vec_to_spinor (∑ m ∈ s, u m • g m) = ∑ m ∈ s, u m • vec_to_spinor (g m) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext i j; simp [vec_to_spinor]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, vec_to_spinor_add, vec_to_spinor_smul, ih]
  exact h_lin Finset.univ (hodgeCol z)

private lemma symSpinorA_eq_of_bilin_zero {u v : Fin 4 → ℂ}
    (hbil : complexMinkowskiBilin u v = 0) :
    symSpinorA u v = (2 : ℂ) • (vec_to_spinor u * sl2cInvMat4 (vec_to_spinor v) * jMat) := by
  dsimp [symSpinorA]
  rw [Matrix.mul_assoc (vec_to_spinor u), Matrix.mul_assoc (vec_to_spinor v),
    jMat_mul_transpose_eq_sl2cInvMat_mul_jMat, jMat_mul_transpose_eq_sl2cInvMat_mul_jMat,
    ← Matrix.mul_assoc (vec_to_spinor u), ← Matrix.mul_assoc (vec_to_spinor v), ← Matrix.sub_mul]
  have hpol := vec_to_spinor_polarize_bilin u v
  rw [hbil, mul_zero, zero_smul, add_eq_zero_iff_eq_neg] at hpol
  rw [hpol]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

private lemma symSpinorB_eq_of_bilin_zero {u v : Fin 4 → ℂ}
    (hbil : complexMinkowskiBilin u v = 0) :
    symSpinorB u v = (-2 : ℂ) • (jMat * sl2cInvMat4 (vec_to_spinor v) * vec_to_spinor u) := by
  dsimp [symSpinorB]
  rw [transpose_mul_jMat_eq_jMat_mul_sl2cInvMat, transpose_mul_jMat_eq_jMat_mul_sl2cInvMat,
    Matrix.mul_assoc jMat, Matrix.mul_assoc jMat]
  have hpol := sl2cInvMat_vec_to_spinor_polarize_bilin u v
  rw [hbil, mul_zero, zero_smul, add_eq_zero_iff_eq_neg] at hpol
  rw [hpol]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

private lemma symSpinorA_transpose (u v : Fin 4 → ℂ) :
    (symSpinorA u v)ᵀ = symSpinorA u v := by
  have hjT : jMatᵀ = -jMat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jMat]
  dsimp [symSpinorA]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hjT,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply]
  ring

private lemma symSpinorB_transpose (u v : Fin 4 → ℂ) :
    (symSpinorB u v)ᵀ = symSpinorB u v := by
  have hjT : jMatᵀ = -jMat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jMat]
  dsimp [symSpinorB]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hjT,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply]
  ring

private lemma phiMatA_linearIndependent {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) :
    LinearIndependent ℂ (phiMatA z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hT := congrArg Matrix.transpose hc
  have hsumT : (∑ m : Fin 4, c m • phiMatA z m)ᵀ =
      (-c 0) • jMat + (c 1 • symSpinorA (hodgeCol z 0) (hodgeCol z 3) +
        c 2 • symSpinorA (hodgeCol z 1) (hodgeCol z 3) +
        c 3 • symSpinorA (hodgeCol z 2) (hodgeCol z 3)) := by
    rw [Fin.sum_univ_four, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul]
    have hjT : (phiMatA z 0)ᵀ = -jMat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [phiMatA, jMat]
    rw [hjT, smul_neg, ← neg_smul]
    change (-c 0) • jMat + c 1 • (symSpinorA (hodgeCol z 0) (hodgeCol z 3))ᵀ +
      c 2 • (symSpinorA (hodgeCol z 1) (hodgeCol z 3))ᵀ +
      c 3 • (symSpinorA (hodgeCol z 2) (hodgeCol z 3))ᵀ = _
    rw [symSpinorA_transpose, symSpinorA_transpose, symSpinorA_transpose]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.transpose_zero] at hT
  rw [hsumT] at hT
  rw [Fin.sum_univ_four] at hc
  have hc0 : c 0 = 0 := by
    have hadd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (congrArg₂ (· + ·) hc hT)
    have h_eq : (c 0 * phiMatA z 0 0 1 + c 1 * phiMatA z 1 0 1 + c 2 * phiMatA z 2 0 1 +
        c 3 * phiMatA z 3 0 1) +
        ((-c 0) * jMat 0 1 + (c 1 * symSpinorA (hodgeCol z 0) (hodgeCol z 3) 0 1 +
          c 2 * symSpinorA (hodgeCol z 1) (hodgeCol z 3) 0 1 +
          c 3 * symSpinorA (hodgeCol z 2) (hodgeCol z 3) 0 1)) = 0 := by
      change _ = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at hadd
      rw [Matrix.zero_apply, add_zero] at hadd
      exact hadd
    have h_two : 2 * (c 1 * symSpinorA (hodgeCol z 0) (hodgeCol z 3) 0 1 +
        c 2 * symSpinorA (hodgeCol z 1) (hodgeCol z 3) 0 1 +
        c 3 * symSpinorA (hodgeCol z 2) (hodgeCol z 3) 0 1) = 0 := by
      dsimp [phiMatA] at h_eq
      linear_combination h_eq
    have h_part : c 1 * symSpinorA (hodgeCol z 0) (hodgeCol z 3) 0 1 +
        c 2 * symSpinorA (hodgeCol z 1) (hodgeCol z 3) 0 1 +
        c 3 * symSpinorA (hodgeCol z 2) (hodgeCol z 3) 0 1 = 0 :=
      (mul_eq_zero.mp h_two).resolve_left (by norm_num)
    have h01 := congrFun (congrFun hc 0) 1
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h01
    have hj01' : jMat 0 1 = 1 := by simp [jMat]
    dsimp [phiMatA] at h01
    change c 0 * jMat 0 1 + c 1 * symSpinorA (hodgeCol z 0) (hodgeCol z 3) 0 1 +
      c 2 * symSpinorA (hodgeCol z 1) (hodgeCol z 3) 0 1 +
      c 3 * symSpinorA (hodgeCol z 2) (hodgeCol z 3) 0 1 = 0 at h01
    rw [hj01', mul_one] at h01
    linear_combination h01 - h_part
  rw [hc0, zero_smul, zero_add] at hc
  let u : Fin 4 → ℂ := c 1 • hodgeCol z 0 + c 2 • hodgeCol z 1 + c 3 • hodgeCol z 2
  have hbil : complexMinkowskiBilin u (hodgeCol z 3) = 0 := by
    have hb0 : complexMinkowskiBilin (hodgeCol z 0) (hodgeCol z 3) = 0 :=
      complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 0
    have hb1 : complexMinkowskiBilin (hodgeCol z 1) (hodgeCol z 3) = 0 :=
      complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 1
    have hb2 : complexMinkowskiBilin (hodgeCol z 2) (hodgeCol z 3) = 0 :=
      complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 2
    simp only [u, complexMinkowskiBilin, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h_exp : ∀ (w₁ w₂ w₃ : Fin 4 → ℂ),
        (∑ μ : Fin 4, (c 1 * w₁ μ + c 2 * w₂ μ + c 3 * w₃ μ) *
          ∑ ν : Fin 4, minkowskiMetric μ ν * hodgeCol z 3 ν) =
        c 1 * complexMinkowskiBilin w₁ (hodgeCol z 3) +
          c 2 * complexMinkowskiBilin w₂ (hodgeCol z 3) +
          c 3 * complexMinkowskiBilin w₃ (hodgeCol z 3) := by
      intro w₁ w₂ w₃
      simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [h_exp, hb0, hb1, hb2]
    ring
  have hsym_u : symSpinorA u (hodgeCol z 3) = 0 := by
    have h_lin : symSpinorA u (hodgeCol z 3) =
        c 1 • phiMatA z 1 + c 2 • phiMatA z 2 + c 3 • phiMatA z 3 := by
      dsimp [u, symSpinorA, phiMatA]
      rw [vec_to_spinor_add, vec_to_spinor_add, vec_to_spinor_smul, vec_to_spinor_smul,
        vec_to_spinor_smul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.transpose_add, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h_lin, hc]
  rw [symSpinorA_eq_of_bilin_zero hbil] at hsym_u
  have h_prod0 : vec_to_spinor u * sl2cInvMat4 (vec_to_spinor (hodgeCol z 3)) * jMat = 0 :=
    smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by norm_num : (2 : ℂ) ≠ 0)
      (hsym_u.trans (smul_zero 2).symm)
  have h_mul_j : vec_to_spinor u * sl2cInvMat4 (vec_to_spinor (hodgeCol z 3)) = 0 := by
    have h1 := congrArg (· * jMat) h_prod0
    rw [Matrix.mul_assoc, jMat_mul_jMat, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul,
      neg_eq_zero] at h1
    exact h1
  have h_mul_e3 : vec_to_spinor u *
      (sl2cInvMat4 (vec_to_spinor (hodgeCol z 3)) * vec_to_spinor (hodgeCol z 3)) = 0 := by
    rw [← Matrix.mul_assoc, h_mul_j, Matrix.zero_mul]
  rw [sl2cInvMat4_mul_mat2, vec_to_spinor_det] at h_mul_e3
  have he3_sq : complexMinkowskiSq (hodgeCol z 3) ≠ 0 := by
    change complexMinkowskiSq (hodgeVec4 z) ≠ 0
    rw [complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4]
    exact neg_ne_zero.mpr hdet
  rw [complexMinkowskiSq_explicit] at he3_sq
  rw [Matrix.mul_smul, Matrix.mul_one] at h_mul_e3
  have hXu : vec_to_spinor u = 0 :=
    smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) he3_sq (h_mul_e3.trans (smul_zero _).symm)
  have hu0 : u = 0 := by
    have h := congrArg spinor_to_vec hXu
    rw [spinor_to_vec_left_inv] at h
    exact h.trans (by ext μ; fin_cases μ <;> simp [spinor_to_vec])
  have hli := hodgeCol_linearIndependent hdet
  rw [Fintype.linearIndependent_iff] at hli
  have hu_sum : ∑ k : Fin 4, (if k = 0 then c 1 else if k = 1 then c 2 else if k = 2 then c 3
      else 0) • hodgeCol z k = 0 := by
    rw [Fin.sum_univ_four]
    simpa [u] using hu0
  have hcoeff := hli _ hu_sum
  intro k
  fin_cases k
  · exact hc0
  · exact hcoeff 0
  · exact hcoeff 1
  · exact hcoeff 2

private lemma phiMatB_linearIndependent {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) :
    LinearIndependent ℂ (phiMatB z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hT := congrArg Matrix.transpose hc
  have hsumT : (∑ m : Fin 4, c m • phiMatB z m)ᵀ =
      (-c 0) • jMat + (c 1 • symSpinorB (hodgeCol z 0) (hodgeCol z 3) +
        c 2 • symSpinorB (hodgeCol z 1) (hodgeCol z 3) +
        c 3 • symSpinorB (hodgeCol z 2) (hodgeCol z 3)) := by
    rw [Fin.sum_univ_four, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul]
    have hjT : (phiMatB z 0)ᵀ = -jMat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [phiMatB, jMat]
    rw [hjT, smul_neg, ← neg_smul]
    change (-c 0) • jMat + c 1 • (symSpinorB (hodgeCol z 0) (hodgeCol z 3))ᵀ +
      c 2 • (symSpinorB (hodgeCol z 1) (hodgeCol z 3))ᵀ +
      c 3 • (symSpinorB (hodgeCol z 2) (hodgeCol z 3))ᵀ = _
    rw [symSpinorB_transpose, symSpinorB_transpose, symSpinorB_transpose]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.transpose_zero] at hT
  rw [hsumT] at hT
  rw [Fin.sum_univ_four] at hc
  have hc0 : c 0 = 0 := by
    have hadd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (congrArg₂ (· + ·) hc hT)
    have h_eq : (c 0 * phiMatB z 0 0 1 + c 1 * phiMatB z 1 0 1 + c 2 * phiMatB z 2 0 1 +
        c 3 * phiMatB z 3 0 1) +
        ((-c 0) * jMat 0 1 + (c 1 * symSpinorB (hodgeCol z 0) (hodgeCol z 3) 0 1 +
          c 2 * symSpinorB (hodgeCol z 1) (hodgeCol z 3) 0 1 +
          c 3 * symSpinorB (hodgeCol z 2) (hodgeCol z 3) 0 1)) = 0 := by
      change _ = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at hadd
      rw [Matrix.zero_apply, add_zero] at hadd
      exact hadd
    have h_two : 2 * (c 1 * symSpinorB (hodgeCol z 0) (hodgeCol z 3) 0 1 +
        c 2 * symSpinorB (hodgeCol z 1) (hodgeCol z 3) 0 1 +
        c 3 * symSpinorB (hodgeCol z 2) (hodgeCol z 3) 0 1) = 0 := by
      dsimp [phiMatB] at h_eq
      linear_combination h_eq
    have h_part : c 1 * symSpinorB (hodgeCol z 0) (hodgeCol z 3) 0 1 +
        c 2 * symSpinorB (hodgeCol z 1) (hodgeCol z 3) 0 1 +
        c 3 * symSpinorB (hodgeCol z 2) (hodgeCol z 3) 0 1 = 0 :=
      (mul_eq_zero.mp h_two).resolve_left (by norm_num)
    have h01 := congrFun (congrFun hc 0) 1
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h01
    have hj01' : jMat 0 1 = 1 := by simp [jMat]
    dsimp [phiMatB] at h01
    change c 0 * jMat 0 1 + c 1 * symSpinorB (hodgeCol z 0) (hodgeCol z 3) 0 1 +
      c 2 * symSpinorB (hodgeCol z 1) (hodgeCol z 3) 0 1 +
      c 3 * symSpinorB (hodgeCol z 2) (hodgeCol z 3) 0 1 = 0 at h01
    rw [hj01', mul_one] at h01
    linear_combination h01 - h_part
  rw [hc0, zero_smul, zero_add] at hc
  let u : Fin 4 → ℂ := c 1 • hodgeCol z 0 + c 2 • hodgeCol z 1 + c 3 • hodgeCol z 2
  have hbil : complexMinkowskiBilin u (hodgeCol z 3) = 0 := by
    have hb0 : complexMinkowskiBilin (hodgeCol z 0) (hodgeCol z 3) = 0 :=
      complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 0
    have hb1 : complexMinkowskiBilin (hodgeCol z 1) (hodgeCol z 3) = 0 :=
      complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 1
    have hb2 : complexMinkowskiBilin (hodgeCol z 2) (hodgeCol z 3) = 0 :=
      complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 2
    simp only [u, complexMinkowskiBilin, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h_exp : ∀ (w₁ w₂ w₃ : Fin 4 → ℂ),
        (∑ μ : Fin 4, (c 1 * w₁ μ + c 2 * w₂ μ + c 3 * w₃ μ) *
          ∑ ν : Fin 4, minkowskiMetric μ ν * hodgeCol z 3 ν) =
        c 1 * complexMinkowskiBilin w₁ (hodgeCol z 3) +
          c 2 * complexMinkowskiBilin w₂ (hodgeCol z 3) +
          c 3 * complexMinkowskiBilin w₃ (hodgeCol z 3) := by
      intro w₁ w₂ w₃
      simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [h_exp, hb0, hb1, hb2]
    ring
  have hsym_u : symSpinorB u (hodgeCol z 3) = 0 := by
    have h_lin : symSpinorB u (hodgeCol z 3) =
        c 1 • phiMatB z 1 + c 2 • phiMatB z 2 + c 3 • phiMatB z 3 := by
      dsimp [u, symSpinorB, phiMatB]
      rw [vec_to_spinor_add, vec_to_spinor_add, vec_to_spinor_smul, vec_to_spinor_smul,
        vec_to_spinor_smul, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_smul, Matrix.add_mul, Matrix.add_mul,
        Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h_lin, hc]
  rw [symSpinorB_eq_of_bilin_zero hbil] at hsym_u
  have h_prod0 : jMat * sl2cInvMat4 (vec_to_spinor (hodgeCol z 3)) * vec_to_spinor u = 0 :=
    smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by norm_num : (-2 : ℂ) ≠ 0)
      (hsym_u.trans (smul_zero (-2)).symm)
  have h_mul_j : sl2cInvMat4 (vec_to_spinor (hodgeCol z 3)) * vec_to_spinor u = 0 := by
    have h1 := congrArg (jMat * ·) h_prod0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jMat_mul_jMat, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, Matrix.mul_zero, neg_eq_zero] at h1
    exact h1
  have h_mul_e3 : (vec_to_spinor (hodgeCol z 3) * sl2cInvMat4 (vec_to_spinor (hodgeCol z 3))) *
      vec_to_spinor u = 0 := by
    rw [Matrix.mul_assoc, h_mul_j, Matrix.mul_zero]
  rw [mat2_mul_sl2cInvMat4, vec_to_spinor_det] at h_mul_e3
  have he3_sq : complexMinkowskiSq (hodgeCol z 3) ≠ 0 := by
    change complexMinkowskiSq (hodgeVec4 z) ≠ 0
    rw [complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4]
    exact neg_ne_zero.mpr hdet
  rw [complexMinkowskiSq_explicit] at he3_sq
  rw [Matrix.smul_mul, Matrix.one_mul] at h_mul_e3
  have hXu : vec_to_spinor u = 0 :=
    smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) he3_sq (h_mul_e3.trans (smul_zero _).symm)
  have hu0 : u = 0 := by
    have h := congrArg spinor_to_vec hXu
    rw [spinor_to_vec_left_inv] at h
    exact h.trans (by ext μ; fin_cases μ <;> simp [spinor_to_vec])
  have hli := hodgeCol_linearIndependent hdet
  rw [Fintype.linearIndependent_iff] at hli
  have hu_sum : ∑ k : Fin 4, (if k = 0 then c 1 else if k = 1 then c 2 else if k = 2 then c 3
      else 0) • hodgeCol z k = 0 := by
    rw [Fin.sum_univ_four]
    simpa [u] using hu0
  have hcoeff := hli _ hu_sum
  intro k
  fin_cases k
  · exact hc0
  · exact hcoeff 0
  · exact hcoeff 1
  · exact hcoeff 2

private lemma phiMatA_span {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ u : Fin 4 → ℂ, M = ∑ m : Fin 4, u m • phiMatA z m := by
  have hli := phiMatA_linearIndependent hdet
  have hsp : Submodule.span ℂ (Set.range (phiMatA z)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one])
  have hM : M ∈ Submodule.span ℂ (Set.range (phiMatA z)) := by
    rw [hsp]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hM
  obtain ⟨u, hu⟩ := hM
  exact ⟨u, hu.symm⟩

private lemma phiMatB_span {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ u : Fin 4 → ℂ, M = ∑ m : Fin 4, u m • phiMatB z m := by
  have hli := phiMatB_linearIndependent hdet
  have hsp : Submodule.span ℂ (Set.range (phiMatB z)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one])
  have hM : M ∈ Submodule.span ℂ (Set.range (phiMatB z)) := by
    rw [hsp]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hM
  obtain ⟨u, hu⟩ := hM
  exact ⟨u, hu.symm⟩

private abbrev IdxA0 (K : ℕ) := Fin K × Fin 2
private abbrev IdxB0 (K : ℕ) := Fin K × Fin 2
private abbrev IdxA1 (K : ℕ) := (Fin K × Fin 2) ⊕ Unit
private abbrev IdxB1 (K : ℕ) := (Fin K × Fin 2) ⊕ Unit

private def RowIdx0 (K : ℕ) (ι : Type*) :=
  (Fin 4 → ι) × (IdxA0 K → Fin 2) × (IdxB0 K → Fin 2) × (Fin K → Fin 4) × (Fin K → Fin 4)

private def RowIdx1 (K : ℕ) (ι : Type*) :=
  (Fin 4 → ι) × (IdxA1 K → Fin 2) × (IdxB1 K → Fin 2) ×
    (Fin K → Fin 4) × (Fin K → Fin 4) × Fin 4

private abbrev RowIdx (K : ℕ) (ι : Type*) := RowIdx0 K ι ⊕ RowIdx1 K ι

private instance {K : ℕ} {ι : Type*} [Fintype ι] : Fintype (RowIdx0 K ι) :=
  inferInstanceAs (Fintype ((Fin 4 → ι) × (IdxA0 K → Fin 2) × (IdxB0 K → Fin 2) ×
    (Fin K → Fin 4) × (Fin K → Fin 4)))

private instance {K : ℕ} {ι : Type*} [Fintype ι] : Fintype (RowIdx1 K ι) :=
  inferInstanceAs (Fintype ((Fin 4 → ι) × (IdxA1 K → Fin 2) × (IdxB1 K → Fin 2) ×
    (Fin K → Fin 4) × (Fin K → Fin 4) × Fin 4))

private def cTensor0 {ι : Type*} [Fintype ι] [DecidableEq ι] (R : HolomorphicLorentzRep ι)
    (α β : Fin 4 → ι) (a b : IdxA0 (maxBideg R) → Fin 2)
    (c d : IdxB0 (maxBideg R) → Fin 2) : ℂ :=
  polBihom (q0Hom R α β) (fun i => matUnit (a i) (b i)) (fun j => matUnit (c j) (d j))

private def cTensor1 {ι : Type*} [Fintype ι] [DecidableEq ι] (R : HolomorphicLorentzRep ι)
    (α β : Fin 4 → ι) (a b : IdxA1 (maxBideg R) → Fin 2)
    (c d : IdxB1 (maxBideg R) → Fin 2) : ℂ :=
  polBihom (q1Hom R α β) (fun i => matUnit (a i) (b i)) (fun j => matUnit (c j) (d j))

private def lMat0 {ι : Type*} [Fintype ι] [DecidableEq ι] (R : HolomorphicLorentzRep ι)
    (z : Fin 4 → Fin 4 → ℂ) (ρ : RowIdx0 (maxBideg R) ι) (α : Fin 4 → ι) : ℂ :=
  let (β, b, d, mA, mB) := ρ
  ∑ a : IdxA0 (maxBideg R) → Fin 2, ∑ c : IdxB0 (maxBideg R) → Fin 2,
    cTensor0 R α β a b c d *
      (∏ k : Fin (maxBideg R), phiMatA z (mA k) (a (k, 0)) (a (k, 1))) *
      (∏ l : Fin (maxBideg R), phiMatB z (mB l) (c (l, 0)) (c (l, 1)))

private def lMat1 {ι : Type*} [Fintype ι] [DecidableEq ι] (R : HolomorphicLorentzRep ι)
    (z : Fin 4 → Fin 4 → ℂ) (ρ : RowIdx1 (maxBideg R) ι) (α : Fin 4 → ι) : ℂ :=
  let (β, b, d, mA, mB, mAB) := ρ
  ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
    cTensor1 R α β a b c d *
      (∏ k : Fin (maxBideg R),
        phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
      (∏ l : Fin (maxBideg R),
        phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
      phiMatAB z mAB (a (Sum.inr ())) (c (Sum.inr ()))

private def lMat {ι : Type*} [Fintype ι] [DecidableEq ι] (R : HolomorphicLorentzRep ι)
    (z : Fin 4 → Fin 4 → ℂ) : Matrix (RowIdx (maxBideg R) ι) (Fin 4 → ι) ℂ :=
  Matrix.of fun ρ α => match ρ with
    | Sum.inl ρ₀ => lMat0 R z ρ₀ α
    | Sum.inr ρ₁ => lMat1 R z ρ₁ α

private lemma differentiable_finset_prod {ι' E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι') (f : ι' → E → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_finset_prod {ι' E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι') (f : ι' → E → ℂ) {U : Set E}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_cfg_entry (i μ : Fin 4) :
    Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => z i μ) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fin 4 → ℂ) i)).differentiable

private lemma differentiable_hodgeCol (k : Fin 4) (μ : Fin 4) :
    Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => hodgeCol z k μ) := by
  have hdiff_diff : ∀ i j : Fin 4,
      Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => z i μ - z j μ) :=
    fun i j => (differentiable_cfg_entry i μ).sub (differentiable_cfg_entry j μ)
  fin_cases k
  · exact hdiff_diff 0 1
  · exact hdiff_diff 1 2
  · exact hdiff_diff 2 3
  · change Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ =>
      minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) *
        (Matrix.of fun i a : Fin 3 => diffTuple4 z a (μ.succAbove i)).det)
    refine Differentiable.const_mul ?_ _
    have hM : ∀ i a : Fin 3, Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ =>
        diffTuple4 z a (μ.succAbove i)) := fun i a => by
      have hd : ∀ u v : Fin 4,
          Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ =>
            z u (μ.succAbove i) - z v (μ.succAbove i)) := fun u v =>
        (differentiable_cfg_entry u (μ.succAbove i)).sub
          (differentiable_cfg_entry v (μ.succAbove i))
      fin_cases a
      · exact hd 0 1
      · exact hd 1 2
      · exact hd 2 3
    have hdet_exp : (fun z : Fin 4 → Fin 4 → ℂ =>
        (Matrix.of fun i a : Fin 3 => diffTuple4 z a (μ.succAbove i)).det) =
        fun z => ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin 3, diffTuple4 z i (μ.succAbove (σ i)) := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_exp]
    refine Differentiable.fun_sum fun σ _ => Differentiable.const_mul ?_ _
    exact differentiable_finset_prod Finset.univ _ fun i _ => hM (σ i) i

private lemma differentiable_vec_to_spinor_hodgeCol (k : Fin 4) (a b : Fin 2) :
    Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => vec_to_spinor (hodgeCol z k) a b) := by
  have h_eq : (fun z : Fin 4 → Fin 4 → ℂ => vec_to_spinor (hodgeCol z k) a b) =
      fun z => hodgeCol z k 0 * sigma_0 a b + hodgeCol z k 1 * sigma_1 a b +
        hodgeCol z k 2 * sigma_2 a b + hodgeCol z k 3 * sigma_3 a b := rfl
  rw [h_eq]
  exact ((((differentiable_hodgeCol k 0).mul_const _).add
    ((differentiable_hodgeCol k 1).mul_const _)).add
    ((differentiable_hodgeCol k 2).mul_const _)).add
    ((differentiable_hodgeCol k 3).mul_const _)

private lemma differentiable_phiMatA (m : Fin 4) (a b : Fin 2) :
    Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => phiMatA z m a b) := by
  have hsym : ∀ k₁ k₂ : Fin 4,
      Differentiable ℂ (fun z => symSpinorA (hodgeCol z k₁) (hodgeCol z k₂) a b) := by
    intro k₁ k₂
    have hmul : ∀ u₁ u₂ : Fin 4, ∀ r s : Fin 2,
        Differentiable ℂ (fun z =>
          (vec_to_spinor (hodgeCol z u₁) * jMat * (vec_to_spinor (hodgeCol z u₂))ᵀ) r s) := by
      intro u₁ u₂ r s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      refine Differentiable.add
        (Differentiable.mul ?_ (differentiable_vec_to_spinor_hodgeCol u₂ s 0))
        (Differentiable.mul ?_ (differentiable_vec_to_spinor_hodgeCol u₂ s 1))
      · exact ((differentiable_vec_to_spinor_hodgeCol u₁ r 0).mul_const _).add
          ((differentiable_vec_to_spinor_hodgeCol u₁ r 1).mul_const _)
      · exact ((differentiable_vec_to_spinor_hodgeCol u₁ r 0).mul_const _).add
          ((differentiable_vec_to_spinor_hodgeCol u₁ r 1).mul_const _)
    exact (hmul k₁ k₂ a b).sub (hmul k₂ k₁ a b)
  fin_cases m
  · exact differentiable_const _
  · exact hsym 0 3
  · exact hsym 1 3
  · exact hsym 2 3

private lemma differentiable_phiMatB (m : Fin 4) (a b : Fin 2) :
    Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => phiMatB z m a b) := by
  have hsym : ∀ k₁ k₂ : Fin 4,
      Differentiable ℂ (fun z => symSpinorB (hodgeCol z k₁) (hodgeCol z k₂) a b) := by
    intro k₁ k₂
    have hmul : ∀ u₁ u₂ : Fin 4, ∀ r s : Fin 2,
        Differentiable ℂ (fun z =>
          ((vec_to_spinor (hodgeCol z u₁))ᵀ * jMat * vec_to_spinor (hodgeCol z u₂)) r s) := by
      intro u₁ u₂ r s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      refine Differentiable.add
        (Differentiable.mul ?_ (differentiable_vec_to_spinor_hodgeCol u₂ 0 s))
        (Differentiable.mul ?_ (differentiable_vec_to_spinor_hodgeCol u₂ 1 s))
      · exact ((differentiable_vec_to_spinor_hodgeCol u₁ 0 r).mul_const _).add
          ((differentiable_vec_to_spinor_hodgeCol u₁ 1 r).mul_const _)
      · exact ((differentiable_vec_to_spinor_hodgeCol u₁ 0 r).mul_const _).add
          ((differentiable_vec_to_spinor_hodgeCol u₁ 1 r).mul_const _)
    exact (hmul k₁ k₂ a b).sub (hmul k₂ k₁ a b)
  fin_cases m
  · exact differentiable_const _
  · exact hsym 0 3
  · exact hsym 1 3
  · exact hsym 2 3

private lemma differentiable_lMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (ρ : RowIdx (maxBideg R) ι) (α : Fin 4 → ι) :
    Differentiable ℂ (fun z => lMat R z ρ α) := by
  rcases ρ with ⟨β, b, d, mA, mB⟩ | ⟨β, b, d, mA, mB, mAB⟩
  · refine Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun c _ => ?_
    refine (Differentiable.const_mul ?_ _).mul ?_
    · exact differentiable_finset_prod Finset.univ _ fun k _ => differentiable_phiMatA (mA k) _ _
    · exact differentiable_finset_prod Finset.univ _ fun l _ => differentiable_phiMatB (mB l) _ _
  · refine Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun c _ => ?_
    refine ((Differentiable.const_mul ?_ _).mul ?_).mul ?_
    · exact differentiable_finset_prod Finset.univ _ fun k _ => differentiable_phiMatA (mA k) _ _
    · exact differentiable_finset_prod Finset.univ _ fun l _ => differentiable_phiMatB (mB l) _ _
    · exact differentiable_vec_to_spinor_hodgeCol mAB _ _

private lemma lMat_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (c : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) :
    lMat R (fun i => z i + c) = lMat R z := by
  ext ρ α
  rcases ρ with ⟨β, b, d, mA, mB⟩ | ⟨β, b, d, mA, mB, mAB⟩
  · simp [lMat, lMat0, phiMatA_add_const, phiMatB_add_const]
  · simp [lMat, lMat1, phiMatA_add_const, phiMatB_add_const, phiMatAB_add_const]

private lemma prod_mul_matUnit_left (A_h : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) :
    A_h * matUnit x y = ∑ r : Fin 2, A_h r x • matUnit r y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
    Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;> simp

private lemma tensor_contract_equivariant {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    (C : (ιA → Fin 2) → (ιB → Fin 2) → ℂ)
    (P P' : (ιA → Fin 2) → (ιB → Fin 2) → ℂ)
    (MA : ιA → Matrix (Fin 2) (Fin 2) ℂ) (MB : ιB → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ a c, P' a c = ∑ a', ∑ c',
      (∏ i, MA i (a i) (a' i)) * (∏ j, MB j (c j) (c' j)) * P a' c') :
    ∑ a, ∑ c, C a c * P' a c =
      ∑ a', ∑ c', P a' c' *
        ∑ a, ∑ c, (∏ i, MA i (a i) (a' i)) * (∏ j, MB j (c j) (c' j)) * C a c := by
  simp_rw [hP, Finset.mul_sum]
  have h1 : ∀ a : ιA → Fin 2,
      (∑ c : ιB → Fin 2, ∑ a' : ιA → Fin 2, ∑ c' : ιB → Fin 2,
        C a c * ((∏ i, MA i (a i) (a' i)) * (∏ j, MB j (c j) (c' j)) * P a' c')) =
      ∑ a' : ιA → Fin 2, ∑ c' : ιB → Fin 2, P a' c' *
        ∑ c : ιB → Fin 2, (∏ i, MA i (a i) (a' i)) * (∏ j, MB j (c j) (c' j)) * C a c := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma polBihom_mul_left_matUnit {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] {P : MvPolynomial PolyVar ℂ}
    (hP : IsBihomogeneous (Fintype.card ιA) (Fintype.card ιB) P)
    (A_h B_h : Matrix (Fin 2) (Fin 2) ℂ)
    (a' b : ιA → Fin 2) (c' d : ιB → Fin 2) :
    ∑ a : ιA → Fin 2, ∑ c : ιB → Fin 2,
      (∏ i : ιA, A_h (a i) (a' i)) * (∏ j : ιB, B_h (c j) (c' j)) *
        polBihom P (fun i => matUnit (a i) (b i)) (fun j => matUnit (c j) (d j)) =
      polBihom P (fun i => A_h * matUnit (a' i) (b i))
        (fun j => B_h * matUnit (c' j) (d j)) := by
  symm
  rw [polBihom_sum_expand hP]
  have h_kill_b : ∀ (a b' : ιA → Fin 2),
      (∏ i : ιA, (A_h * matUnit (a' i) (b i)) (a i) (b' i)) =
      if b' = b then ∏ i : ιA, A_h (a i) (a' i) else 0 := by
    intro a b'
    have h_entry : ∀ i : ιA,
        (A_h * matUnit (a' i) (b i)) (a i) (b' i) =
          A_h (a i) (a' i) * (if b' i = b i then 1 else 0) := by
      intro i
      rw [prod_mul_matUnit_left]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single (a i)]
      · simp [eq_comm]
      · intro r _ hr; simp [hr.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h_entry]
    by_cases hb : b' = b
    · rw [ite_eq_left hb]
      refine Finset.prod_congr rfl fun i _ => by simp [hb]
    · rw [ite_eq_right hb]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have h_kill_d : ∀ (c d' : ιB → Fin 2),
      (∏ j : ιB, (B_h * matUnit (c' j) (d j)) (c j) (d' j)) =
      if d' = d then ∏ j : ιB, B_h (c j) (c' j) else 0 := by
    intro c d'
    have h_entry : ∀ j : ιB,
        (B_h * matUnit (c' j) (d j)) (c j) (d' j) =
          B_h (c j) (c' j) * (if d' j = d j then 1 else 0) := by
      intro j
      rw [prod_mul_matUnit_left]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single (c j)]
      · simp [eq_comm]
      · intro r _ hr; simp [hr.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h_entry]
    by_cases hd : d' = d
    · rw [ite_eq_left hd]
      refine Finset.prod_congr rfl fun j _ => by simp [hd]
    · rw [ite_eq_right hd]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [h_kill_b, h_kill_d]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single d]
    · simp only [↓reduceIte]
    · intro d' _ hd'; simp [hd']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro b' _ hb'; simp [hb']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma prod_phiMatA_lorentz (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ)
    (n : ℕ) (mA : Fin n → Fin 4) (a : IdxA0 n → Fin 2) :
    (∏ k : Fin n, phiMatA (spinorPhi h • z) (mA k) (a (k, 0)) (a (k, 1))) =
      ∑ a' : IdxA0 n → Fin 2, (∏ i, h.1.1 (a i) (a' i)) *
        (∏ k : Fin n, phiMatA z (mA k) (a' (k, 0)) (a' (k, 1))) := by
  have h1 : ∀ k, phiMatA (spinorPhi h • z) (mA k) (a (k, 0)) (a (k, 1)) =
      ∑ p : Fin 2 × Fin 2,
        (h.1.1 (a (k, 0)) p.1 * h.1.1 (a (k, 1)) p.2) * phiMatA z (mA k) p.1 p.2 := by
    intro k
    rw [phiMatA_lorentz]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type]
    ring
  simp_rw [h1, Fintype.prod_sum]
  let eqvA : (IdxA0 n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) :=
    { toFun := fun f k => (f (k, 0), f (k, 1))
      invFun := fun g p => if p.2 = 0 then (g p.1).1 else (g p.1).2
      left_inv := fun f => by ext ⟨k, i⟩; fin_cases i <;> simp
      right_inv := fun g => by ext k <;> simp }
  let fA : (IdxA0 n → Fin 2) → ℂ := fun f =>
    (∏ i, h.1.1 (a i) (f i)) * (∏ k : Fin n, phiMatA z (mA k) (f (k, 0)) (f (k, 1)))
  have h_eqv : ∑ f, fA f = ∑ g : Fin n → Fin 2 × Fin 2, ∏ k : Fin n,
      (h.1.1 (a (k, 0)) (g k).1 * h.1.1 (a (k, 1)) (g k).2) *
        phiMatA z (mA k) (g k).1 (g k).2 := by
    refine Fintype.sum_equiv eqvA fA _ fun f => ?_
    dsimp [fA, eqvA]
    rw [Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two]
    rw [← Finset.prod_mul_distrib]
  exact h_eqv.symm

private lemma prod_phiMatB_lorentz (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ)
    (n : ℕ) (mB : Fin n → Fin 4) (c : IdxB0 n → Fin 2) :
    (∏ l : Fin n, phiMatB (spinorPhi h • z) (mB l) (c (l, 0)) (c (l, 1))) =
      ∑ c' : IdxB0 n → Fin 2, (∏ j, h.2.1 (c j) (c' j)) *
        (∏ l : Fin n, phiMatB z (mB l) (c' (l, 0)) (c' (l, 1))) := by
  have h1 : ∀ l, phiMatB (spinorPhi h • z) (mB l) (c (l, 0)) (c (l, 1)) =
      ∑ p : Fin 2 × Fin 2,
        (h.2.1 (c (l, 0)) p.1 * h.2.1 (c (l, 1)) p.2) * phiMatB z (mB l) p.1 p.2 := by
    intro l
    rw [phiMatB_lorentz]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type]
    ring
  simp_rw [h1, Fintype.prod_sum]
  let eqvB : (IdxB0 n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) :=
    { toFun := fun f l => (f (l, 0), f (l, 1))
      invFun := fun g p => if p.2 = 0 then (g p.1).1 else (g p.1).2
      left_inv := fun f => by ext ⟨l, j⟩; fin_cases j <;> simp
      right_inv := fun g => by ext l <;> simp }
  let fB : (IdxB0 n → Fin 2) → ℂ := fun f =>
    (∏ j, h.2.1 (c j) (f j)) * (∏ l : Fin n, phiMatB z (mB l) (f (l, 0)) (f (l, 1)))
  have h_eqv : ∑ f, fB f = ∑ g : Fin n → Fin 2 × Fin 2, ∏ l : Fin n,
      (h.2.1 (c (l, 0)) (g l).1 * h.2.1 (c (l, 1)) (g l).2) *
        phiMatB z (mB l) (g l).1 (g l).2 := by
    refine Fintype.sum_equiv eqvB fB _ fun f => ?_
    dsimp [fB, eqvB]
    rw [Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two]
    rw [← Finset.prod_mul_distrib]
  exact h_eqv.symm

private lemma lMat0_equivariant_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ)
    (ρ : RowIdx0 (maxBideg R) ι) (α : Fin 4 → ι) :
    lMat0 R (spinorPhi h • z) ρ α =
      ∑ γ : Fin 4 → ι, lMat0 R z ρ γ * Tm R 4 h⁻¹ γ α := by
  rcases ρ with ⟨β, b, d, mA, mB⟩
  have hcardA : Fintype.card (IdxA0 (maxBideg R)) = 2 * maxBideg R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hcardB : Fintype.card (IdxB0 (maxBideg R)) = 2 * maxBideg R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hbi : ∀ γ, IsBihomogeneous (Fintype.card (IdxA0 (maxBideg R)))
      (Fintype.card (IdxB0 (maxBideg R))) (q0Hom R γ β) := fun γ =>
    hcardA ▸ hcardB ▸ isBihomogeneous_q0Hom R γ β
  let P : (IdxA0 (maxBideg R) → Fin 2) → (IdxB0 (maxBideg R) → Fin 2) → ℂ := fun a c =>
    (∏ k : Fin (maxBideg R), phiMatA z (mA k) (a (k, 0)) (a (k, 1))) *
      (∏ l : Fin (maxBideg R), phiMatB z (mB l) (c (l, 0)) (c (l, 1)))
  let P' : (IdxA0 (maxBideg R) → Fin 2) → (IdxB0 (maxBideg R) → Fin 2) → ℂ := fun a c =>
    (∏ k : Fin (maxBideg R), phiMatA (spinorPhi h • z) (mA k) (a (k, 0)) (a (k, 1))) *
      (∏ l : Fin (maxBideg R), phiMatB (spinorPhi h • z) (mB l) (c (l, 0)) (c (l, 1)))
  have hP : ∀ a c, P' a c = ∑ a', ∑ c',
      (∏ i, h.1.1 (a i) (a' i)) * (∏ j, h.2.1 (c j) (c' j)) * P a' c' := by
    intro a c
    dsimp [P', P]
    rw [prod_phiMatA_lorentz h z (maxBideg R) mA a,
      prod_phiMatB_lorentz h z (maxBideg R) mB c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have h_lhs : lMat0 R (spinorPhi h • z) (β, b, d, mA, mB) α =
      ∑ a, ∑ c, cTensor0 R α β a b c d * P' a c := by
    dsimp [lMat0, P']
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have h_step := tensor_contract_equivariant (fun a c => cTensor0 R α β a b c d) P P'
    (fun _ => h.1.1) (fun _ => h.2.1) hP
  rw [h_lhs, h_step]
  have h_inner : ∀ a' c',
      (∑ a, ∑ c, (∏ i, h.1.1 (a i) (a' i)) * (∏ j, h.2.1 (c j) (c' j)) *
        cTensor0 R α β a b c d) =
      ∑ γ : Fin 4 → ι, cTensor0 R γ β a' b c' d * Tm R 4 h⁻¹ γ α := by
    intro a' c'
    dsimp [cTensor0]
    rw [polBihom_mul_left_matUnit (hbi α)]
    exact polBihom_linear_left_action (q0Hom R α β) (fun γ => q0Hom R γ β)
      (fun γ => Tm R 4 h⁻¹ γ α) h.1.1 h.2.1
      (fun A B => (q0Hom_q1Hom_equivariant R h α β A B).1)
      (fun i => matUnit (a' i) (b i)) (fun j => matUnit (c' j) (d j))
  simp_rw [h_inner]
  have h_pull : (∑ a', ∑ c', P a' c' * ∑ γ : Fin 4 → ι,
      cTensor0 R γ β a' b c' d * Tm R 4 h⁻¹ γ α) =
      ∑ γ : Fin 4 → ι, (∑ a', ∑ c', cTensor0 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α := by
    have h1 : ∀ a' c',
        P a' c' * ∑ γ : Fin 4 → ι, cTensor0 R γ β a' b c' d * Tm R 4 h⁻¹ γ α =
          ∑ γ : Fin 4 → ι, (cTensor0 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α := by
      intro a' c'
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [h1]
    have h2 : ∀ a' : IdxA0 (maxBideg R) → Fin 2,
        (∑ c' : IdxB0 (maxBideg R) → Fin 2, ∑ γ : Fin 4 → ι,
          (cTensor0 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α) =
        ∑ γ : Fin 4 → ι, (∑ c' : IdxB0 (maxBideg R) → Fin 2,
          cTensor0 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α := by
      intro a'
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => (Finset.sum_mul _ _ _).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finset.sum_mul _ _ _).symm
  rw [h_pull]
  refine Finset.sum_congr rfl fun γ _ => congrArg (· * Tm R 4 h⁻¹ γ α) ?_
  dsimp [lMat0, P]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring

private lemma sum_sum_unit_eqv {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α ⊕ Unit → Fin 2) → ℂ) :
    (∑ x : α ⊕ Unit → Fin 2, f x) =
      ∑ x₀ : α → Fin 2, ∑ p : Fin 2, f (Sum.elim x₀ (fun _ => p)) := by
  let e : (α ⊕ Unit → Fin 2) ≃ (α → Fin 2) × Fin 2 :=
    { toFun := fun g => (fun i => g (Sum.inl i), g (Sum.inr ()))
      invFun := fun xp => Sum.elim xp.1 (fun _ => xp.2)
      left_inv := fun g => by ext s; rcases s with i | ⟨⟩ <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h := Fintype.sum_equiv e.symm (fun xp => f (Sum.elim xp.1 (fun _ => xp.2))) f
    fun _ => rfl
  exact h.symm.trans (Fintype.sum_prod_type _)

private lemma lMat1_P_lorentz {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (MA MB : Matrix (Fin 2) (Fin 2) ℂ)
    (PA0 : (α → Fin 2) → ℂ) (PB0 : (β → Fin 2) → ℂ) (PAB : Fin 2 → Fin 2 → ℂ)
    (PA0' PB0' PAB' : ℂ) (a : α ⊕ Unit → Fin 2) (c : β ⊕ Unit → Fin 2)
    (hA : PA0' = ∑ x : α → Fin 2, (∏ i, MA (a (Sum.inl i)) (x i)) * PA0 x)
    (hB : PB0' = ∑ y : β → Fin 2, (∏ j, MB (c (Sum.inl j)) (y j)) * PB0 y)
    (hAB : PAB' = ∑ p : Fin 2, ∑ q : Fin 2,
      MA (a (Sum.inr ())) p * MB (c (Sum.inr ())) q * PAB p q) :
    PA0' * PB0' * PAB' =
      ∑ a' : α ⊕ Unit → Fin 2, ∑ c' : β ⊕ Unit → Fin 2,
        (∏ i, MA (a i) (a' i)) * (∏ j, MB (c j) (c' j)) *
          (PA0 (fun i => a' (Sum.inl i)) * PB0 (fun j => c' (Sum.inl j)) *
            PAB (a' (Sum.inr ())) (c' (Sum.inr ()))) := by
  symm
  rw [sum_sum_unit_eqv]
  simp_rw [sum_sum_unit_eqv, Fintype.prod_sum_type, Fintype.prod_unique]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hA, hB, hAB, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => by
    have h_u1 : (default : Unit) = () := rfl
    rw [h_u1]
    ring

private lemma lMat1_equivariant_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ)
    (ρ : RowIdx1 (maxBideg R) ι) (α : Fin 4 → ι) :
    lMat1 R (spinorPhi h • z) ρ α =
      ∑ γ : Fin 4 → ι, lMat1 R z ρ γ * Tm R 4 h⁻¹ γ α := by
  rcases ρ with ⟨β, b, d, mA, mB, mAB⟩
  have hcardA : Fintype.card (IdxA1 (maxBideg R)) = 2 * maxBideg R + 1 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unit, mul_comm]
  have hbi : ∀ γ, IsBihomogeneous (Fintype.card (IdxA1 (maxBideg R)))
      (Fintype.card (IdxB1 (maxBideg R))) (q1Hom R γ β) := fun γ => by
    rw [hcardA]; exact isBihomogeneous_q1Hom R γ β
  let P : (IdxA1 (maxBideg R) → Fin 2) → (IdxB1 (maxBideg R) → Fin 2) → ℂ := fun a c =>
    (∏ k : Fin (maxBideg R), phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
      (∏ l : Fin (maxBideg R), phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
      phiMatAB z mAB (a (Sum.inr ())) (c (Sum.inr ()))
  let P' : (IdxA1 (maxBideg R) → Fin 2) → (IdxB1 (maxBideg R) → Fin 2) → ℂ := fun a c =>
    (∏ k : Fin (maxBideg R),
      phiMatA (spinorPhi h • z) (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
      (∏ l : Fin (maxBideg R),
        phiMatB (spinorPhi h • z) (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
      phiMatAB (spinorPhi h • z) mAB (a (Sum.inr ())) (c (Sum.inr ()))
  have hP : ∀ a c, P' a c = ∑ a', ∑ c',
      (∏ i, h.1.1 (a i) (a' i)) * (∏ j, h.2.1 (c j) (c' j)) * P a' c' := by
    intro a c
    have hA := prod_phiMatA_lorentz h z (maxBideg R) mA (fun i => a (Sum.inl i))
    have hB := prod_phiMatB_lorentz h z (maxBideg R) mB (fun j => c (Sum.inl j))
    have hAB : phiMatAB (spinorPhi h • z) mAB (a (Sum.inr ())) (c (Sum.inr ())) =
        ∑ p : Fin 2, ∑ q : Fin 2,
          h.1.1 (a (Sum.inr ())) p * h.2.1 (c (Sum.inr ())) q * phiMatAB z mAB p q := by
      rw [phiMatAB_lorentz]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    exact lMat1_P_lorentz h.1.1 h.2.1
      (fun x => ∏ k : Fin (maxBideg R), phiMatA z (mA k) (x (k, 0)) (x (k, 1)))
      (fun y => ∏ l : Fin (maxBideg R), phiMatB z (mB l) (y (l, 0)) (y (l, 1)))
      (phiMatAB z mAB) _ _ _ a c hA hB hAB
  have h_lhs : lMat1 R (spinorPhi h • z) (β, b, d, mA, mB, mAB) α =
      ∑ a, ∑ c, cTensor1 R α β a b c d * P' a c := by
    dsimp [lMat1, P']
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have h_step := tensor_contract_equivariant (fun a c => cTensor1 R α β a b c d) P P'
    (fun _ => h.1.1) (fun _ => h.2.1) hP
  rw [h_lhs, h_step]
  have h_inner : ∀ a' c',
      (∑ a, ∑ c, (∏ i, h.1.1 (a i) (a' i)) * (∏ j, h.2.1 (c j) (c' j)) *
        cTensor1 R α β a b c d) =
      ∑ γ : Fin 4 → ι, cTensor1 R γ β a' b c' d * Tm R 4 h⁻¹ γ α := by
    intro a' c'
    dsimp [cTensor1]
    rw [polBihom_mul_left_matUnit (hbi α)]
    exact polBihom_linear_left_action (q1Hom R α β) (fun γ => q1Hom R γ β)
      (fun γ => Tm R 4 h⁻¹ γ α) h.1.1 h.2.1
      (fun A B => (q0Hom_q1Hom_equivariant R h α β A B).2)
      (fun i => matUnit (a' i) (b i)) (fun j => matUnit (c' j) (d j))
  simp_rw [h_inner]
  have h_pull : (∑ a', ∑ c', P a' c' * ∑ γ : Fin 4 → ι,
      cTensor1 R γ β a' b c' d * Tm R 4 h⁻¹ γ α) =
      ∑ γ : Fin 4 → ι, (∑ a', ∑ c', cTensor1 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α := by
    have h1 : ∀ a' c',
        P a' c' * ∑ γ : Fin 4 → ι, cTensor1 R γ β a' b c' d * Tm R 4 h⁻¹ γ α =
          ∑ γ : Fin 4 → ι, (cTensor1 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α := by
      intro a' c'
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [h1]
    have h2 : ∀ a' : IdxA1 (maxBideg R) → Fin 2,
        (∑ c' : IdxB1 (maxBideg R) → Fin 2, ∑ γ : Fin 4 → ι,
          (cTensor1 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α) =
        ∑ γ : Fin 4 → ι, (∑ c' : IdxB1 (maxBideg R) → Fin 2,
          cTensor1 R γ β a' b c' d * P a' c') * Tm R 4 h⁻¹ γ α := by
      intro a'
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => (Finset.sum_mul _ _ _).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finset.sum_mul _ _ _).symm
  rw [h_pull]
  refine Finset.sum_congr rfl fun γ _ => congrArg (· * Tm R 4 h⁻¹ γ α) ?_
  dsimp [lMat1, P]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring

private lemma lMat_apply_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (z : Fin 4 → Fin 4 → ℂ)
    (ρ₀ : RowIdx0 (maxBideg R) ι) (α : Fin 4 → ι) :
    lMat R z (Sum.inl ρ₀) α = lMat0 R z ρ₀ α := rfl

private lemma lMat_apply_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (z : Fin 4 → Fin 4 → ℂ)
    (ρ₁ : RowIdx1 (maxBideg R) ι) (α : Fin 4 → ι) :
    lMat R z (Sum.inr ρ₁) α = lMat1 R z ρ₁ α := rfl

private lemma lMat_equivariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (h : SL2C × SL2C) (z : Fin 4 → Fin 4 → ℂ) :
    lMat R (spinorPhi h • z) * Matrix.of (Tm R 4 h) = lMat R z := by
  have h_inv : lMat R (spinorPhi h • z) = lMat R z * Matrix.of (Tm R 4 h⁻¹) := by
    ext ρ α
    rw [Matrix.mul_apply]
    have htm : ∀ γ : Fin 4 → ι, Matrix.of (Tm R 4 h⁻¹) γ α = Tm R 4 h⁻¹ γ α := fun _ => rfl
    simp_rw [htm]
    rcases ρ with ρ0 | ρ1
    · rw [lMat_apply_inl]
      simp_rw [lMat_apply_inl]
      exact lMat0_equivariant_inv R h z ρ0 α
    · rw [lMat_apply_inr]
      simp_rw [lMat_apply_inr]
      exact lMat1_equivariant_inv R h z ρ1 α
  rw [h_inv, Matrix.mul_assoc]
  have h_one : Matrix.of (Tm R 4 h⁻¹) * Matrix.of (Tm R 4 h) = 1 := by
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∀ γ : Fin 4 → ι,
        Matrix.of (Tm R 4 h⁻¹) α γ * Matrix.of (Tm R 4 h) γ β = Tm R 4 h⁻¹ α γ * Tm R 4 h γ β :=
      fun _ => rfl
    simp_rw [h1, ← Tm_mul, inv_mul_cancel, Tm_one]
  rw [h_one, Matrix.mul_one]

private lemma lMat_injective_on_parityProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) (v : (Fin 4 → ι) → ℂ)
    (hv_proj : parityProj4 R *ᵥ v = v) (hv_L : lMat R z *ᵥ v = 0) : v = 0 := by
  have hc0_zero : ∀ (β : Fin 4 → ι) (a b : IdxA0 (maxBideg R) → Fin 2)
      (c d : IdxB0 (maxBideg R) → Fin 2),
      ∑ α : Fin 4 → ι, cTensor0 R α β a b c d * v α = 0 := by
    intro β a₀ b c₀ d
    let M_A : Fin (maxBideg R) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun k => matUnit (a₀ (k, 0)) (a₀ (k, 1))
    let M_B : Fin (maxBideg R) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun l => matUnit (c₀ (l, 0)) (c₀ (l, 1))
    have hA_ex : ∀ k : Fin (maxBideg R),
        ∃ u : Fin 4 → ℂ, M_A k = ∑ m : Fin 4, u m • phiMatA z m :=
      fun k => phiMatA_span hdet (M_A k)
    have hB_ex : ∀ l : Fin (maxBideg R),
        ∃ u : Fin 4 → ℂ, M_B l = ∑ m : Fin 4, u m • phiMatB z m :=
      fun l => phiMatB_span hdet (M_B l)
    choose uA huA using hA_ex
    choose uB huB using hB_ex
    have h_sum_zero : ∑ mA : Fin (maxBideg R) → Fin 4, ∑ mB : Fin (maxBideg R) → Fin 4,
        (∏ k, uA k (mA k)) * (∏ l, uB l (mB l)) *
          (lMat R z *ᵥ v) (Sum.inl (β, b, d, mA, mB)) = 0 := by
      refine Finset.sum_eq_zero fun mA _ => Finset.sum_eq_zero fun mB _ => ?_
      have hz := congrFun hv_L (Sum.inl (β, b, d, mA, mB))
      simp only [Pi.zero_apply] at hz
      rw [hz, mul_zero]
    have h_row_exp : ∀ mA mB, (lMat R z *ᵥ v) (Sum.inl (β, b, d, mA, mB)) =
        ∑ a : IdxA0 (maxBideg R) → Fin 2, ∑ c : IdxB0 (maxBideg R) → Fin 2,
          (∑ α : Fin 4 → ι, cTensor0 R α β a b c d * v α) *
            (∏ k : Fin (maxBideg R), phiMatA z (mA k) (a (k, 0)) (a (k, 1))) *
            (∏ l : Fin (maxBideg R), phiMatB z (mB l) (c (l, 0)) (c (l, 1))) := by
      intro mA mB
      change ∑ α : Fin 4 → ι, lMat0 R z (β, b, d, mA, mB) α * v α = _
      dsimp [lMat0]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [h_row_exp] at h_sum_zero
    have h_contract : (∑ mA : Fin (maxBideg R) → Fin 4, ∑ mB : Fin (maxBideg R) → Fin 4,
        (∏ k, uA k (mA k)) * (∏ l, uB l (mB l)) *
          ∑ a : IdxA0 (maxBideg R) → Fin 2, ∑ c : IdxB0 (maxBideg R) → Fin 2,
            (∑ α : Fin 4 → ι, cTensor0 R α β a b c d * v α) *
              (∏ k : Fin (maxBideg R), phiMatA z (mA k) (a (k, 0)) (a (k, 1))) *
              (∏ l : Fin (maxBideg R), phiMatB z (mB l) (c (l, 0)) (c (l, 1)))) =
        ∑ a : IdxA0 (maxBideg R) → Fin 2, ∑ c : IdxB0 (maxBideg R) → Fin 2,
          (∑ α : Fin 4 → ι, cTensor0 R α β a b c d * v α) *
            (∏ k : Fin (maxBideg R), M_A k (a (k, 0)) (a (k, 1))) *
            (∏ l : Fin (maxBideg R), M_B l (c (l, 0)) (c (l, 1))) := by
      have hA_id : ∀ a : IdxA0 (maxBideg R) → Fin 2,
          (∑ mA : Fin (maxBideg R) → Fin 4, (∏ k, uA k (mA k)) *
            (∏ k, phiMatA z (mA k) (a (k, 0)) (a (k, 1)))) =
            ∏ k : Fin (maxBideg R), M_A k (a (k, 0)) (a (k, 1)) := by
        intro a
        have h1 : ∀ k : Fin (maxBideg R), M_A k (a (k, 0)) (a (k, 1)) =
            ∑ m : Fin 4, uA k m * phiMatA z m (a (k, 0)) (a (k, 1)) := fun k => by
          rw [huA k]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [h1, Fintype.prod_sum, ← Finset.prod_mul_distrib]
      have hB_id : ∀ c : IdxB0 (maxBideg R) → Fin 2,
          (∑ mB : Fin (maxBideg R) → Fin 4, (∏ l, uB l (mB l)) *
            (∏ l, phiMatB z (mB l) (c (l, 0)) (c (l, 1)))) =
            ∏ l : Fin (maxBideg R), M_B l (c (l, 0)) (c (l, 1)) := by
        intro c
        have h1 : ∀ l : Fin (maxBideg R), M_B l (c (l, 0)) (c (l, 1)) =
            ∑ m : Fin 4, uB l m * phiMatB z m (c (l, 0)) (c (l, 1)) := fun l => by
          rw [huB l]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [h1, Fintype.prod_sum, ← Finset.prod_mul_distrib]
      simp_rw [Finset.mul_sum]
      have h_s : ∀ mA : Fin (maxBideg R) → Fin 4,
          (∑ mB : Fin (maxBideg R) → Fin 4, ∑ a, ∑ c,
            (∏ k, uA k (mA k)) * (∏ l, uB l (mB l)) *
              ((∑ α, cTensor0 R α β a b c d * v α) *
                (∏ k, phiMatA z (mA k) (a (k, 0)) (a (k, 1))) *
                (∏ l, phiMatB z (mB l) (c (l, 0)) (c (l, 1))))) =
          ∑ a, ∑ c, (∑ α, cTensor0 R α β a b c d * v α) *
            ((∏ k, uA k (mA k)) * (∏ k, phiMatA z (mA k) (a (k, 0)) (a (k, 1)))) *
            (∏ l, M_B l (c (l, 0)) (c (l, 1))) := by
        intro mA
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hB_id c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mB _ => by ring
      simp_rw [h_s]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hA_id a, Finset.mul_sum, Finset.sum_mul]
    rw [h_contract] at h_sum_zero
    have h_diagA : ∀ a : IdxA0 (maxBideg R) → Fin 2,
        (∏ k : Fin (maxBideg R), M_A k (a (k, 0)) (a (k, 1))) = if a = a₀ then 1 else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        rw [ite_eq_left rfl]
        refine Finset.prod_eq_one fun k _ => by simp [M_A, matUnit]
      · rw [ite_eq_right ha]
        obtain ⟨⟨k₀, j₀⟩, hk₀⟩ := Function.ne_iff.mp ha
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        have h_neq : ¬ (a (k₀, 0) = a₀ (k₀, 0) ∧ a (k₀, 1) = a₀ (k₀, 1)) := by
          rintro ⟨h0, h1⟩
          fin_cases j₀
          · exact hk₀ h0
          · exact hk₀ h1
        simp [M_A, matUnit, h_neq]
    have h_diagB : ∀ c : IdxB0 (maxBideg R) → Fin 2,
        (∏ l : Fin (maxBideg R), M_B l (c (l, 0)) (c (l, 1))) = if c = c₀ then 1 else 0 := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        rw [ite_eq_left rfl]
        refine Finset.prod_eq_one fun l _ => by simp [M_B, matUnit]
      · rw [ite_eq_right hc]
        obtain ⟨⟨l₀, j₀⟩, hl₀⟩ := Function.ne_iff.mp hc
        refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
        have h_neq : ¬ (c (l₀, 0) = c₀ (l₀, 0) ∧ c (l₀, 1) = c₀ (l₀, 1)) := by
          rintro ⟨h0, h1⟩
          fin_cases j₀
          · exact hl₀ h0
          · exact hl₀ h1
        simp [M_B, matUnit, h_neq]
    have h_t : ∀ (a : IdxA0 (maxBideg R) → Fin 2) (c : IdxB0 (maxBideg R) → Fin 2),
        (∑ α : Fin 4 → ι, cTensor0 R α β a b c d * v α) *
          (∏ k : Fin (maxBideg R), M_A k (a (k, 0)) (a (k, 1))) *
          (∏ l : Fin (maxBideg R), M_B l (c (l, 0)) (c (l, 1))) =
        (∑ α : Fin 4 → ι, cTensor0 R α β a b c d * v α) *
          (if a = a₀ then 1 else 0) * (if c = c₀ then 1 else 0) := fun a c => by
      rw [h_diagA a, h_diagB c]
    simp_rw [h_t] at h_sum_zero
    rw [Finset.sum_eq_single a₀] at h_sum_zero
    · rw [Finset.sum_eq_single c₀] at h_sum_zero
      · simpa only [↓reduceIte, mul_one] using h_sum_zero
      · intro c _ hc; simp [hc]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hc1_zero : ∀ (β : Fin 4 → ι) (a b : IdxA1 (maxBideg R) → Fin 2)
      (c d : IdxB1 (maxBideg R) → Fin 2),
      ∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α = 0 := by
    intro β a₀ b c₀ d
    let M_A : Fin (maxBideg R) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun k => matUnit (a₀ (Sum.inl (k, 0))) (a₀ (Sum.inl (k, 1)))
    let M_B : Fin (maxBideg R) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun l => matUnit (c₀ (Sum.inl (l, 0))) (c₀ (Sum.inl (l, 1)))
    let M_AB : Matrix (Fin 2) (Fin 2) ℂ := matUnit (a₀ (Sum.inr ())) (c₀ (Sum.inr ()))
    have hA_ex : ∀ k : Fin (maxBideg R),
        ∃ u : Fin 4 → ℂ, M_A k = ∑ m : Fin 4, u m • phiMatA z m :=
      fun k => phiMatA_span hdet (M_A k)
    have hB_ex : ∀ l : Fin (maxBideg R),
        ∃ u : Fin 4 → ℂ, M_B l = ∑ m : Fin 4, u m • phiMatB z m :=
      fun l => phiMatB_span hdet (M_B l)
    obtain ⟨uAB, huAB⟩ := phiMatAB_span hdet M_AB
    choose uA huA using hA_ex
    choose uB huB using hB_ex
    have h_sum_zero : ∑ mA : Fin (maxBideg R) → Fin 4, ∑ mB : Fin (maxBideg R) → Fin 4,
        ∑ mAB : Fin 4, (∏ k, uA k (mA k)) * (∏ l, uB l (mB l)) * uAB mAB *
          (lMat R z *ᵥ v) (Sum.inr (β, b, d, mA, mB, mAB)) = 0 := by
      refine Finset.sum_eq_zero fun mA _ => Finset.sum_eq_zero fun mB _ =>
        Finset.sum_eq_zero fun mAB _ => ?_
      have hz := congrFun hv_L (Sum.inr (β, b, d, mA, mB, mAB))
      simp only [Pi.zero_apply] at hz
      rw [hz, mul_zero]
    have h_row_exp : ∀ mA mB mAB, (lMat R z *ᵥ v) (Sum.inr (β, b, d, mA, mB, mAB)) =
        ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
          (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
            (∏ k : Fin (maxBideg R),
              phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
            (∏ l : Fin (maxBideg R),
              phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
            phiMatAB z mAB (a (Sum.inr ())) (c (Sum.inr ())) := by
      intro mA mB mAB
      change ∑ α : Fin 4 → ι, lMat1 R z (β, b, d, mA, mB, mAB) α * v α = _
      dsimp [lMat1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [h_row_exp] at h_sum_zero
    have h_contract :
        (∑ mA : Fin (maxBideg R) → Fin 4, ∑ mB : Fin (maxBideg R) → Fin 4, ∑ mAB : Fin 4,
          (∏ k, uA k (mA k)) * (∏ l, uB l (mB l)) * uAB mAB *
            ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
              (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
                (∏ k : Fin (maxBideg R),
                  phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
                (∏ l : Fin (maxBideg R),
                  phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
                phiMatAB z mAB (a (Sum.inr ())) (c (Sum.inr ()))) =
        ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
          (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
            (∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
            (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
            M_AB (a (Sum.inr ())) (c (Sum.inr ())) := by
      have hA_id : ∀ a : IdxA1 (maxBideg R) → Fin 2,
          (∑ mA : Fin (maxBideg R) → Fin 4, (∏ k, uA k (mA k)) *
            (∏ k, phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))))) =
            ∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))) := by
        intro a
        have h1 : ∀ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))) =
            ∑ m : Fin 4, uA k m * phiMatA z m (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))) := by
          intro k; rw [huA k]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [h1, Fintype.prod_sum, ← Finset.prod_mul_distrib]
      have hB_id : ∀ c : IdxB1 (maxBideg R) → Fin 2,
          (∑ mB : Fin (maxBideg R) → Fin 4, (∏ l, uB l (mB l)) *
            (∏ l, phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))))) =
            ∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))) := by
        intro c
        have h1 : ∀ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))) =
            ∑ m : Fin 4, uB l m * phiMatB z m (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))) := by
          intro l; rw [huB l]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [h1, Fintype.prod_sum, ← Finset.prod_mul_distrib]
      have hAB_id : ∀ a c, (∑ mAB : Fin 4, uAB mAB * phiMatAB z mAB a c) = M_AB a c := by
        intro a c; rw [huAB]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      have h_s1 : ∀ (mA : Fin (maxBideg R) → Fin 4) (mB : Fin (maxBideg R) → Fin 4),
          (∑ mAB : Fin 4, ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
            (∏ k, uA k (mA k)) * (∏ l, uB l (mB l)) * uAB mAB *
              ((∑ α, cTensor1 R α β a b c d * v α) *
                (∏ k, phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
                (∏ l, phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
                phiMatAB z mAB (a (Sum.inr ())) (c (Sum.inr ())))) =
          ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
            (∑ α, cTensor1 R α β a b c d * v α) *
              ((∏ k, uA k (mA k)) *
                (∏ k, phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))))) *
              ((∏ l, uB l (mB l)) *
                (∏ l, phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))))) *
              M_AB (a (Sum.inr ())) (c (Sum.inr ())) := by
        intro mA mB
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hAB_id (a (Sum.inr ())) (c (Sum.inr ())), Finset.mul_sum]
        refine Finset.sum_congr rfl fun mAB _ => by ring
      simp_rw [h_s1]
      have h_s2 : ∀ mA : Fin (maxBideg R) → Fin 4,
          (∑ mB : Fin (maxBideg R) → Fin 4,
            ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
            (∑ α, cTensor1 R α β a b c d * v α) *
              ((∏ k, uA k (mA k)) *
                (∏ k, phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))))) *
              ((∏ l, uB l (mB l)) *
                (∏ l, phiMatB z (mB l) (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))))) *
              M_AB (a (Sum.inr ())) (c (Sum.inr ()))) =
          ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
            (∑ α, cTensor1 R α β a b c d * v α) *
            ((∏ k, uA k (mA k)) *
              (∏ k, phiMatA z (mA k) (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1))))) *
            (∏ l, M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
            M_AB (a (Sum.inr ())) (c (Sum.inr ())) := by
        intro mA
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hB_id c, Finset.mul_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul]
      simp_rw [h_s2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hA_id a, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [h_contract] at h_sum_zero
    have h_diag : ∀ (a : IdxA1 (maxBideg R) → Fin 2) (c : IdxB1 (maxBideg R) → Fin 2),
        (∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
          (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
          M_AB (a (Sum.inr ())) (c (Sum.inr ())) =
        if a = a₀ ∧ c = c₀ then 1 else 0 := by
      intro a c
      by_cases hac : a = a₀ ∧ c = c₀
      · rcases hac with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have p1 : (∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) = 1 :=
          Finset.prod_eq_one fun k _ => by simp [M_A, matUnit]
        have p2 : (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) = 1 :=
          Finset.prod_eq_one fun l _ => by simp [M_B, matUnit]
        have p3 : M_AB (a (Sum.inr ())) (c (Sum.inr ())) = 1 := by simp [M_AB, matUnit]
        rw [p1, p2, p3, mul_one, mul_one]
      · rw [ite_eq_right hac]
        by_cases ha : a = a₀
        · have hc : c ≠ c₀ := fun h => hac ⟨ha, h⟩
          obtain ⟨y, hy⟩ := Function.ne_iff.mp hc
          rcases y with ⟨l₀, j₀⟩ | ⟨⟩
          · have p2 :
                (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
              have h_neq : ¬ (c (Sum.inl (l₀, 0)) = c₀ (Sum.inl (l₀, 0)) ∧
                  c (Sum.inl (l₀, 1)) = c₀ (Sum.inl (l₀, 1))) := by
                rintro ⟨h0, h1⟩
                fin_cases j₀
                · exact hy h0
                · exact hy h1
              simp [M_B, matUnit, h_neq]
            rw [p2, mul_zero, zero_mul]
          · have p3 : M_AB (a (Sum.inr ())) (c (Sum.inr ())) = 0 := by simp [M_AB, matUnit, hy]
            rw [p3, mul_zero]
        · obtain ⟨x, hx⟩ := Function.ne_iff.mp ha
          rcases x with ⟨k₀, j₀⟩ | ⟨⟩
          · have p1 :
                (∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
              have h_neq : ¬ (a (Sum.inl (k₀, 0)) = a₀ (Sum.inl (k₀, 0)) ∧
                  a (Sum.inl (k₀, 1)) = a₀ (Sum.inl (k₀, 1))) := by
                rintro ⟨h0, h1⟩
                fin_cases j₀
                · exact hx h0
                · exact hx h1
              simp [M_A, matUnit, h_neq]
            rw [p1, zero_mul, zero_mul]
          · have p3 : M_AB (a (Sum.inr ())) (c (Sum.inr ())) = 0 := by simp [M_AB, matUnit, hx]
            rw [p3, mul_zero]
    have h_eq' : (∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ c : IdxB1 (maxBideg R) → Fin 2,
        (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
          if a = a₀ ∧ c = c₀ then 1 else 0) = 0 := by
      have h_t : ∀ (a : IdxA1 (maxBideg R) → Fin 2) (c : IdxB1 (maxBideg R) → Fin 2),
          (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
            (∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
            (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
            M_AB (a (Sum.inr ())) (c (Sum.inr ())) =
          (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
            if a = a₀ ∧ c = c₀ then 1 else 0 := fun a c => by
        have h_re :
            ((∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
              (∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
              (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1))))) *
              M_AB (a (Sum.inr ())) (c (Sum.inr ())) =
            (∑ α : Fin 4 → ι, cTensor1 R α β a b c d * v α) *
              ((∏ k : Fin (maxBideg R), M_A k (a (Sum.inl (k, 0))) (a (Sum.inl (k, 1)))) *
                (∏ l : Fin (maxBideg R), M_B l (c (Sum.inl (l, 0))) (c (Sum.inl (l, 1)))) *
                M_AB (a (Sum.inr ())) (c (Sum.inr ()))) := by ring
        rw [h_re, h_diag a c]
      simp_rw [h_t] at h_sum_zero
      exact h_sum_zero
    rw [Finset.sum_eq_single a₀] at h_eq'
    · rw [Finset.sum_eq_single c₀] at h_eq'
      · simpa only [and_self, ↓reduceIte, mul_one] using h_eq'
      · intro c _ hc; simp [hc]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcardA0 : Fintype.card (IdxA0 (maxBideg R)) = 2 * maxBideg R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hcardB0 : Fintype.card (IdxB0 (maxBideg R)) = 2 * maxBideg R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hcardA1 : Fintype.card (IdxA1 (maxBideg R)) = 2 * maxBideg R + 1 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unit, mul_comm]
  have hcardB1 : Fintype.card (IdxB1 (maxBideg R)) = 2 * maxBideg R + 1 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unit, mul_comm]
  have hq0_diag : ∀ β : Fin 4 → ι,
      ∑ α : Fin 4 → ι, MvPolynomial.eval (polyPtMat 1 1) (q0Hom R α β) * v α = 0 := by
    intro β
    have h_pol_zero : ∑ α : Fin 4 → ι,
        polBihom (q0Hom R α β) (fun _ : IdxA0 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ : IdxB0 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ)) * v α = 0 := by
      have h_exp : ∀ α, polBihom (q0Hom R α β)
            (fun _ : IdxA0 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (fun _ : IdxB0 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ∑ a : IdxA0 (maxBideg R) → Fin 2, ∑ b : IdxA0 (maxBideg R) → Fin 2,
            ∑ c : IdxB0 (maxBideg R) → Fin 2, ∑ d : IdxB0 (maxBideg R) → Fin 2,
              (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)) *
                (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c j) (d j)) *
                cTensor0 R α β a b c d := fun α =>
        polBihom_sum_expand (hcardA0 ▸ hcardB0 ▸ isBihomogeneous_q0Hom R α β) _ _
      simp_rw [h_exp, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      have h_f : (∑ α, (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)) *
          (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c j) (d j)) * cTensor0 R α β a b c d * v α) =
          (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)) *
          (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c j) (d j)) *
          ∑ α, cTensor0 R α β a b c d * v α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [h_f, hc0_zero β a b c d, mul_zero]
    have h_d : ∀ α, polBihom (q0Hom R α β)
          (fun _ : IdxA0 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ : IdxB0 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((Fintype.card (IdxA0 (maxBideg R))).factorial : ℂ) *
          ((Fintype.card (IdxB0 (maxBideg R))).factorial : ℂ) *
          MvPolynomial.eval (polyPtMat 1 1) (q0Hom R α β) := fun α =>
      polBihom_diag (hcardA0 ▸ hcardB0 ▸ isBihomogeneous_q0Hom R α β) 1 1
    simp_rw [h_d] at h_pol_zero
    have h_fact_ne : ((Fintype.card (IdxA0 (maxBideg R))).factorial : ℂ) *
        ((Fintype.card (IdxB0 (maxBideg R))).factorial : ℂ) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h_out : ((Fintype.card (IdxA0 (maxBideg R))).factorial : ℂ) *
        ((Fintype.card (IdxB0 (maxBideg R))).factorial : ℂ) *
        ∑ α, MvPolynomial.eval (polyPtMat 1 1) (q0Hom R α β) * v α = 0 := by
      rw [Finset.mul_sum, ← h_pol_zero]
      refine Finset.sum_congr rfl fun α _ => by ring
    exact (mul_eq_zero.mp h_out).resolve_left h_fact_ne
  have hq1_diag : ∀ β : Fin 4 → ι,
      ∑ α : Fin 4 → ι, MvPolynomial.eval (polyPtMat 1 1) (q1Hom R α β) * v α = 0 := by
    intro β
    have h_pol_zero : ∑ α : Fin 4 → ι,
        polBihom (q1Hom R α β) (fun _ : IdxA1 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ : IdxB1 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ)) * v α = 0 := by
      have h_exp : ∀ α, polBihom (q1Hom R α β)
            (fun _ : IdxA1 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (fun _ : IdxB1 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ∑ a : IdxA1 (maxBideg R) → Fin 2, ∑ b : IdxA1 (maxBideg R) → Fin 2,
            ∑ c : IdxB1 (maxBideg R) → Fin 2, ∑ d : IdxB1 (maxBideg R) → Fin 2,
              (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)) *
                (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c j) (d j)) *
                cTensor1 R α β a b c d := fun α =>
        polBihom_sum_expand (hcardA1 ▸ hcardB1 ▸ isBihomogeneous_q1Hom R α β) _ _
      simp_rw [h_exp, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      have h_f : (∑ α, (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)) *
          (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c j) (d j)) * cTensor1 R α β a b c d * v α) =
          (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)) *
          (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c j) (d j)) *
          ∑ α, cTensor1 R α β a b c d * v α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [h_f, hc1_zero β a b c d, mul_zero]
    have h_d : ∀ α, polBihom (q1Hom R α β)
          (fun _ : IdxA1 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ : IdxB1 (maxBideg R) => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((Fintype.card (IdxA1 (maxBideg R))).factorial : ℂ) *
          ((Fintype.card (IdxB1 (maxBideg R))).factorial : ℂ) *
          MvPolynomial.eval (polyPtMat 1 1) (q1Hom R α β) := fun α =>
      polBihom_diag (hcardA1 ▸ hcardB1 ▸ isBihomogeneous_q1Hom R α β) 1 1
    simp_rw [h_d] at h_pol_zero
    have h_fact_ne : ((Fintype.card (IdxA1 (maxBideg R))).factorial : ℂ) *
        ((Fintype.card (IdxB1 (maxBideg R))).factorial : ℂ) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h_out : ((Fintype.card (IdxA1 (maxBideg R))).factorial : ℂ) *
        ((Fintype.card (IdxB1 (maxBideg R))).factorial : ℂ) *
        ∑ α, MvPolynomial.eval (polyPtMat 1 1) (q1Hom R α β) * v α = 0 := by
      rw [Finset.mul_sum, ← h_pol_zero]
      refine Finset.sum_congr rfl fun α _ => by ring
    exact (mul_eq_zero.mp h_out).resolve_left h_fact_ne
  ext β
  have hadd := congrArg₂ (· + ·) (hq0_diag β) (hq1_diag β)
  rw [zero_add, ← Finset.sum_add_distrib] at hadd
  have hsum : ∑ α : Fin 4 → ι, (MvPolynomial.eval (polyPtMat 1 1) (q0Hom R α β) +
      MvPolynomial.eval (polyPtMat 1 1) (q1Hom R α β)) * v α = 0 := by
    rw [← hadd]
    refine Finset.sum_congr rfl fun α _ => by ring
  have hev : ∀ α, MvPolynomial.eval (polyPtMat 1 1) (q0Hom R α β) +
      MvPolynomial.eval (polyPtMat 1 1) (q1Hom R α β) = parityProj4 R β α := by
    intro α
    have h1 := eval_q0_q1_sl2c R α β 1
    change MvPolynomial.eval (polyPtMat 1 1) (q0Hom R α β) +
      MvPolynomial.eval (polyPtMat 1 1) (q1Hom R α β) =
      ∑ γ : Fin 4 → ι, Tm R 4 1⁻¹ β γ * parityProj4 R γ α at h1
    rw [h1, inv_one]
    simp only [Tm_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hev] at hsum
  have hv_β := congrFun hv_proj β
  change ∑ α : Fin 4 → ι, parityProj4 R β α * v α = v β at hv_β
  rw [hv_β] at hsum
  exact hsum

private lemma exists_submatrix_det_ne_zero_of_mulVec_inj {RowIdx : Type*} [Finite RowIdx] {d : ℕ}
    (M : Matrix RowIdx (Fin d) ℂ) (hinj : ∀ w : Fin d → ℂ, M *ᵥ w = 0 → w = 0) :
    ∃ r : Fin d → RowIdx, (M.submatrix r id).det ≠ 0 := by
  classical
  have := Fintype.ofFinite RowIdx
  have hMHM_ker : ∀ w : Fin d → ℂ, (Mᴴ * M) *ᵥ w = 0 → w = 0 := by
    intro w hw
    have h1 := congrArg (star w ⬝ᵥ ·) hw
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, dotProduct_zero] at h1
    have h_sum : ∑ ρ : RowIdx, (M *ᵥ w) ρ * star ((M *ᵥ w) ρ) = 0 := by
      rw [← h1]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    have hre : ∑ ρ : RowIdx, Complex.normSq ((M *ᵥ w) ρ) = 0 := by
      have h0 := congrArg Complex.re h_sum
      simp only [Complex.zero_re, Complex.re_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [Complex.normSq_apply, Complex.mul_re, RCLike.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have hMw : M *ᵥ w = 0 := by
      ext ρ
      have hnonneg : ∀ σ ∈ (Finset.univ : Finset RowIdx),
          0 ≤ Complex.normSq ((M *ᵥ w) σ) := fun σ _ => Complex.normSq_nonneg _
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre ρ (Finset.mem_univ ρ)
      exact Complex.normSq_eq_zero.mp h0
    exact hinj w hMw
  have hMHM_det : (Mᴴ * M).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw_ne, hw_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
    exact hw_ne (hMHM_ker w hw_mul)
  have h_span : Submodule.span ℂ (Set.range (fun ρ : RowIdx => M ρ)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    let w : Fin d → ℂ := (Mᴴ * M)⁻¹ *ᵥ (fun i => star (y i))
    let v : RowIdx → ℂ := M *ᵥ w
    refine ⟨fun ρ => star (v ρ), ?_⟩
    have hv_eq : Mᴴ *ᵥ v = fun i => star (y i) := by
      dsimp [v, w]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Mᴴ * M)
        (isUnit_iff_ne_zero.mpr hMHM_det), Matrix.one_mulVec]
    ext i
    have hi := congrArg star (congrFun hv_eq i)
    simp only [star_star] at hi
    rw [← hi]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℂ (Set.range (fun ρ => M ρ))
  rw [h_span] at ht_span
  have ht_fin : t.Finite := (Set.finite_range fun ρ => M ρ).subset ht_sub
  have : Fintype t := ht_fin.fintype
  let b : Module.Basis t ℂ (Fin d → ℂ) :=
    Module.Basis.mk ht_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact ht_span.ge)
  have hcard : Fintype.card t = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin d ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  have h_ex_row : ∀ i : Fin d, ∃ ρ : RowIdx, M ρ = (e i).1 := fun i => ht_sub (e i).2
  choose r hr using h_ex_row
  refine ⟨r, ?_⟩
  rw [← Matrix.det_transpose]
  intro h0
  obtain ⟨c, hc_ne, hc_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
  have hsum : ∑ i : Fin d, c i • (b (e i) : Fin d → ℂ) = 0 := by
    ext j
    have hj := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb : (b (e i) : Fin d → ℂ) = M (r i) := by
      rw [Module.Basis.coe_mk]
      exact (hr i).symm
    rw [hb]
    ring
  have hli_b : LinearIndependent ℂ (fun i : Fin d => b (e i)) :=
    b.linearIndependent.comp e e.injective
  rw [Fintype.linearIndependent_iff] at hli_b
  exact hc_ne (funext (hli_b c hsum))

private def augMat {RowIdx : Type*} {d : ℕ} (M : Matrix RowIdx (Fin d) ℂ)
    (hvec : RowIdx → ℂ) (r : Fin d → RowIdx) (ρ : RowIdx) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then M (r ⟨i.val, hi⟩) ⟨j.val, hj⟩ else hvec (r ⟨i.val, hi⟩)
    else
      if hj : j.val < d then M ρ ⟨j.val, hj⟩ else hvec ρ

private lemma augMat_castSucc_castSucc {RowIdx : Type*} {d : ℕ} (M : Matrix RowIdx (Fin d) ℂ)
    (hvec : RowIdx → ℂ) (r : Fin d → RowIdx) (ρ : RowIdx) (i j : Fin d) :
    augMat M hvec r ρ i.castSucc j.castSucc = M (r i) j := by
  have hi := i.isLt
  have hj := j.isLt
  dsimp [augMat]
  split_ifs
  rfl

private lemma augMat_castSucc_last {RowIdx : Type*} {d : ℕ} (M : Matrix RowIdx (Fin d) ℂ)
    (hvec : RowIdx → ℂ) (r : Fin d → RowIdx) (ρ : RowIdx) (i : Fin d) :
    augMat M hvec r ρ i.castSucc (Fin.last d) = hvec (r i) := by
  have hi := i.isLt
  have hlt := Nat.lt_irrefl d
  dsimp [augMat]
  split_ifs
  rfl

private lemma augMat_last_castSucc {RowIdx : Type*} {d : ℕ} (M : Matrix RowIdx (Fin d) ℂ)
    (hvec : RowIdx → ℂ) (r : Fin d → RowIdx) (ρ : RowIdx) (j : Fin d) :
    augMat M hvec r ρ (Fin.last d) j.castSucc = M ρ j := by
  have hj := j.isLt
  have hlt := Nat.lt_irrefl d
  dsimp [augMat]
  split_ifs
  rfl

private lemma augMat_last_last {RowIdx : Type*} {d : ℕ} (M : Matrix RowIdx (Fin d) ℂ)
    (hvec : RowIdx → ℂ) (r : Fin d → RowIdx) (ρ : RowIdx) :
    augMat M hvec r ρ (Fin.last d) (Fin.last d) = hvec ρ := by
  have hlt := Nat.lt_irrefl d
  dsimp [augMat]
  split_ifs
  rfl

private lemma augMat_det_zero_imp {RowIdx : Type*} {d : ℕ} (M : Matrix RowIdx (Fin d) ℂ)
    (hvec : RowIdx → ℂ) (r : Fin d → RowIdx) (ρ : RowIdx)
    (hdet : (M.submatrix r id).det ≠ 0) (haug : (augMat M hvec r ρ).det = 0) :
    (M *ᵥ ((M.submatrix r id)⁻¹ *ᵥ (fun i => hvec (r i)))) ρ = hvec ρ := by
  let A_sq : Matrix (Fin d) (Fin d) ℂ := M.submatrix r id
  let w : Fin d → ℂ := A_sq⁻¹ *ᵥ (fun i => hvec (r i))
  have hw_eq : A_sq *ᵥ w = fun i => hvec (r i) := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_sq (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := augMat M hvec r ρ
  let colLast' : Fin (d + 1) → ℂ := fun i =>
    A i (Fin.last d) - ∑ k : Fin d, w k * A i k.castSucc
  have h_det_upd : (A.updateCol (Fin.last d) colLast').det = A.det := by
    have h_col_eq : colLast' = A.col (Fin.last d) - ∑ k : Fin d, w k • A.col k.castSucc := by
      ext i
      simp only [colLast', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply]
    have h_step : ∀ (s : Finset (Fin d)), (∀ k ∈ s, k.castSucc ≠ Fin.last d) →
        (A.updateCol (Fin.last d)
          (A.col (Fin.last d) - ∑ k ∈ s, w k • A.col k.castSucc)).det = A.det := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, sub_zero]
        have h_upd : A.updateCol (Fin.last d) (A.col (Fin.last d)) = A := by
          ext i j
          by_cases hj : j = Fin.last d
          · subst hj; simp
          · simp [hj]
        rw [h_upd]
      | insert a s ha ih =>
        have ha_ne : a.castSucc ≠ Fin.last d := hs a (Finset.mem_insert_self a s)
        have h_sub : A.col (Fin.last d) - ∑ k ∈ insert a s, w k • A.col k.castSucc =
            (A.col (Fin.last d) - ∑ k ∈ s, w k • A.col k.castSucc) +
              (-w a) • A.col a.castSucc := by
          rw [Finset.sum_insert ha]
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h_sub, Matrix.det_updateCol_add]
        have h_zero : (A.updateCol (Fin.last d) ((-w a) • A.col a.castSucc)).det = 0 := by
          rw [Matrix.det_updateCol_smul]
          have h_same : (A.updateCol (Fin.last d) (A.col a.castSucc)).det = 0 := by
            refine Matrix.det_zero_of_column_eq (i := Fin.last d) (j := a.castSucc) ha_ne.symm
              (fun i => ?_)
            simp
          rw [h_same, mul_zero]
        rw [h_zero, add_zero]
        exact ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
    rw [h_col_eq]
    exact h_step Finset.univ fun k _ => (Fin.castSucc_lt_last k).ne
  have hcolLast_top : ∀ i : Fin d, colLast' i.castSucc = 0 := by
    intro i
    dsimp [colLast', A]
    rw [augMat_castSucc_last]
    have h_sum : (∑ k : Fin d, w k * augMat M hvec r ρ i.castSucc k.castSucc) = (A_sq *ᵥ w) i := by
      simp only [augMat_castSucc_castSucc, Matrix.mulVec, dotProduct, A_sq, Matrix.submatrix_apply,
        id_eq]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h_sum, hw_eq, sub_self]
  have hcolLast_bot : colLast' (Fin.last d) = hvec ρ - (M *ᵥ w) ρ := by
    dsimp [colLast', A]
    rw [augMat_last_last]
    have h_sum : (∑ k : Fin d, w k * augMat M hvec r ρ (Fin.last d) k.castSucc) = (M *ᵥ w) ρ := by
      simp only [augMat_last_castSucc, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h_sum]
  let B' := A.updateCol (Fin.last d) colLast'
  have hB'_det : B'.det =
      (-1 : ℂ) ^ ((Fin.last d : Fin (d + 1)).val + (Fin.last d : Fin (d + 1)).val) *
        (hvec ρ - (M *ᵥ w) ρ) * A_sq.det := by
    rw [Matrix.det_succ_column B' (Fin.last d), Fin.sum_univ_castSucc]
    have h_top : ∑ i : Fin d,
        (-1 : ℂ) ^ ((i.castSucc : Fin (d + 1)).val + (Fin.last d : Fin (d + 1)).val) *
        B' i.castSucc (Fin.last d) *
        (B'.submatrix i.castSucc.succAbove (Fin.last d).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hB_i : B' i.castSucc (Fin.last d) = colLast' i.castSucc := by simp [B']
      rw [hB_i, hcolLast_top i, mul_zero, zero_mul]
    rw [h_top, zero_add]
    have hB_last : B' (Fin.last d) (Fin.last d) = hvec ρ - (M *ᵥ w) ρ := by
      simp [B', hcolLast_bot]
    have hsub : B'.submatrix (Fin.last d).succAbove (Fin.last d).succAbove = A_sq := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, B', Matrix.updateCol_ne
        (Fin.castSucc_lt_last j).ne]
      exact augMat_castSucc_castSucc M hvec r ρ i j
    rw [hB_last, hsub]
  rw [h_det_upd] at hB'_det
  change A.det = 0 at haug
  rw [haug] at hB'_det
  have hpow : (-1 : ℂ) ^ ((Fin.last d : Fin (d + 1)).val + (Fin.last d : Fin (d + 1)).val) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hpow, one_mul] at hB'_det
  have hsub0 : hvec ρ - (M *ᵥ w) ρ = 0 :=
    (mul_eq_zero.mp hB'_det.symm).resolve_right hdet
  exact (sub_eq_zero.mp hsub0).symm

private def lorentzCfgCLM4 (Λ : SpecialSpecialComplexLorentzGroup) :
    (Fin 4 → Fin 4 → ℂ) →L[ℂ] (Fin 4 → Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Λ • z
      map_add' := fun x y => by
        ext i μ
        change (Λ.val.val *ᵥ (x i + y i)) μ = (Λ.val.val *ᵥ x i) μ + (Λ.val.val *ᵥ y i) μ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext i μ
        change (Λ.val.val *ᵥ (c • x i)) μ = c * (Λ.val.val *ᵥ x i) μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

private lemma wightman_fourPoint_spinor_extension_base_of_invDomain
    (Ω : Set (Fin 6 → ℂ))
    (hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (hΩ_cut : Ω ⊆ invariantCutDomain4)
    (hΩ_perm : ∀ π : Equiv.Perm (Fin 4), ∀ W ∈ Ω, permInv4 π W ∈ Ω)
    (hΩ_det : ∀ W ∈ Ω, W ∉ invariantPermutedTube4 → gramDet4 W ≠ 0)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E)) :
    let Ω_cfg := invariantMap4 ⁻¹' Ω
    ∃ F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ,
      (∀ α : Fin 4 → ι, AnalyticOnNhd ℂ (F α) Ω_cfg) ∧
      (∀ α : Fin 4 → ι,
        Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4)) ∧
      (∀ α : Fin 4 → ι, ∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z) ∧
      (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G Ω_cfg →
        Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) →
        Set.EqOn G (F α) Ω_cfg) ∧
      (∀ (g : SL2C × SL2C) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F α (spinorPhi g • z) =
          ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ g (α i) (β i)) * F β z) ∧
      (∀ (c : Fin 4 → ℂ) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F α (fun i => z i + c) = F α z) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
      (∀ (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F α (-(z ∘ Fin.rev)) =
          η ^ 6 * ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z) := by
  classical
  intro Ω_cfg
  have hΩ_cfg_open : IsOpen Ω_cfg := hΩ_hol.1.preimage continuous_invariantMap4
  have hΩ_cfg_conn : IsConnected Ω_cfg :=
    isConnected_preimage_invariantMap4 hΩ_hol.1 hΩ_hol.2.1 hΩ_cut
  have h_pet_sub : permutedExtendedTube 4 ⊆ Ω_cfg := by
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    exact Set.preimage_mono hΩ_hol.2.2.1
  let G_pet : RowIdx (maxBideg R) ι → (Fin 4 → Fin 4 → ℂ) → ℂ := fun ρ z =>
    ∑ α : Fin 4 → ι, lMat R z ρ α * wightmanPermutedTubeExt R W η E 4 α z
  have hG_pet_desc : ∀ ρ : RowIdx (maxBideg R) ι,
      ∃ g : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ g invariantPermutedTube4 ∧
        Set.EqOn (G_pet ρ) (g ∘ invariantMap4) (permutedExtendedTube 4) := by
    intro ρ
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    refine (hall_wightman_fourPoint_iff isOpen_invariantPermutedTube4
      invariantPermutedTube4_subset_invariantCutDomain4 (G_pet ρ)).mp ⟨?_, ?_⟩
    · rw [← permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
      refine DifferentiableOn.fun_sum fun α _ => ?_
      exact (differentiable_lMat R ρ α).differentiableOn.mul
        (differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α)
    · rw [← permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
      refine ⟨?_, ?_⟩
      · intro z hz c _
        have hzc : (fun i => z i + c) ∈ permutedExtendedTube 4 :=
          permutedExtendedTube_add_const 4 c hz
        dsimp [G_pet]
        rw [lMat_add_const]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [wightmanPermutedTubeExt_add_const R W hη E h_cov h_tr hperm α c hz]
      · intro z hz Λ _
        obtain ⟨g, rfl⟩ := spinorPhi_surjective Λ
        have hzg : spinorPhi g • z ∈ permutedExtendedTube 4 :=
          permutedExtendedTube_lorentz_invariant 4 (spinorPhi g) hz
        dsimp [G_pet]
        have h_cov_sum : ∀ α : Fin 4 → ι,
            wightmanPermutedTubeExt R W η E 4 α (spinorPhi g • z) =
              ∑ β : Fin 4 → ι, Tm R 4 g α β * wightmanPermutedTubeExt R W η E 4 β z :=
          fun α => wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm g α hz
        simp_rw [h_cov_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        have h_eq_mul : (∑ α : Fin 4 → ι,
            lMat R (spinorPhi g • z) ρ α * (Tm R 4 g α β * wightmanPermutedTubeExt R W η E 4 β z)) =
            (lMat R (spinorPhi g • z) * Matrix.of (Tm R 4 g)) ρ β *
              wightmanPermutedTubeExt R W η E 4 β z := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by
            change lMat R (spinorPhi g • z) ρ α * (Tm R 4 g α β * _) =
              lMat R (spinorPhi g • z) ρ α * Tm R 4 g α β * _
            ring
        rw [h_eq_mul, lMat_equivariant]
  choose g_pet hg_pet_diff hg_pet_eq using hG_pet_desc
  have hH_ext : ∀ ρ : RowIdx (maxBideg R) ι,
      ∃ H : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ H Ω ∧
        Set.EqOn H (g_pet ρ) invariantPermutedTube4 :=
    fun ρ => hΩ_hol.2.2.2 (g_pet ρ) (hg_pet_diff ρ)
  choose H_inv hH_diff hH_eq using hH_ext
  let Ω₀ : Set (Fin 6 → ℂ) := Ω \ { W | gramDet4 W = 0 }
  have hΩ₀_open : IsOpen Ω₀ :=
    hΩ_hol.1.sdiff (isClosed_eq differentiable_gramDet4.continuous continuous_const)
  have hΩ₀_conn : IsConnected Ω₀ := isConnected_diff_gramDet4_zero hΩ_hol.1 hΩ_hol.2.1 hΩ_cut
  have hΩ₀_sub : Ω₀ ⊆ invariantCutDomain4 := Set.sdiff_subset.trans hΩ_cut
  let U_reg : Set (Fin 4 → Fin 4 → ℂ) := invariantMap4 ⁻¹' Ω₀
  have hU_reg_open : IsOpen U_reg := hΩ₀_open.preimage continuous_invariantMap4
  have hU_reg_conn : IsConnected U_reg :=
    isConnected_preimage_invariantMap4 hΩ₀_open hΩ₀_conn hΩ₀_sub
  have hU_reg_sub : U_reg ⊆ Ω_cfg := Set.preimage_mono Set.sdiff_subset
  have h_pet_reg_open : IsOpen (permutedExtendedTube 4 ∩ U_reg) :=
    (isOpen_permutedExtendedTube 4).inter hU_reg_open
  have h_pet_reg_ne : (permutedExtendedTube 4 ∩ U_reg).Nonempty := by
    have h_conn_pet0 := isConnected_diff_gramDet4_zero isOpen_invariantPermutedTube4
      isConnected_invariantPermutedTube4 invariantPermutedTube4_subset_invariantCutDomain4
    obtain ⟨W₀, hW₀_pet, hW₀_det⟩ := h_conn_pet0.nonempty
    obtain ⟨z₀, hz₀⟩ := surjective_invariantMap4 W₀
    refine ⟨z₀, ?_, ?_⟩
    · rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4, Set.mem_preimage, hz₀]
      exact hW₀_pet
    · exact ⟨hΩ_hol.2.2.1 (hz₀ ▸ hW₀_pet), hz₀ ▸ hW₀_det⟩
  let V_plus : Submodule ℂ ((Fin 4 → ι) → ℂ) := LinearMap.range (parityProj4 R).mulVecLin
  let b : Module.Basis (Fin (Module.finrank ℂ V_plus)) ℂ V_plus := Module.finBasis ℂ V_plus
  let d : ℕ := Module.finrank ℂ V_plus
  let B : Matrix (Fin 4 → ι) (Fin d) ℂ := Matrix.of fun α j => (b j).1 α
  have hB_inj : ∀ w : Fin d → ℂ, B *ᵥ w = 0 → w = 0 := by
    intro w hw
    have hsum : ∑ j : Fin d, w j • b j = 0 := by
      apply Subtype.ext
      ext α
      have hα := congrFun hw α
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply] at hα
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      simpa only [mul_comm] using hα
    exact funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) w hsum)
  have hB_proj : ∀ w : Fin d → ℂ, parityProj4 R *ᵥ (B *ᵥ w) = B *ᵥ w := by
    intro w
    have h_in : B *ᵥ w ∈ V_plus := by
      have h_eq : B *ᵥ w = ∑ j : Fin d, w j • (b j).1 := by
        ext α
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h_eq]
      exact Submodule.sum_mem V_plus fun j _ => Submodule.smul_mem V_plus (w j) (b j).2
    obtain ⟨u, hu⟩ := h_in
    rw [← hu]
    change parityProj4 R *ᵥ (parityProj4 R *ᵥ u) = parityProj4 R *ᵥ u
    rw [Matrix.mulVec_mulVec, parityProj4_mul_self]
  have h_proj_in_B : ∀ v : (Fin 4 → ι) → ℂ,
      parityProj4 R *ᵥ v = v → ∃ w : Fin d → ℂ, B *ᵥ w = v := by
    intro v hv
    have hv_mem : v ∈ V_plus := ⟨v, hv⟩
    have h_rep := b.sum_repr ⟨v, hv_mem⟩
    refine ⟨fun j => b.repr ⟨v, hv_mem⟩ j, ?_⟩
    ext α
    have hα := congrArg (fun x : V_plus => x.1 α) h_rep
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, B, Matrix.of_apply] at hα ⊢
    simpa only [mul_comm] using hα
  let M : (Fin 4 → Fin 4 → ℂ) → Matrix (RowIdx (maxBideg R) ι) (Fin d) ℂ :=
    fun z => lMat R z * B
  have hM_inj : ∀ z ∈ U_reg, ∀ w : Fin d → ℂ, M z *ᵥ w = 0 → w = 0 := by
    intro z hz w hw
    dsimp [M] at hw
    rw [← Matrix.mulVec_mulVec] at hw
    have hBw0 : B *ᵥ w = 0 :=
      lMat_injective_on_parityProj R hz.2 (B *ᵥ w) (hB_proj w) hw
    exact hB_inj w hBw0
  let H_cfg : RowIdx (maxBideg R) ι → (Fin 4 → Fin 4 → ℂ) → ℂ :=
    fun ρ z => H_inv ρ (invariantMap4 z)
  have hH_cfg_diff : ∀ ρ : RowIdx (maxBideg R) ι, DifferentiableOn ℂ (H_cfg ρ) Ω_cfg :=
    fun ρ => (hH_diff ρ).comp differentiable_invariantMap4.differentiableOn (fun _ hz => hz)
  have h_aug_zero : ∀ (z : Fin 4 → Fin 4 → ℂ), z ∈ U_reg →
      ∀ (r : Fin d → RowIdx (maxBideg R) ι) (ρ : RowIdx (maxBideg R) ι),
        (augMat (M z) (fun σ => H_cfg σ z) r ρ).det = 0 := by
    intro z hz r ρ
    let φ : (Fin 4 → Fin 4 → ℂ) → ℂ := fun z' => (augMat (M z') (fun σ => H_cfg σ z') r ρ).det
    have hφ_diff : DifferentiableOn ℂ φ U_reg := by
      have h_entry : ∀ i j : Fin (d + 1),
          DifferentiableOn ℂ (fun z' => augMat (M z') (fun σ => H_cfg σ z') r ρ i j) U_reg := by
        intro i j
        dsimp [augMat]
        split_ifs with hi hj hj
        · change DifferentiableOn ℂ (fun z' => (lMat R z' * B) (r ⟨i.val, hi⟩) ⟨j.val, hj⟩) U_reg
          have h_eq : (fun z' => (lMat R z' * B) (r ⟨i.val, hi⟩) ⟨j.val, hj⟩) =
              fun z' => ∑ α : Fin 4 → ι, lMat R z' (r ⟨i.val, hi⟩) α * B α ⟨j.val, hj⟩ := by
            ext z'; rw [Matrix.mul_apply]
          rw [h_eq]
          exact DifferentiableOn.fun_sum fun α _ =>
            (differentiable_lMat R _ α).differentiableOn.mul_const _
        · exact (hH_cfg_diff _).mono hU_reg_sub
        · change DifferentiableOn ℂ (fun z' => (lMat R z' * B) ρ ⟨j.val, hj⟩) U_reg
          have h_eq : (fun z' => (lMat R z' * B) ρ ⟨j.val, hj⟩) =
              fun z' => ∑ α : Fin 4 → ι, lMat R z' ρ α * B α ⟨j.val, hj⟩ := by
            ext z'; rw [Matrix.mul_apply]
          rw [h_eq]
          exact DifferentiableOn.fun_sum fun α _ =>
            (differentiable_lMat R _ α).differentiableOn.mul_const _
        · exact (hH_cfg_diff _).mono hU_reg_sub
      have h_det_exp : φ = fun z' => ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin (d + 1), augMat (M z') (fun s => H_cfg s z') r ρ (σ i) i := by
        ext z'
        dsimp [φ]
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [h_det_exp]
      refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_mul ?_ _
      exact differentiableOn_finset_prod Finset.univ
        (fun i z' => augMat (M z') (fun s => H_cfg s z') r ρ (σ i) i)
        (fun i _ => h_entry (σ i) i)
    have hφ_pet : Set.EqOn φ 0 (permutedExtendedTube 4 ∩ U_reg) := by
      intro z' ⟨hz'_pet, _⟩
      let v : (Fin 4 → ι) → ℂ := fun α => wightmanPermutedTubeExt R W η E 4 α z'
      have hv_proj : parityProj4 R *ᵥ v = v :=
        parityProj4_mulVec_of_permutedExtendedTube R W hη E h_cov hperm hz'_pet
      obtain ⟨w, hw⟩ := h_proj_in_B v hv_proj
      have h_col_eq : ∀ σ : RowIdx (maxBideg R) ι, H_cfg σ z' = (M z' *ᵥ w) σ := by
        intro σ
        dsimp [H_cfg, M]
        have hW_pet : invariantMap4 z' ∈ invariantPermutedTube4 :=
          (mem_permutedExtendedTube_four_iff_invariantMap4 z').mp hz'_pet
        rw [hH_eq σ hW_pet]
        change (g_pet σ ∘ invariantMap4) z' = _
        rw [← hg_pet_eq σ hz'_pet]
        dsimp [G_pet]
        rw [← Matrix.mulVec_mulVec, hw]
        rfl
      have h_last_col : (augMat (M z') (fun σ => H_cfg σ z') r ρ).col (Fin.last d) =
          ∑ k : Fin d, w k • (augMat (M z') (fun σ => H_cfg σ z') r ρ).col k.castSucc := by
        ext i
        simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        induction i using Fin.lastCases with
        | last =>
          rw [augMat_last_last, h_col_eq ρ]
          simp only [augMat_last_castSucc, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun k _ => by ring
        | cast i =>
          rw [augMat_castSucc_last, h_col_eq (r i)]
          simp only [augMat_castSucc_castSucc, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun k _ => by ring
      have h_det0 : (augMat (M z') (fun σ => H_cfg σ z') r ρ).det = 0 := by
        let A := augMat (M z') (fun σ => H_cfg σ z') r ρ
        have h_upd : A = A.updateCol (Fin.last d) (∑ k : Fin d, w k • A.col k.castSucc) := by
          ext i j
          by_cases hj : j = Fin.last d
          · subst hj
            have hi := congrFun h_last_col i
            simp only [Matrix.col_apply, Matrix.updateCol_self] at hi ⊢
            exact hi
          · simp [hj]
        change A.det = 0
        rw [h_upd]
        have h_step : ∀ (s : Finset (Fin d)), (∀ k ∈ s, k.castSucc ≠ Fin.last d) →
            (A.updateCol (Fin.last d) (∑ k ∈ s, w k • A.col k.castSucc)).det = 0 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            rw [Matrix.det_succ_column _ (Fin.last d)]
            exact Finset.sum_eq_zero fun i _ => by simp
          | insert k s hk ih =>
            have hk_ne : k.castSucc ≠ Fin.last d := hs k (Finset.mem_insert_self k s)
            rw [Finset.sum_insert hk, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
            have h_dup : (A.updateCol (Fin.last d) (A.col k.castSucc)).det = 0 :=
              Matrix.det_zero_of_column_eq (i := Fin.last d) (j := k.castSucc) hk_ne.symm
                (fun i => by simp)
            rw [h_dup, mul_zero, zero_add]
            exact ih fun m hm => hs m (Finset.mem_insert_of_mem hm)
        exact h_step Finset.univ fun k _ => (Fin.castSucc_lt_last k).ne
      exact h_det0
    exact differentiableOn_eqOn_of_isPreconnected hU_reg_open hU_reg_conn.isPreconnected
      hφ_diff (differentiableOn_const 0) h_pet_reg_open Set.inter_subset_right
      h_pet_reg_ne hφ_pet hz
  let F_reg : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ := fun α z =>
    if hz : z ∈ U_reg then
      let r := Classical.choose (exists_submatrix_det_ne_zero_of_mulVec_inj (M z) (hM_inj z hz))
      (B *ᵥ (((M z).submatrix r id)⁻¹ *ᵥ (fun i => H_cfg (r i) z))) α
    else 0
  have hF_reg_sol : ∀ z ∈ U_reg,
      parityProj4 R *ᵥ (fun α => F_reg α z) = (fun α => F_reg α z) ∧
      lMat R z *ᵥ (fun α => F_reg α z) = (fun ρ => H_cfg ρ z) := by
    intro z hz
    let r := Classical.choose (exists_submatrix_det_ne_zero_of_mulVec_inj (M z) (hM_inj z hz))
    have hr_det : ((M z).submatrix r id).det ≠ 0 :=
      Classical.choose_spec (exists_submatrix_det_ne_zero_of_mulVec_inj (M z) (hM_inj z hz))
    have h_eq : (fun α => F_reg α z) =
        B *ᵥ (((M z).submatrix r id)⁻¹ *ᵥ (fun i => H_cfg (r i) z)) := by
      ext α; exact dite_eq_left hz
    rw [h_eq]
    refine ⟨hB_proj _, ?_⟩
    ext ρ
    rw [Matrix.mulVec_mulVec]
    exact augMat_det_zero_imp (M z) (fun σ => H_cfg σ z) r ρ hr_det (h_aug_zero z hz r ρ)
  have hF_reg_uniq : ∀ z ∈ U_reg, ∀ v : (Fin 4 → ι) → ℂ,
      parityProj4 R *ᵥ v = v → lMat R z *ᵥ v = (fun ρ => H_cfg ρ z) →
      v = fun α => F_reg α z := by
    intro z hz v hv_proj hv_L
    obtain ⟨h1, h2⟩ := hF_reg_sol z hz
    have hdiff_proj : parityProj4 R *ᵥ (v - fun α => F_reg α z) = v - fun α => F_reg α z := by
      rw [Matrix.mulVec_sub, hv_proj, h1]
    have hdiff_L : lMat R z *ᵥ (v - fun α => F_reg α z) = 0 := by
      rw [Matrix.mulVec_sub, hv_L, h2, sub_self]
    exact sub_eq_zero.mp (lMat_injective_on_parityProj R hz.2 _ hdiff_proj hdiff_L)
  have hF_reg_diff : ∀ α : Fin 4 → ι, DifferentiableOn ℂ (F_reg α) U_reg := by
    intro α z₀ hz₀
    let r₀ := Classical.choose (exists_submatrix_det_ne_zero_of_mulVec_inj (M z₀) (hM_inj z₀ hz₀))
    have hr₀_det : ((M z₀).submatrix r₀ id).det ≠ 0 :=
      Classical.choose_spec (exists_submatrix_det_ne_zero_of_mulVec_inj (M z₀) (hM_inj z₀ hz₀))
    let A_fn : (Fin 4 → Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ := fun z => (M z).submatrix r₀ id
    have hA_diff : ∀ i j : Fin d, DifferentiableOn ℂ (fun z => A_fn z i j) U_reg := by
      intro i j
      have h_eq : (fun z => A_fn z i j) =
          fun z => ∑ γ : Fin 4 → ι, lMat R z (r₀ i) γ * B γ j := by
        ext z; dsimp [A_fn, M]; rw [Matrix.mul_apply]
      rw [h_eq]
      exact DifferentiableOn.fun_sum fun γ _ =>
        (differentiable_lMat R _ γ).differentiableOn.mul_const _
    have h_det_diff : DifferentiableOn ℂ (fun z => (A_fn z).det) U_reg := by
      have h_exp : (fun z => (A_fn z).det) = fun z => ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin d, A_fn z (σ i) i := by
        ext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [h_exp]
      refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_mul ?_ _
      exact differentiableOn_finset_prod Finset.univ (fun i z => A_fn z (σ i) i)
        fun i _ => hA_diff (σ i) i
    let V_loc : Set (Fin 4 → Fin 4 → ℂ) := { z ∈ U_reg | (A_fn z).det ≠ 0 }
    have hV_open : IsOpen V_loc :=
      hU_reg_open.inter (isOpen_ne.preimage (h_det_diff.continuousOn.continuousAt
        (hU_reg_open.mem_nhds hz₀) |> fun _ => by
          have h_cont : Continuous (fun z => (A_fn z).det) := by
            have h_exp : (fun z => (A_fn z).det) = fun z => ∑ σ : Equiv.Perm (Fin d),
                ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin d, A_fn z (σ i) i := by
              ext z
              rw [Matrix.det_apply]
              refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
            rw [h_exp]
            refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
            refine continuous_finsetProd _ fun i _ => ?_
            have h_d : Differentiable ℂ (fun z => A_fn z (σ i) i) := by
              have h_eq : (fun z => A_fn z (σ i) i) =
                  fun z => ∑ γ : Fin 4 → ι, lMat R z (r₀ (σ i)) γ * B γ i := by
                ext z; dsimp [A_fn, M]; rw [Matrix.mul_apply]
              rw [h_eq]
              exact Differentiable.fun_sum fun γ _ => (differentiable_lMat R _ γ).mul_const _
            exact h_d.continuous
          exact h_cont))
    have hz₀_V : z₀ ∈ V_loc := ⟨hz₀, hr₀_det⟩
    let F_loc : (Fin 4 → Fin 4 → ℂ) → ℂ := fun z =>
      (B *ᵥ ((A_fn z)⁻¹ *ᵥ (fun i => H_cfg (r₀ i) z))) α
    have h_eq_V : Set.EqOn F_loc (F_reg α) V_loc := by
      intro z hz
      have h_sol : parityProj4 R *ᵥ (B *ᵥ ((A_fn z)⁻¹ *ᵥ (fun i => H_cfg (r₀ i) z))) =
          B *ᵥ ((A_fn z)⁻¹ *ᵥ (fun i => H_cfg (r₀ i) z)) ∧
          lMat R z *ᵥ (B *ᵥ ((A_fn z)⁻¹ *ᵥ (fun i => H_cfg (r₀ i) z))) =
            fun ρ => H_cfg ρ z := by
        refine ⟨hB_proj _, ?_⟩
        ext ρ
        rw [Matrix.mulVec_mulVec]
        exact augMat_det_zero_imp (M z) (fun σ => H_cfg σ z) r₀ ρ hz.2 (h_aug_zero z hz.1 r₀ ρ)
      have hv_eq := hF_reg_uniq z hz.1 _ h_sol.1 h_sol.2
      exact congrFun hv_eq α
    have hF_loc_diff : DifferentiableOn ℂ F_loc V_loc := by
      have h_inv_entry : ∀ i j : Fin d, DifferentiableOn ℂ (fun z => (A_fn z)⁻¹ i j) V_loc := by
        intro i j
        have h_eq : Set.EqOn (fun z => (A_fn z)⁻¹ i j)
            (fun z => (A_fn z).det⁻¹ * (A_fn z).adjugate i j) V_loc := by
          intro z _
          dsimp only
          rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
        refine DifferentiableOn.congr ?_ h_eq
        have h_det_inv : DifferentiableOn ℂ (fun z => (A_fn z).det⁻¹) V_loc := fun z hz =>
          ((h_det_diff z hz.1).differentiableAt (hU_reg_open.mem_nhds hz.1)).inv
            hz.2 |>.differentiableWithinAt
        have h_adj_diff : DifferentiableOn ℂ (fun z => (A_fn z).adjugate i j) V_loc := by
          have h_adj_eq : (fun z => (A_fn z).adjugate i j) = fun z =>
              (A_fn z).transpose.cramer (Pi.single i 1) j := by
            ext z
            rw [Matrix.adjugate_def]
            rfl
          rw [h_adj_eq]
          have h_cram : (fun z => (A_fn z).transpose.cramer (Pi.single i 1) j) = fun z =>
              ((A_fn z).transpose.updateCol j (Pi.single i 1)).det := by
            ext z; exact Matrix.cramer_apply _ _ _
          rw [h_cram]
          have h_exp : (fun z => ((A_fn z).transpose.updateCol j (Pi.single i 1)).det) =
              fun z => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin d, ((A_fn z).transpose.updateCol j (Pi.single i 1)) (σ k) k := by
            ext z
            rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
          rw [h_exp]
          refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_mul ?_ _
          refine differentiableOn_finset_prod Finset.univ
            (fun k z => ((A_fn z).transpose.updateCol j (Pi.single i 1)) (σ k) k) fun k _ => ?_
          by_cases hk : k = j
          · subst hk
            simp only [Matrix.updateCol_self]
            exact differentiableOn_const _
          · simp only [Matrix.updateCol_ne hk, Matrix.transpose_apply]
            exact (hA_diff k (σ k)).mono (fun _ h => h.1)
        exact h_det_inv.mul h_adj_diff
      have h_loc_eq : F_loc = fun z => ∑ j : Fin d, B α j *
          ∑ i : Fin d, (A_fn z)⁻¹ j i * H_cfg (r₀ i) z := by
        ext z
        dsimp [F_loc, Matrix.mulVec, dotProduct]
      rw [h_loc_eq]
      refine DifferentiableOn.fun_sum fun j _ => DifferentiableOn.const_mul ?_ _
      refine DifferentiableOn.fun_sum fun i _ => ?_
      exact (h_inv_entry j i).mul ((hH_cfg_diff _).mono (fun _ h => hU_reg_sub h.1))
    have h_ev : F_reg α =ᶠ[𝓝 z₀] F_loc :=
      Filter.eventually_of_mem (hV_open.mem_nhds hz₀_V) (fun z hz => (h_eq_V hz).symm)
    have h_at : DifferentiableAt ℂ F_loc z₀ :=
      (hF_loc_diff z₀ hz₀_V).differentiableAt (hV_open.mem_nhds hz₀_V)
    exact (h_at.congr_of_eventuallyEq h_ev).differentiableWithinAt
  have hF_reg_eq_pet : ∀ α : Fin 4 → ι,
      Set.EqOn (F_reg α) (wightmanPermutedTubeExt R W η E 4 α)
        (permutedExtendedTube 4 ∩ U_reg) := by
    intro α z ⟨hz_pet, hz_reg⟩
    let v : (Fin 4 → ι) → ℂ := fun β => wightmanPermutedTubeExt R W η E 4 β z
    have hv_proj : parityProj4 R *ᵥ v = v :=
      parityProj4_mulVec_of_permutedExtendedTube R W hη E h_cov hperm hz_pet
    have hv_L : lMat R z *ᵥ v = fun ρ => H_cfg ρ z := by
      ext ρ
      dsimp [H_cfg]
      have hW_pet : invariantMap4 z ∈ invariantPermutedTube4 :=
        (mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz_pet
      rw [hH_eq ρ hW_pet]
      change _ = (g_pet ρ ∘ invariantMap4) z
      rw [← hg_pet_eq ρ hz_pet]
      rfl
    have h_eq := hF_reg_uniq z hz_reg v hv_proj hv_L
    exact (congrFun h_eq α).symm
  let F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ := fun α z =>
    if z ∈ permutedExtendedTube 4 then wightmanPermutedTubeExt R W η E 4 α z else F_reg α z
  have hΩ_cfg_cov : Ω_cfg = permutedExtendedTube 4 ∪ U_reg := by
    ext z
    constructor
    · intro hz
      by_cases hz_pet : z ∈ permutedExtendedTube 4
      · exact Or.inl hz_pet
      · refine Or.inr ⟨hz, hΩ_det (invariantMap4 z) hz ?_⟩
        intro h
        exact hz_pet ((mem_permutedExtendedTube_four_iff_invariantMap4 z).mpr h)
    · rintro (hz_pet | hz_reg)
      · exact h_pet_sub hz_pet
      · exact hU_reg_sub hz_reg
  have hF_eq_pet : ∀ α : Fin 4 → ι,
      Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) := by
    intro α z hz
    dsimp [F]
    exact ite_eq_left hz
  have hF_eq_reg : ∀ α : Fin 4 → ι, Set.EqOn (F α) (F_reg α) U_reg := by
    intro α z hz
    by_cases hz_pet : z ∈ permutedExtendedTube 4
    · dsimp [F]
      rw [ite_eq_left hz_pet]
      exact (hF_reg_eq_pet α ⟨hz_pet, hz⟩).symm
    · dsimp [F]
      exact ite_eq_right hz_pet
  have hF_an : ∀ α : Fin 4 → ι, AnalyticOnNhd ℂ (F α) Ω_cfg := by
    intro α
    refine analyticOnNhd_of_differentiableOn_cfg hΩ_cfg_open fun z hz => ?_
    rw [hΩ_cfg_cov] at hz
    rcases hz with hz_pet | hz_reg
    · have h_nhds : permutedExtendedTube 4 ∈ 𝓝 z :=
        (isOpen_permutedExtendedTube 4).mem_nhds hz_pet
      have h_at : DifferentiableAt ℂ (wightmanPermutedTubeExt R W η E 4 α) z :=
        (differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α z hz_pet).differentiableAt
          h_nhds
      exact (h_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem h_nhds (hF_eq_pet α))).differentiableWithinAt
    · have h_nhds : U_reg ∈ 𝓝 z := hU_reg_open.mem_nhds hz_reg
      have h_at : DifferentiableAt ℂ (F_reg α) z :=
        (hF_reg_diff α z hz_reg).differentiableAt h_nhds
      exact (h_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem h_nhds (hF_eq_reg α))).differentiableWithinAt
  have hF_fwd : ∀ α : Fin 4 → ι, ∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z := fun α z hz => by
    rw [hF_eq_pet α (forward_tube_subset_permutedExtendedTube 4 hz)]
    exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz
  have hF_uniq : ∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
      DifferentiableOn ℂ G Ω_cfg →
      Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) →
      Set.EqOn G (F α) Ω_cfg := fun α G hG_diff hG_eq =>
    holomorphicExtension_unique hΩ_cfg_open hΩ_cfg_conn.isPreconnected
      (isOpen_permutedExtendedTube 4) (isConnected_permutedExtendedTube 4).nonempty
      h_pet_sub hG_diff (hF_an α).differentiableOn hG_eq (hF_eq_pet α)
  have hΩ_cfg_lor : ∀ (Λ : SpecialSpecialComplexLorentzGroup) {z : Fin 4 → Fin 4 → ℂ},
      z ∈ Ω_cfg → (Λ • z) ∈ Ω_cfg := fun Λ z hz => by
    change invariantMap4 (Λ • z) ∈ Ω
    rwa [invariantMap4_lorentz_invariant]
  have hΩ_cfg_add : ∀ (c : Fin 4 → ℂ) {z : Fin 4 → Fin 4 → ℂ},
      z ∈ Ω_cfg → (fun i => z i + c) ∈ Ω_cfg := fun c z hz => by
    change invariantMap4 (fun i => z i + c) ∈ Ω
    rwa [invariantMap4_add_const]
  have hΩ_cfg_perm : ∀ (π : Equiv.Perm (Fin 4)) {z : Fin 4 → Fin 4 → ℂ},
      z ∈ Ω_cfg → (z ∘ π) ∈ Ω_cfg := fun π z hz => by
    change invariantMap4 (z ∘ π) ∈ Ω
    rw [invariantMap4_perm]
    exact hΩ_perm π (invariantMap4 z) hz
  have hF_lor : ∀ (g : SL2C × SL2C) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
      F α (spinorPhi g • z) = ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ g (α i) (β i)) * F β z := by
    intro g α z hz
    let L : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → Fin 4 → ℂ) := fun w => spinorPhi g • w
    have hL_diff : Differentiable ℂ L := (lorentzCfgCLM4 (spinorPhi g)).differentiable
    let G₁ : (Fin 4 → Fin 4 → ℂ) → ℂ := fun w => F α (L w)
    let G₂ : (Fin 4 → Fin 4 → ℂ) → ℂ :=
      fun w => ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ g (α i) (β i)) * F β w
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω_cfg :=
      (hF_an α).differentiableOn.comp hL_diff.differentiableOn
        (fun w hw => hΩ_cfg_lor (spinorPhi g) hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ Ω_cfg :=
      DifferentiableOn.fun_sum fun β _ => (hF_an β).differentiableOn.const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube 4) := by
      intro w hw
      have hwg : spinorPhi g • w ∈ permutedExtendedTube 4 :=
        permutedExtendedTube_lorentz_invariant 4 (spinorPhi g) hw
      dsimp [G₁, G₂, L]
      rw [hF_eq_pet α hwg, wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm g α hw]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq_pet β hw]
    exact holomorphicExtension_unique hΩ_cfg_open hΩ_cfg_conn.isPreconnected
      (isOpen_permutedExtendedTube 4) (isConnected_permutedExtendedTube 4).nonempty
      h_pet_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_trans : ∀ (c : Fin 4 → ℂ) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
      F α (fun i => z i + c) = F α z := by
    intro c α z hz
    let T : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → Fin 4 → ℂ) := fun w i => w i + c
    have hT_diff : Differentiable ℂ T :=
      differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c)
    let G₁ : (Fin 4 → Fin 4 → ℂ) → ℂ := fun w => F α (T w)
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω_cfg :=
      (hF_an α).differentiableOn.comp hT_diff.differentiableOn (fun w hw => hΩ_cfg_add c hw)
    have h_on_pet : Set.EqOn G₁ (F α) (permutedExtendedTube 4) := by
      intro w hw
      have hwc : T w ∈ permutedExtendedTube 4 := permutedExtendedTube_add_const 4 c hw
      dsimp [G₁, T]
      rw [hF_eq_pet α hwc, wightmanPermutedTubeExt_add_const R W hη E h_cov h_tr hperm α c hw,
        ← hF_eq_pet α hw]
    exact holomorphicExtension_unique hΩ_cfg_open hΩ_cfg_conn.isPreconnected
      (isOpen_permutedExtendedTube 4) (isConnected_permutedExtendedTube 4).nonempty
      h_pet_sub hG₁_diff (hF_an α).differentiableOn h_on_pet (fun _ _ => rfl) hz
  have hF_perm : ∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
      F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z := by
    intro π α z hz
    let P : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → Fin 4 → ℂ) := fun w => w ∘ π
    have hP_diff : Differentiable ℂ P :=
      differentiable_pi.mpr fun i => differentiable_apply (π i)
    let G₁ : (Fin 4 → Fin 4 → ℂ) → ℂ := fun w => F (α ∘ π) (P w)
    let G₂ : (Fin 4 → Fin 4 → ℂ) → ℂ := fun w => η ^ permInversions π * F α w
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω_cfg :=
      (hF_an (α ∘ π)).differentiableOn.comp hP_diff.differentiableOn
        (fun w hw => hΩ_cfg_perm π hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ Ω_cfg := (hF_an α).differentiableOn.const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube 4) := by
      intro w hw
      have hwπ : w ∘ π ∈ permutedExtendedTube 4 := permutedExtendedTube_perm_invariant 4 π hw
      dsimp [G₁, G₂, P]
      rw [hF_eq_pet (α ∘ π) hwπ, hF_eq_pet α hw]
      exact wightmanPermutedTubeExt_perm R W hη E hperm π α hw
    exact holomorphicExtension_unique hΩ_cfg_open hΩ_cfg_conn.isPreconnected
      (isOpen_permutedExtendedTube 4) (isConnected_permutedExtendedTube 4).nonempty
      h_pet_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_pct : ∀ (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
      F α (-(z ∘ Fin.rev)) =
        η ^ 6 * ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z := by
    intro α z hz
    let revPerm4 : Equiv.Perm (Fin 4) :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    have hperm_rev6 : permInversions revPerm4 = 6 := by decide
    have hz_rev : z ∘ Fin.rev ∈ Ω_cfg := hΩ_cfg_perm revPerm4 hz
    rw [← spinorPhi_neg_one_one_smul 4 (z ∘ Fin.rev), hF_lor (-1, 1) α (z ∘ Fin.rev) hz_rev,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hβ_eq : (β ∘ Fin.rev) ∘ ⇑revPerm4 = β := by ext i; simp [revPerm4, Fin.rev_rev]
    have hperm_rev := hF_perm revPerm4 (β ∘ Fin.rev) z hz
    rw [hβ_eq, hperm_rev6] at hperm_rev
    change (∏ i : Fin 4, R.σ (-1, 1) (α i) (β i)) * F β (z ∘ ⇑revPerm4) = _
    rw [hperm_rev]
    ring
  exact ⟨F, hF_an, hF_eq_pet, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct⟩

private def coeRealLinearMap4 : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℂ) where
  toFun := coeReal 4
  map_add' x y := by ext i μ; simp [coeReal]
  map_smul' c x := by ext i μ; simp [coeReal]

private def coeRealCLM4 : (Fin 4 → Fin 4 → ℝ) →L[ℝ] (Fin 4 → Fin 4 → ℂ) :=
  coeRealLinearMap4.toContinuousLinearMap

private lemma coeReal_poincareAct4 (a : Fin 4 → ℝ) (A : SL2C) (x : Fin 4 → Fin 4 → ℝ) :
    coeReal 4 (fun i => poincareAct a A (x i)) =
      fun i => (spinorPhi (A, sl2cConjHom A) • coeReal 4 x) i + fun μ => (a μ : ℂ) := by
  ext i μ
  change (((lorentzOfSL2C A).mulVec (x i) + a) μ : ℂ) =
    ((spinorPhi (A, Geometry.MatrixAnalysis.sl2c_conj A)).val.val *ᵥ coeReal 4 x i) μ + (a μ : ℂ)
  rw [← lorentzOfSL2C_map A]
  simp only [Pi.add_apply, Complex.ofReal_add, Matrix.mulVec, dotProduct, Matrix.map_apply,
    coeReal, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

lemma coeReal_totallySpacelike4_eq : totallySpacelike 4 = totallySpacelike4 :=
  rfl

theorem wightman_fourPoint_spinor_extension_of_invDomain
    (Ω : Set (Fin 6 → ℂ))
    (hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (hΩ_cut : Ω ⊆ invariantCutDomain4)
    (hΩ_perm : ∀ π : Equiv.Perm (Fin 4), ∀ W ∈ Ω, permInv4 π W ∈ Ω)
    (hΩ_det : ∀ W ∈ Ω, W ∉ invariantPermutedTube4 → gramDet4 W ≠ 0)
    (hΩ_rs : realSpacelikeInv4 ⊆ Ω)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E)) :
    let Ω_cfg := invariantMap4 ⁻¹' Ω
    ∃ F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ,
      (∀ α : Fin 4 → ι, AnalyticOnNhd ℂ (F α) Ω_cfg) ∧
      (∀ α : Fin 4 → ι,
        Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4)) ∧
      (∀ α : Fin 4 → ι, ∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z) ∧
      (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G Ω_cfg →
        Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) →
        Set.EqOn G (F α) Ω_cfg) ∧
      (∀ (g : SL2C × SL2C) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F α (spinorPhi g • z) =
          ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ g (α i) (β i)) * F β z) ∧
      (∀ (c : Fin 4 → ℂ) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F α (fun i => z i + c) = F α z) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
      (∀ (α : Fin 4 → ι), ∀ z ∈ Ω_cfg,
        F α (-(z ∘ Fin.rev)) =
          η ^ 6 * ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z) ∧
      (∀ α : Fin 4 → ι,
        AnalyticOnNhd ℝ (fun x : Fin 4 → Fin 4 → ℝ => F α (coeReal 4 x)) (totallySpacelike 4)) ∧
      (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℝ) → ℂ) (U : Set (Fin 4 → Fin 4 → ℝ)),
        AnalyticOnNhd ℝ G (totallySpacelike 4) →
        IsOpen U → U.Nonempty → U ⊆ totallySpacelike 4 →
        Set.EqOn G (fun x => F α (coeReal 4 x)) U →
        Set.EqOn G (fun x => F α (coeReal 4 x)) (totallySpacelike 4)) ∧
      (∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin 4 → ι), ∀ x ∈ totallySpacelike 4,
        F α (coeReal 4 (fun i => poincareAct a A (x i))) =
          ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.rep A (α i) (β i)) * F β (coeReal 4 x)) ∧
      (∀ (α : Fin 4 → ι) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
        tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
        W 4 α f = ∫ x : Fin 4 → Fin 4 → ℝ, F α (coeReal 4 x) * f x) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι)
          (f f' : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
        tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
        (∀ x : Fin 4 → Fin 4 → ℝ, f' (x ∘ π) = f x) →
        W 4 α f = η ^ permInversions π * W 4 (α ∘ π) f') := by
  intro Ω_cfg
  obtain ⟨F, hF_an, hF_eq_pet, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct⟩ :=
    wightman_fourPoint_spinor_extension_base_of_invDomain Ω hΩ_hol hΩ_cut hΩ_perm hΩ_det
      R W hη E h_cov h_tr hperm
  have hΩ_cfg_open : IsOpen Ω_cfg := hΩ_hol.1.preimage continuous_invariantMap4
  have h_pet_sub : permutedExtendedTube 4 ⊆ Ω_cfg := by
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    exact Set.preimage_mono hΩ_hol.2.2.1
  have h_ts_sub : coeReal 4 '' totallySpacelike 4 ⊆ Ω_cfg := by
    rintro _ ⟨x, hx, rfl⟩
    change invariantMap4 (coeReal 4 x) ∈ Ω
    exact hΩ_rs ⟨coeReal 4 x, ⟨x, hx, rfl⟩, rfl⟩
  have hF_realAn : ∀ α : Fin 4 → ι,
      AnalyticOnNhd ℝ (fun x : Fin 4 → Fin 4 → ℝ => F α (coeReal 4 x)) (totallySpacelike 4) :=
    fun α x hx => by
      have hC : AnalyticAt ℂ (F α) (coeRealCLM4 x) :=
        hF_an α (coeReal 4 x) (h_ts_sub ⟨x, hx, rfl⟩)
      exact hC.restrictScalars.comp (coeRealCLM4.analyticAt x)
  have hF_realUniq : ∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℝ) → ℂ)
      (U : Set (Fin 4 → Fin 4 → ℝ)),
      AnalyticOnNhd ℝ G (totallySpacelike 4) →
      IsOpen U → U.Nonempty → U ⊆ totallySpacelike 4 →
      Set.EqOn G (fun x => F α (coeReal 4 x)) U →
      Set.EqOn G (fun x => F α (coeReal 4 x)) (totallySpacelike 4) := by
    intro α G U hG_an hU_open hU_ne hU_sub hG_eq
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hev : G =ᶠ[𝓝 x₀] fun x => F α (coeReal 4 x) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx₀) hG_eq
    exact hG_an.eqOn_of_preconnected_of_eventuallyEq (hF_realAn α)
      (isConnected_totallySpacelike 4).isPreconnected (hU_sub hx₀) hev
  have hF_poincare : ∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin 4 → ι), ∀ x ∈ totallySpacelike 4,
      F α (coeReal 4 (fun i => poincareAct a A (x i))) =
        ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.rep A (α i) (β i)) * F β (coeReal 4 x) := by
    intro a A α x hx
    have hx_mem : coeReal 4 x ∈ Ω_cfg := h_ts_sub ⟨x, hx, rfl⟩
    have hAx_mem : spinorPhi (A, sl2cConjHom A) • coeReal 4 x ∈ Ω_cfg := by
      change invariantMap4 (spinorPhi (A, sl2cConjHom A) • coeReal 4 x) ∈ Ω
      rwa [invariantMap4_lorentz_invariant]
    rw [coeReal_poincareAct4 a A x,
      hF_trans (fun μ => (a μ : ℂ)) α _ hAx_mem,
      hF_lor (A, sl2cConjHom A) α (coeReal 4 x) hx_mem]
    rfl
  have hF_bdy : ∀ (α : Fin 4 → ι) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      W 4 α f = ∫ x : Fin 4 → Fin 4 → ℝ, F α (coeReal 4 x) * f x := by
    intro α f hf_supp hf_tsupp
    exact W_eq_integral_of_continuousOn_ext E hΩ_cfg_open
      ((forward_tube_subset_permutedExtendedTube 4).trans h_pet_sub)
      (hF_an α).continuousOn (hF_fwd α) f hf_supp
      ((Set.image_mono hf_tsupp).trans h_ts_sub)
  have hF_micro : ∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι)
      (f f' : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      (∀ x : Fin 4 → Fin 4 → ℝ, f' (x ∘ π) = f x) →
      W 4 α f = η ^ permInversions π * W 4 (α ∘ π) f' := by
    intro π α f f' hf_supp hf_tsupp hff'
    have hf'_eq : (f' : (Fin 4 → Fin 4 → ℝ) → ℂ) =
        (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ∘ ⇑(permCoordCLE 4 π⁻¹).toHomeomorph := by
      ext y
      have hy : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by ext i μ; simp
      have h := hff' (y ∘ ⇑π⁻¹)
      rw [hy] at h
      exact h
    have hf'_supp : HasCompactSupport (f' : (Fin 4 → Fin 4 → ℝ) → ℂ) := by
      rw [hf'_eq]
      exact hf_supp.comp_homeomorph (permCoordCLE 4 π⁻¹).toHomeomorph
    have hf'_tsupp : tsupport (f' : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 := by
      intro y hy
      rw [hf'_eq] at hy
      have hy_in : y ∘ ⇑π⁻¹ ∈ tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (permCoordCLE 4 π⁻¹).continuous hy
      have hts := totallySpacelike_perm (hf_tsupp hy_in) π
      have hy_back : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by ext i μ; simp
      rwa [hy_back] at hts
    rw [hF_bdy α f hf_supp hf_tsupp, hF_bdy (α ∘ π) f' hf'_supp hf'_tsupp,
      ← integral_comp_perm 4 π (fun y => F (α ∘ π) (coeReal 4 y) * f' y),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ)
    · have hx_mem : coeReal 4 x ∈ Ω_cfg := h_ts_sub ⟨x, hf_tsupp hx, rfl⟩
      have hcoe_π : coeReal 4 (x ∘ π) = coeReal 4 x ∘ π := rfl
      rw [hcoe_π, hF_perm π α (coeReal 4 x) hx_mem, hff' x]
      have hη_sq : η ^ permInversions π * η ^ permInversions π = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        rcases hη with rfl | rfl <;> norm_num
      calc F α (coeReal 4 x) * f x
          = (η ^ permInversions π * η ^ permInversions π) * (F α (coeReal 4 x) * f x) := by
            rw [hη_sq, one_mul]
        _ = η ^ permInversions π * (η ^ permInversions π * F α (coeReal 4 x) * f x) := by
            ring
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hff' x, hfx]
      simp
  exact ⟨F, hF_an, hF_eq_pet, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct,
    hF_realAn, hF_realUniq, hF_poincare, hF_bdy, hF_micro⟩

theorem fourPoint_configExtDomain_of_invDomain
    (Ω : Set (Fin 6 → ℂ))
    (hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (hΩ_cut : Ω ⊆ invariantCutDomain4)
    (hΩ_perm : ∀ π : Equiv.Perm (Fin 4), ∀ W ∈ Ω, permInv4 π W ∈ Ω)
    (hΩ_rs : realSpacelikeInv4 ⊆ Ω) :
    let Ω_cfg := invariantMap4 ⁻¹' Ω
    IsOpen Ω_cfg ∧
    IsConnected Ω_cfg ∧
    permutedExtendedTube 4 ⊆ Ω_cfg ∧
    Ω_cfg ⊆ pairwiseCutDomain 4 ∧
    coeReal 4 '' totallySpacelike 4 ⊆ Ω_cfg ∧
    (∀ c : Fin 4 → ℂ, ∀ z ∈ Ω_cfg, (fun i => z i + c) ∈ Ω_cfg) ∧
    (∀ Λ : SpecialSpecialComplexLorentzGroup, ∀ z ∈ Ω_cfg, (Λ • z) ∈ Ω_cfg) ∧
    (∀ π : Equiv.Perm (Fin 4), ∀ z ∈ Ω_cfg, (z ∘ π) ∈ Ω_cfg) := by
  intro Ω_cfg
  have h_pet_sub : permutedExtendedTube 4 ⊆ Ω_cfg := by
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    exact Set.preimage_mono hΩ_hol.2.2.1
  have h_ts_sub : coeReal 4 '' totallySpacelike 4 ⊆ Ω_cfg := by
    rintro _ ⟨x, hx, rfl⟩
    change invariantMap4 (coeReal 4 x) ∈ Ω
    exact hΩ_rs ⟨coeReal 4 x, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨hΩ_hol.1.preimage continuous_invariantMap4,
    isConnected_preimage_invariantMap4 hΩ_hol.1 hΩ_hol.2.1 hΩ_cut,
    h_pet_sub,
    by rw [pairwiseCutDomain_four_eq_preimage_invariantCutDomain4]; exact Set.preimage_mono hΩ_cut,
    h_ts_sub,
    fun c z hz => by change invariantMap4 (fun i => z i + c) ∈ Ω; rwa [invariantMap4_add_const],
    fun Λ z hz => by change invariantMap4 (Λ • z) ∈ Ω; rwa [invariantMap4_lorentz_invariant],
    fun π z hz => by
      change invariantMap4 (z ∘ π) ∈ Ω
      rw [invariantMap4_perm]
      exact hΩ_perm π (invariantMap4 z) hz⟩

theorem freeKG_fourPoint_extension_of_invDomain
    (Ω : Set (Fin 6 → ℂ))
    (hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (hΩ_cut : Ω ⊆ invariantCutDomain4)
    (hΩ_perm : ∀ π : Equiv.Perm (Fin 4), ∀ W ∈ Ω, permInv4 π W ∈ Ω)
    (hΩ_det : ∀ W ∈ Ω, W ∉ invariantPermutedTube4 → gramDet4 W ≠ 0)
    (hΩ_rs : realSpacelikeInv4 ⊆ Ω)
    {m : ℝ} (hm : 0 < m) :
    let Ω_cfg := invariantMap4 ⁻¹' Ω
    (∀ α : Fin 4 → Unit,
      AnalyticOnNhd ℂ (freeKGCutExt m hm 4 α) Ω_cfg ∧
      Set.EqOn (freeKGCutExt m hm 4 α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 4 α)
        (permutedExtendedTube 4) ∧
      (∀ z ∈ forward_tube_n 4,
        freeKGCutExt m hm 4 α z = (freeKGTubeExtension m hm).H 4 α z) ∧
      (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G Ω_cfg →
        Set.EqOn G
          (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 4 α)
          (permutedExtendedTube 4) →
        Set.EqOn G (freeKGCutExt m hm 4 α) Ω_cfg)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 4 → Unit), ∀ z ∈ Ω_cfg,
      freeKGCutExt m hm 4 α (spinorPhi g • z) =
        ∑ β : Fin 4 → Unit, (∏ i : Fin 4, trivialRep.σ g (α i) (β i)) *
          freeKGCutExt m hm 4 β z) ∧
    (∀ (c : Fin 4 → ℂ) (α : Fin 4 → Unit), ∀ z ∈ Ω_cfg,
      freeKGCutExt m hm 4 α (fun i => z i + c) = freeKGCutExt m hm 4 α z) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → Unit), ∀ z ∈ Ω_cfg,
      freeKGCutExt m hm 4 (α ∘ π) (z ∘ π) =
        (1 : ℂ) ^ permInversions π * freeKGCutExt m hm 4 α z) ∧
    (∀ (α : Fin 4 → Unit), ∀ z ∈ Ω_cfg,
      freeKGCutExt m hm 4 α (-(z ∘ Fin.rev)) =
        (1 : ℂ) ^ 6 * ∑ β : Fin 4 → Unit,
          (∏ i : Fin 4, trivialRep.σ (-1, 1) (α i) (β i)) *
            freeKGCutExt m hm 4 (β ∘ Fin.rev) z) ∧
    (∀ (α : Fin 4 → Unit) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      freeKGW m hm 4 α f =
        ∫ x : Fin 4 → Fin 4 → ℝ, freeKGCutExt m hm 4 α (coeReal 4 x) * f x) := by
  intro Ω_cfg
  have hperm : ExtendedTubePermLocalityAt 4 1
      (spinor_H_ext trivialRep (freeKGW m hm) (freeKGTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall 1 _).mp (freeKG_extendedTubePermLocality hm) 4
  obtain ⟨F, _, _, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct, _, _, _, hF_bdy, _⟩ :=
    wightman_fourPoint_spinor_extension_of_invDomain Ω hΩ_hol hΩ_cut hΩ_perm hΩ_det hΩ_rs
      trivialRep (freeKGW m hm) (Or.inl rfl) (freeKGTubeExtension m hm)
      (freeKGTubeCovariant hm) (freeKGTubeTranslationInvariant hm) hperm
  have hsum := (freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.1 4
  obtain ⟨_, _, hpet_sub, hcfg_cut, hts_sub, hcfg_add, hcfg_lor, hcfg_perm⟩ :=
    fourPoint_configExtDomain_of_invDomain Ω hΩ_hol hΩ_cut hΩ_perm hΩ_rs
  have hF_eq : ∀ α : Fin 4 → Unit,
      Set.EqOn (F α) (freeKGCutExt m hm 4 α) Ω_cfg := fun α z hz =>
    (hF_uniq α (freeKGCutExt m hm 4 α) ((hsum α).1.mono hcfg_cut).differentiableOn
      (hsum α).2 hz).symm
  refine ⟨fun α => ⟨(hsum α).1.mono hcfg_cut, (hsum α).2,
      fun z hz => by
        rw [← hF_eq α (hpet_sub (forward_tube_subset_permutedExtendedTube 4 hz))]
        exact hF_fwd α z hz,
      fun G hG_diff hG_eq z hz => (hF_uniq α G hG_diff hG_eq hz).trans (hF_eq α hz)⟩,
    fun g α z hz => by
      have hz' : spinorPhi g • z ∈ Ω_cfg := hcfg_lor (spinorPhi g) z hz
      rw [← hF_eq α hz', hF_lor g α z hz]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq β hz],
    fun c α z hz => by
      have hz' : (fun i => z i + c) ∈ Ω_cfg := hcfg_add c z hz
      rw [← hF_eq α hz', ← hF_eq α hz, hF_trans c α z hz],
    fun π α z hz => by
      have hz' : (z ∘ π) ∈ Ω_cfg := hcfg_perm π z hz
      rw [← hF_eq (α ∘ π) hz', ← hF_eq α hz, hF_perm π α z hz],
    fun α z hz => by
      let revPerm : Equiv.Perm (Fin 4) :=
        { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
      have hz_rev : z ∘ Fin.rev ∈ Ω_cfg := hcfg_perm revPerm z hz
      have hneg : -(z ∘ Fin.rev) = spinorPhi (-1, 1) • (z ∘ Fin.rev) :=
        (spinorPhi_neg_one_one_smul 4 (z ∘ Fin.rev)).symm
      have hneg_mem : -(z ∘ Fin.rev) ∈ Ω_cfg := by
        rw [hneg]
        exact hcfg_lor (spinorPhi (-1, 1)) (z ∘ Fin.rev) hz_rev
      rw [← hF_eq α hneg_mem, hF_pct α z hz]
      refine congrArg ((1 : ℂ) ^ 6 * ·) ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      exact congrArg (fun v => (∏ i : Fin 4, trivialRep.σ (-1, 1) (α i) (β i)) * v)
        (hF_eq (β ∘ Fin.rev) hz),
    fun α f hsupp hts => by
      rw [hF_bdy α f hsupp hts]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ)
      · rw [hF_eq α (hts_sub ⟨x, hts hx, rfl⟩)]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hfx, mul_zero, mul_zero]⟩

theorem freeDirac_fourPoint_extension_of_invDomain
    (Ω : Set (Fin 6 → ℂ))
    (hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (hΩ_cut : Ω ⊆ invariantCutDomain4)
    (hΩ_perm : ∀ π : Equiv.Perm (Fin 4), ∀ W ∈ Ω, permInv4 π W ∈ Ω)
    (hΩ_det : ∀ W ∈ Ω, W ∉ invariantPermutedTube4 → gramDet4 W ≠ 0)
    (hΩ_rs : realSpacelikeInv4 ⊆ Ω)
    {m : ℝ} (hm : 0 < m) :
    let Ω_cfg := invariantMap4 ⁻¹' Ω
    (∀ β : Fin 4 → Fin 2 ⊕ Fin 2,
      AnalyticOnNhd ℂ (freeDiracCutExt m hm 4 β) Ω_cfg ∧
      Set.EqOn (freeDiracCutExt m hm 4 β)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) 4 β)
        (permutedExtendedTube 4) ∧
      (∀ z ∈ forward_tube_n 4,
        freeDiracCutExt m hm 4 β z = (freeDiracTubeExtension m hm).H 4 β z) ∧
      (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G Ω_cfg →
        Set.EqOn G
          (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
            (freeDiracTubeExtension m hm) 4 β)
          (permutedExtendedTube 4) →
        Set.EqOn G (freeDiracCutExt m hm 4 β) Ω_cfg)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ Ω_cfg,
      freeDiracCutExt m hm 4 α (spinorPhi g • z) =
        ∑ β : Fin 4 → Fin 2 ⊕ Fin 2, (∏ i : Fin 4, diracRep.σ g (α i) (β i)) *
          freeDiracCutExt m hm 4 β z) ∧
    (∀ (c : Fin 4 → ℂ) (β : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ Ω_cfg,
      freeDiracCutExt m hm 4 β (fun i => z i + c) = freeDiracCutExt m hm 4 β z) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (β : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ Ω_cfg,
      freeDiracCutExt m hm 4 (β ∘ π) (z ∘ π) =
        (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm 4 β z) ∧
    (∀ (α : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ Ω_cfg,
      freeDiracCutExt m hm 4 α (-(z ∘ Fin.rev)) =
        (-1 : ℂ) ^ 6 * ∑ β : Fin 4 → Fin 2 ⊕ Fin 2,
          (∏ i : Fin 4, diracRep.σ (-1, 1) (α i) (β i)) *
            freeDiracCutExt m hm 4 (β ∘ Fin.rev) z) ∧
    (∀ (β : Fin 4 → Fin 2 ⊕ Fin 2) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      freeDiracW m hm 4 β f =
        ∫ x : Fin 4 → Fin 4 → ℝ, freeDiracCutExt m hm 4 β (coeReal 4 x) * f x) := by
  intro Ω_cfg
  have hperm : ExtendedTubePermLocalityAt 4 (-1)
      (spinor_H_ext diracRep (freeDiracW m hm) (freeDiracTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall (-1) _).mp (freeDirac_extendedTubePermLocality hm) 4
  obtain ⟨F, _, _, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct, _, _, _, hF_bdy, _⟩ :=
    wightman_fourPoint_spinor_extension_of_invDomain Ω hΩ_hol hΩ_cut hΩ_perm hΩ_det hΩ_rs
      diracRep (freeDiracW m hm) (Or.inr rfl) (freeDiracTubeExtension m hm)
      (freeDiracTubeCovariant hm) (freeDiracTubeTranslationInvariant hm) hperm
  have hsum := (freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.2.1 4
  obtain ⟨_, _, hpet_sub, hcfg_cut, hts_sub, hcfg_add, hcfg_lor, hcfg_perm⟩ :=
    fourPoint_configExtDomain_of_invDomain Ω hΩ_hol hΩ_cut hΩ_perm hΩ_rs
  have hF_eq : ∀ β : Fin 4 → Fin 2 ⊕ Fin 2,
      Set.EqOn (F β) (freeDiracCutExt m hm 4 β) Ω_cfg := fun β z hz =>
    (hF_uniq β (freeDiracCutExt m hm 4 β) ((hsum β).1.mono hcfg_cut).differentiableOn
      (hsum β).2 hz).symm
  refine ⟨fun β => ⟨(hsum β).1.mono hcfg_cut, (hsum β).2,
      fun z hz => by
        rw [← hF_eq β (hpet_sub (forward_tube_subset_permutedExtendedTube 4 hz))]
        exact hF_fwd β z hz,
      fun G hG_diff hG_eq z hz => (hF_uniq β G hG_diff hG_eq hz).trans (hF_eq β hz)⟩,
    fun g α z hz => by
      have hz' : spinorPhi g • z ∈ Ω_cfg := hcfg_lor (spinorPhi g) z hz
      rw [← hF_eq α hz', hF_lor g α z hz]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq β hz],
    fun c β z hz => by
      have hz' : (fun i => z i + c) ∈ Ω_cfg := hcfg_add c z hz
      rw [← hF_eq β hz', ← hF_eq β hz, hF_trans c β z hz],
    fun π β z hz => by
      have hz' : (z ∘ π) ∈ Ω_cfg := hcfg_perm π z hz
      rw [← hF_eq (β ∘ π) hz', ← hF_eq β hz, hF_perm π β z hz],
    fun α z hz => by
      let revPerm : Equiv.Perm (Fin 4) :=
        { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
      have hz_rev : z ∘ Fin.rev ∈ Ω_cfg := hcfg_perm revPerm z hz
      have hneg : -(z ∘ Fin.rev) = spinorPhi (-1, 1) • (z ∘ Fin.rev) :=
        (spinorPhi_neg_one_one_smul 4 (z ∘ Fin.rev)).symm
      have hneg_mem : -(z ∘ Fin.rev) ∈ Ω_cfg := by
        rw [hneg]
        exact hcfg_lor (spinorPhi (-1, 1)) (z ∘ Fin.rev) hz_rev
      rw [← hF_eq α hneg_mem, hF_pct α z hz]
      refine congrArg ((-1 : ℂ) ^ 6 * ·) ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      exact congrArg (fun v => (∏ i : Fin 4, diracRep.σ (-1, 1) (α i) (β i)) * v)
        (hF_eq (β ∘ Fin.rev) hz),
    fun β f hsupp hts => by
      rw [hF_bdy β f hsupp hts]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ)
      · rw [hF_eq β (hts_sub ⟨x, hts hx, rfl⟩)]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hfx, mul_zero, mul_zero]⟩

end

end QFT
