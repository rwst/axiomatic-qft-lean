import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.SubtupleInvariants

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p52_det_blockGram4 (z : Fin 4 → Fin 4 → ℂ) :
    (p52_blockGram4 z).det = gramDet4 (invariantMap4 z) * complexMinkowskiSq (hodgeVec4 z) := by
  rw [Matrix.det_succ_column (p52_blockGram4 z) 3, Fin.sum_univ_four]
  have h0 : p52_blockGram4 z 0 3 = 0 := rfl
  have h1 : p52_blockGram4 z 1 3 = 0 := rfl
  have h2 : p52_blockGram4 z 2 3 = 0 := rfl
  have h3 : p52_blockGram4 z 3 3 = complexMinkowskiSq (hodgeVec4 z) := rfl
  have hsub : (p52_blockGram4 z).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove =
      gramMatrix4 z := by
    ext a b
    rcases p52_fin3_cases a with rfl | rfl | rfl <;>
      rcases p52_fin3_cases b with rfl | rfl | rfl <;> rfl
  rw [h0, h1, h2, h3, hsub]
  simp only [mul_zero, zero_mul, zero_add]
  have hp : (-1 : ℂ) ^ (((3 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ)) = 1 := by norm_num
  rw [hp, one_mul, mul_comm, gramDet4_invariantMap4]

private lemma p52_complexMinkowskiSq_hodgeVec4_mul_eq_zero (z : Fin 4 → Fin 4 → ℂ) :
    complexMinkowskiSq (hodgeVec4 z) *
      (complexMinkowskiSq (hodgeVec4 z) + gramDet4 (invariantMap4 z)) = 0 := by
  have h1 : ((hodgeFrame4 z)ᵀ * minkowskiMetric * hodgeFrame4 z).det =
      gramDet4 (invariantMap4 z) * complexMinkowskiSq (hodgeVec4 z) := by
    rw [p52_hodgeFrame4_transpose_mul_eta_mul, p52_det_blockGram4]
  have h2 : ((hodgeFrame4 z)ᵀ * minkowskiMetric * hodgeFrame4 z).det =
      -(complexMinkowskiSq (hodgeVec4 z)) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, p52_det_minkowskiMetric,
      det_hodgeFrame4_eq_neg_sq]
    ring
  rw [h2] at h1
  linear_combination -h1

private lemma p52_hodgeVec4_ne_zero_of_gramDet4_ne_zero {z : Fin 4 → Fin 4 → ℂ}
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) : hodgeVec4 z ≠ 0 := by
  intro hn
  have hminor : ∀ μ : Fin 4, ((p52_hodgeMat4 z).submatrix μ.succAbove id).det = 0 := by
    intro μ
    have hμ : hodgeVec4 z μ = 0 := congrFun hn μ
    dsimp [hodgeVec4] at hμ
    have hs1 : minkowskiMetric μ μ ≠ 0 := p52_minkowskiMetric_ne_zero μ
    have hs2 : (-1 : ℂ) ^ (μ : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hμ).resolve_left (mul_ne_zero hs1 hs2)
  by_cases hdep : ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ ∑ a : Fin 3, c a • diffTuple4 z a = 0
  · rcases hdep with ⟨c, hc, hsum⟩
    exact hdet (gramDet4_eq_zero_of_linDep hc hsum)
  · have h_span : ∀ μ : Fin 4, ∃ c : Fin 3 → ℂ, p52_hodgeMat4 z *ᵥ c = Pi.single μ 1 := by
      intro μ
      obtain ⟨c, hc, hsub⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr (hminor μ)
      let v : Fin 4 → ℂ := p52_hodgeMat4 z *ᵥ c
      have hv_off : ∀ ν : Fin 3, v (μ.succAbove ν) = 0 := by
        intro ν
        have hν := congrFun hsub ν
        dsimp [v, Matrix.mulVec, dotProduct] at hν ⊢
        exact hν
      have hv_sum : ∑ a : Fin 3, c a • diffTuple4 z a = v := by
        ext k
        dsimp [v, p52_hodgeMat4, Matrix.mulVec, dotProduct]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hv_ne : v ≠ 0 := fun hv0 => hdep ⟨c, hc, hv_sum.trans hv0⟩
      have hv_mu : v μ ≠ 0 := by
        intro h0
        apply hv_ne
        ext k
        by_cases hk : k = μ
        · rw [hk]; exact h0
        · obtain ⟨ν, rfl⟩ := Fin.exists_succAbove_eq hk
          exact hv_off ν
      refine ⟨(v μ)⁻¹ • c, ?_⟩
      ext k
      have hmul : p52_hodgeMat4 z *ᵥ ((v μ)⁻¹ • c) = (v μ)⁻¹ • v := Matrix.mulVec_smul _ _ _
      rw [hmul, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = μ
      · subst hk
        simp [inv_mul_cancel₀ hv_mu]
      · obtain ⟨ν, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [hv_off ν, mul_zero]
        simp [Fin.succAbove_ne]
    choose col hcol using h_span
    let A' : Matrix (Fin 4) (Fin 4) ℂ :=
      fun μ j =>
        if j = 0 then p52_hodgeMat4 z μ 0
        else if j = 1 then p52_hodgeMat4 z μ 1
        else if j = 2 then p52_hodgeMat4 z μ 2
        else 0
    let C' : Matrix (Fin 4) (Fin 4) ℂ :=
      fun i k =>
        if i = 0 then col k 0
        else if i = 1 then col k 1
        else if i = 2 then col k 2
        else 0
    have hprod : A' * C' = 1 := by
      ext μ k
      dsimp [Matrix.mul_apply]
      rw [Fin.sum_univ_four]
      have hsum3 : (∑ x : Fin 3, p52_hodgeMat4 z μ x * col k x) = (p52_hodgeMat4 z *ᵥ col k) μ :=
        rfl
      have hLHS : A' μ 0 * C' 0 k + A' μ 1 * C' 1 k + A' μ 2 * C' 2 k + A' μ 3 * C' 3 k =
          ∑ x : Fin 3, p52_hodgeMat4 z μ x * col k x := by
        rw [Fin.sum_univ_three]
        dsimp [A', C']
        simp only [mul_zero, add_zero]
      rw [hLHS, hsum3, hcol k]
      simp [Matrix.one_apply, Pi.single_apply]
    have hdet1 : (A' * C').det = 1 := by rw [hprod, Matrix.det_one]
    have hdetA0 : A'.det = 0 := by
      rw [Matrix.det_succ_column A' 3]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hz : A' μ 3 = 0 := rfl
      rw [hz, mul_zero, zero_mul]
    rw [Matrix.det_mul, hdetA0, zero_mul] at hdet1
    exact zero_ne_one hdet1

theorem complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4 (z : Fin 4 → Fin 4 → ℂ) :
    complexMinkowskiSq (hodgeVec4 z) = -gramDet4 (invariantMap4 z) := by
  have hmul := p52_complexMinkowskiSq_hodgeVec4_mul_eq_zero z
  by_cases hdet : gramDet4 (invariantMap4 z) = 0
  · rw [hdet, add_zero, ← sq] at hmul
    rw [sq_eq_zero_iff.mp hmul, hdet, neg_zero]
  · have hs_ne : complexMinkowskiSq (hodgeVec4 z) ≠ 0 := by
      intro hs0
      have hB_det : (hodgeFrame4 z).det = 0 := by
        rw [det_hodgeFrame4_eq_neg_sq, hs0, neg_zero]
      obtain ⟨x, hx_ne, hBx⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hB_det
      have hG_prod : ((hodgeFrame4 z)ᵀ * minkowskiMetric * hodgeFrame4 z) *ᵥ x = 0 := by
        rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
      rw [p52_hodgeFrame4_transpose_mul_eta_mul] at hG_prod
      have hG_det : (gramMatrix4 z).det ≠ 0 := by
        rw [← gramDet4_invariantMap4]
        exact hdet
      let x₃ : Fin 3 → ℂ := fun a => x (Fin.castSucc a)
      have hG_mul : gramMatrix4 z *ᵥ x₃ = 0 := by
        ext a
        have ha := congrFun hG_prod (Fin.castSucc a)
        dsimp [Matrix.mulVec, dotProduct] at ha ⊢
        rw [Fin.sum_univ_four] at ha
        have ha0 : p52_blockGram4 z a.castSucc 0 = gramMatrix4 z a 0 := by
          rcases p52_fin3_cases a with rfl | rfl | rfl <;> rfl
        have ha1 : p52_blockGram4 z a.castSucc 1 = gramMatrix4 z a 1 := by
          rcases p52_fin3_cases a with rfl | rfl | rfl <;> rfl
        have ha2 : p52_blockGram4 z a.castSucc 2 = gramMatrix4 z a 2 := by
          rcases p52_fin3_cases a with rfl | rfl | rfl <;> rfl
        have ha3 : p52_blockGram4 z a.castSucc 3 = 0 := by
          rcases p52_fin3_cases a with rfl | rfl | rfl <;> rfl
        rw [ha0, ha1, ha2, ha3, zero_mul, add_zero] at ha
        rw [Fin.sum_univ_three]
        exact ha
      have hx₃_zero : x₃ = 0 := by
        by_contra hx₃_ne
        exact hG_det ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨x₃, hx₃_ne, hG_mul⟩)
      have hx3_ne : x 3 ≠ 0 := by
        intro hx3
        apply hx_ne
        ext i
        rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
        · exact congrFun hx₃_zero 0
        · exact congrFun hx₃_zero 1
        · exact congrFun hx₃_zero 2
        · exact hx3
      have hn_zero : hodgeVec4 z = 0 := by
        ext μ
        have hBμ := congrFun hBx μ
        dsimp [Matrix.mulVec, dotProduct] at hBμ
        rw [Fin.sum_univ_four] at hBμ
        have hx0 : x 0 = 0 := congrFun hx₃_zero 0
        have hx1 : x 1 = 0 := congrFun hx₃_zero 1
        have hx2 : x 2 = 0 := congrFun hx₃_zero 2
        have h3 : hodgeFrame4 z μ 3 = hodgeVec4 z μ := rfl
        rw [hx0, hx1, hx2, h3] at hBμ
        simp only [mul_zero, zero_add] at hBμ
        exact (mul_eq_zero.mp hBμ).resolve_right hx3_ne
      exact p52_hodgeVec4_ne_zero_of_gramDet4_ne_zero hdet hn_zero
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hs_ne)

lemma det_hodgeFrame4_eq_gramDet4 (z : Fin 4 → Fin 4 → ℂ) :
    (hodgeFrame4 z).det = gramDet4 (invariantMap4 z) := by
  rw [det_hodgeFrame4_eq_neg_sq, complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4, neg_neg]

theorem exists_poincare_eq_of_invariantMap4_eq_of_gramDet4_ne_zero
    {z w : Fin 4 → Fin 4 → ℂ} (h_eq : invariantMap4 z = invariantMap4 w)
    (hdet : gramDet4 (invariantMap4 z) ≠ 0) :
    ∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
      w = fun i => Λ • z i + c := by
  let Bz := hodgeFrame4 z
  let Bw := hodgeFrame4 w
  have hBz_det : Bz.det ≠ 0 := by
    dsimp [Bz]
    rw [det_hodgeFrame4_eq_gramDet4]
    exact hdet
  have hBw_det : Bw.det = Bz.det := by
    dsimp [Bw, Bz]
    rw [det_hodgeFrame4_eq_gramDet4, det_hodgeFrame4_eq_gramDet4, h_eq]
  have hBz_unit : IsUnit Bz.det := isUnit_iff_ne_zero.mpr hBz_det
  let BzInv : Matrix (Fin 4) (Fin 4) ℂ := Bz⁻¹
  have hBz_mul_inv : Bz * BzInv = 1 := Matrix.mul_nonsing_inv Bz hBz_unit
  have hBz_inv_mul : BzInv * Bz = 1 := Matrix.nonsing_inv_mul Bz hBz_unit
  let M : Matrix (Fin 4) (Fin 4) ℂ := Bw * BzInv
  have hM_det : M.det = 1 := by
    have hmul_det : M.det * Bz.det = Bz.det := by
      rw [← Matrix.det_mul]
      dsimp [M]
      rw [Matrix.mul_assoc, hBz_inv_mul, Matrix.mul_one, hBw_det]
    exact mul_right_cancel₀ hBz_det (hmul_det.trans (one_mul Bz.det).symm)
  have hB_bilin : Bwᵀ * minkowskiMetric * Bw = Bzᵀ * minkowskiMetric * Bz := by
    dsimp [Bw, Bz]
    rw [p52_hodgeFrame4_transpose_mul_eta_mul, p52_hodgeFrame4_transpose_mul_eta_mul]
    ext i j
    dsimp [p52_blockGram4]
    rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 z,
      ← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 w, h_eq]
    rw [complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4,
      complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4, h_eq]
  have hM_lor : Mᵀ * minkowskiMetric * M = minkowskiMetric := by
    calc
      (Bw * BzInv)ᵀ * minkowskiMetric * (Bw * BzInv)
          = BzInvᵀ * (Bwᵀ * minkowskiMetric * Bw) * BzInv := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = BzInvᵀ * (Bzᵀ * minkowskiMetric * Bz) * BzInv := by rw [hB_bilin]
      _ = (BzInvᵀ * Bzᵀ) * minkowskiMetric * (Bz * BzInv) := by simp only [Matrix.mul_assoc]
      _ = (Bz * BzInv)ᵀ * minkowskiMetric * (Bz * BzInv) := by rw [Matrix.transpose_mul]
      _ = minkowskiMetric := by rw [hBz_mul_inv, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
  let Λ : SpecialSpecialComplexLorentzGroup :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hM_det]; exact one_ne_zero),
      ⟨hM_lor, hM_det⟩⟩
  have hMBz : M * Bz = Bw := by
    dsimp [M]
    rw [Matrix.mul_assoc, hBz_inv_mul, Matrix.mul_one]
  have hdiff : ∀ a : Fin 3, Λ • diffTuple4 z a = diffTuple4 w a := by
    intro a
    ext μ
    have hcol : (M * Bz) μ (Fin.castSucc a) = Bw μ (Fin.castSucc a) :=
      congrFun (congrFun hMBz μ) (Fin.castSucc a)
    have hL : (Λ • diffTuple4 z a) μ = (M * Bz) μ (Fin.castSucc a) := by
      change (M *ᵥ diffTuple4 z a) μ = ∑ ν : Fin 4, M μ ν * Bz ν (Fin.castSucc a)
      dsimp [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hb : Bz ν (Fin.castSucc a) = diffTuple4 z a ν :=
        p52_hodgeFrameAug4_col_cast z (hodgeVec4 z) a ν
      rw [hb]
    have hR : Bw μ (Fin.castSucc a) = diffTuple4 w a μ :=
      p52_hodgeFrameAug4_col_cast w (hodgeVec4 w) a μ
    rw [hL, hcol, hR]
  let c : Fin 4 → ℂ := w 3 - Λ • z 3
  refine ⟨Λ, c, ?_⟩
  have hw2 : w 2 = Λ • z 2 + c := by
    have h2 := hdiff 2
    dsimp [diffTuple4] at h2
    rw [← p52_complexLorentz_smul_sub] at h2
    ext μ
    have h2μ := congrFun h2 μ
    change (Λ • z 2) μ - (Λ • z 3) μ = w 2 μ - w 3 μ at h2μ
    change w 2 μ = (Λ • z 2) μ + (w 3 μ - (Λ • z 3) μ)
    linear_combination -h2μ
  have hw1 : w 1 = Λ • z 1 + c := by
    have h1 := hdiff 1
    dsimp [diffTuple4] at h1
    rw [← p52_complexLorentz_smul_sub] at h1
    ext μ
    have h1μ := congrFun h1 μ
    have h2μ := congrFun hw2 μ
    change (Λ • z 1) μ - (Λ • z 2) μ = w 1 μ - w 2 μ at h1μ
    change w 2 μ = (Λ • z 2) μ + (w 3 μ - (Λ • z 3) μ) at h2μ
    change w 1 μ = (Λ • z 1) μ + (w 3 μ - (Λ • z 3) μ)
    linear_combination h2μ - h1μ
  have hw0 : w 0 = Λ • z 0 + c := by
    have h0 := hdiff 0
    dsimp [diffTuple4] at h0
    rw [← p52_complexLorentz_smul_sub] at h0
    ext μ
    have h0μ := congrFun h0 μ
    have h1μ := congrFun hw1 μ
    change (Λ • z 0) μ - (Λ • z 1) μ = w 0 μ - w 1 μ at h0μ
    change w 1 μ = (Λ • z 1) μ + (w 3 μ - (Λ • z 3) μ) at h1μ
    change w 0 μ = (Λ • z 0) μ + (w 3 μ - (Λ • z 3) μ)
    linear_combination h1μ - h0μ
  ext i μ
  rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
  · exact congrFun hw0 μ
  · exact congrFun hw1 μ
  · exact congrFun hw2 μ
  · dsimp [c]
    ring

def zDegPlanar4 : Fin 4 → Fin 4 → ℂ :=
  let d0 : Fin 4 → ℂ := ![-Complex.I, 0, 0, 0]
  let d1 : Fin 4 → ℂ := ![-Complex.I, 1, 0, 0]
  let d2 : Fin 4 → ℂ := ![-2 * Complex.I, 1, 0, 0]
  ![d0 + d1 + d2, d1 + d2, d2, 0]

def zDegNull4 : Fin 4 → Fin 4 → ℂ :=
  let d0 : Fin 4 → ℂ := ![-Complex.I, 0, 0, 0]
  let d1 : Fin 4 → ℂ := ![-Complex.I, 1, 0, 0]
  let d2 : Fin 4 → ℂ := ![-2 * Complex.I, 1, 1, Complex.I]
  ![d0 + d1 + d2, d1 + d2, d2, 0]

lemma zDegPlanar4_mem_forwardTube4 : zDegPlanar4 ∈ forward_tube_n 4 := by
  intro i hi
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp [zDegPlanar4]
    · rw [minkowskiInner_explicit]; simp [zDegPlanar4]
  · refine ⟨?_, ?_⟩
    · simp [zDegPlanar4]
    · rw [minkowskiInner_explicit]; simp [zDegPlanar4]
  · refine ⟨?_, ?_⟩
    · simp [zDegPlanar4]
    · rw [minkowskiInner_explicit]; simp [zDegPlanar4]

lemma zDegNull4_mem_forwardTube4 : zDegNull4 ∈ forward_tube_n 4 := by
  intro i hi
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp [zDegNull4]
    · rw [minkowskiInner_explicit]; simp [zDegNull4]
  · refine ⟨?_, ?_⟩
    · simp [zDegNull4]
    · rw [minkowskiInner_explicit]; simp [zDegNull4]
  · refine ⟨?_, ?_⟩
    · simp [zDegNull4]
    · rw [minkowskiInner_explicit]; simp [zDegNull4]; norm_num

lemma invariantMap4_zDegNull4_eq : invariantMap4 zDegNull4 = invariantMap4 zDegPlanar4 := by
  ext k
  rcases p52_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero, invariantMap4_apply_zero]
    simp [zDegNull4, zDegPlanar4]
  · rw [invariantMap4_apply_one, invariantMap4_apply_one]
    simp [zDegNull4, zDegPlanar4]
  · rw [invariantMap4_apply_two, invariantMap4_apply_two]
    repeat rw [complexMinkowskiSq_explicit]
    simp [zDegNull4, zDegPlanar4]
  · rw [invariantMap4_apply_three, invariantMap4_apply_three]
    simp [zDegNull4, zDegPlanar4]
  · rw [invariantMap4_apply_four, invariantMap4_apply_four]
    repeat rw [complexMinkowskiSq_explicit]
    simp [zDegNull4, zDegPlanar4]
  · rw [invariantMap4_apply_five, invariantMap4_apply_five]
    repeat rw [complexMinkowskiSq_explicit]
    simp [zDegNull4, zDegPlanar4]

lemma gramDet4_zDegPlanar4_eq_zero : gramDet4 (invariantMap4 zDegPlanar4) = 0 := by
  have hlin : ![1, 1, -1] ≠ (0 : Fin 3 → ℂ) := by
    intro h0
    have h := congrFun h0 0
    norm_num at h
  refine gramDet4_eq_zero_of_linDep hlin ?_
  rw [Fin.sum_univ_three]
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
  · simp [diffTuple4, zDegPlanar4]; ring
  · simp [diffTuple4, zDegPlanar4]
  · simp [diffTuple4, zDegPlanar4]
  · simp [diffTuple4, zDegPlanar4]

theorem not_poincare_equiv_zDegPlanar4_zDegNull4 :
    ¬ ∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
      zDegNull4 = fun i => Λ • zDegPlanar4 i + c := by
  rintro ⟨Λ, c, h_eq⟩
  have hlin : diffTuple4 zDegPlanar4 0 + diffTuple4 zDegPlanar4 1 -
      diffTuple4 zDegPlanar4 2 = 0 := by
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · simp [diffTuple4, zDegPlanar4]; ring
    · simp [diffTuple4, zDegPlanar4]
    · simp [diffTuple4, zDegPlanar4]
    · simp [diffTuple4, zDegPlanar4]
  have hdiff : ∀ a : Fin 3, diffTuple4 zDegNull4 a = Λ • diffTuple4 zDegPlanar4 a := by
    intro a
    rcases p52_fin3_cases a with rfl | rfl | rfl
    · have h0 := congrFun h_eq 0
      have h1 := congrFun h_eq 1
      change zDegNull4 0 = Λ • zDegPlanar4 0 + c at h0
      change zDegNull4 1 = Λ • zDegPlanar4 1 + c at h1
      change zDegNull4 0 - zDegNull4 1 = Λ • (zDegPlanar4 0 - zDegPlanar4 1)
      rw [h0, h1, ← p52_complexLorentz_smul_sub]
      ext μ; simp
    · have h1 := congrFun h_eq 1
      have h2 := congrFun h_eq 2
      change zDegNull4 1 = Λ • zDegPlanar4 1 + c at h1
      change zDegNull4 2 = Λ • zDegPlanar4 2 + c at h2
      change zDegNull4 1 - zDegNull4 2 = Λ • (zDegPlanar4 1 - zDegPlanar4 2)
      rw [h1, h2, ← p52_complexLorentz_smul_sub]
      ext μ; simp
    · have h2 := congrFun h_eq 2
      have h3 := congrFun h_eq 3
      change zDegNull4 2 = Λ • zDegPlanar4 2 + c at h2
      change zDegNull4 3 = Λ • zDegPlanar4 3 + c at h3
      change zDegNull4 2 - zDegNull4 3 = Λ • (zDegPlanar4 2 - zDegPlanar4 3)
      rw [h2, h3, ← p52_complexLorentz_smul_sub]
      ext μ; simp
  have hrel : diffTuple4 zDegNull4 0 + diffTuple4 zDegNull4 1 - diffTuple4 zDegNull4 2 = 0 := by
    rw [hdiff 0, hdiff 1, hdiff 2]
    change Λ.val.val *ᵥ diffTuple4 zDegPlanar4 0 + Λ.val.val *ᵥ diffTuple4 zDegPlanar4 1 -
        Λ.val.val *ᵥ diffTuple4 zDegPlanar4 2 = 0
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_sub, hlin, Matrix.mulVec_zero]
  have h2 := congrFun hrel 2
  simp [diffTuple4, zDegNull4] at h2

def invAlpha4 (W : Fin 6 → ℂ) : ℂ := cutSqrt (W 0)

def invBeta4 (W : Fin 6 → ℂ) : ℂ := gramMatrixOfInv4 W 0 1 / invAlpha4 W

def invGamma4 (W : Fin 6 → ℂ) : ℂ := gramMatrixOfInv4 W 0 2 / invAlpha4 W

def invDelta1 (W : Fin 6 → ℂ) : ℂ := invBeta4 W ^ 2 - W 1

def invSigma4 (W : Fin 6 → ℂ) : ℂ := invBeta4 W * invGamma4 W - gramMatrixOfInv4 W 1 2

def invDelta2 (W : Fin 6 → ℂ) : ℂ := invGamma4 W ^ 2 - W 2

private lemma p52_cutSqrt_neg_one : cutSqrt (-1) = -Complex.I := by
  dsimp [cutSqrt]
  rw [neg_neg, Complex.log_one, zero_div, Complex.exp_zero, mul_one]

lemma p52_invAlpha4_sq {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    invAlpha4 W ^ 2 = W 0 :=
  cutSqrt_sq hW0

lemma p52_invAlpha4_ne_zero {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    invAlpha4 W ≠ 0 :=
  cutSqrt_ne_zero hW0

lemma p52_invAlpha4_mul_invBeta4 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    invAlpha4 W * invBeta4 W = gramMatrixOfInv4 W 0 1 := by
  dsimp [invBeta4]
  exact mul_div_cancel₀ _ (p52_invAlpha4_ne_zero hW0)

lemma p52_invAlpha4_mul_invGamma4 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    invAlpha4 W * invGamma4 W = gramMatrixOfInv4 W 0 2 := by
  dsimp [invGamma4]
  exact mul_div_cancel₀ _ (p52_invAlpha4_ne_zero hW0)

lemma gramDet4_eq_mul_delta {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    gramDet4 W = W 0 * (invDelta1 W * invDelta2 W - invSigma4 W ^ 2) := by
  have hα_sq : invAlpha4 W ^ 2 = W 0 := p52_invAlpha4_sq hW0
  have h01 : invAlpha4 W * invBeta4 W = gramMatrixOfInv4 W 0 1 := p52_invAlpha4_mul_invBeta4 hW0
  have h02 : invAlpha4 W * invGamma4 W = gramMatrixOfInv4 W 0 2 := p52_invAlpha4_mul_invGamma4 hW0
  have hg10 : gramMatrixOfInv4 W 1 0 = gramMatrixOfInv4 W 0 1 :=
    congrFun (congrFun (gramMatrixOfInv4_transpose W) 0) 1
  have hg20 : gramMatrixOfInv4 W 2 0 = gramMatrixOfInv4 W 0 2 :=
    congrFun (congrFun (gramMatrixOfInv4_transpose W) 0) 2
  have hg21 : gramMatrixOfInv4 W 2 1 = gramMatrixOfInv4 W 1 2 :=
    congrFun (congrFun (gramMatrixOfInv4_transpose W) 1) 2
  have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
  have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
  dsimp [gramDet4]
  rw [Matrix.det_fin_three, hg00, hg11, hg22, hg10, hg20, hg21, ← h01, ← h02, ← hα_sq]
  dsimp [invDelta1, invDelta2, invSigma4]
  ring

private lemma p52_differentiableAt_gramMatrixOfInv4_entry (a b : Fin 3) (W : Fin 6 → ℂ) :
    DifferentiableAt ℂ (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X a b) W := by
  have hhalf : DifferentiableAt ℂ (fun _ : Fin 6 → ℂ => ((2 : ℂ)⁻¹)) W :=
    differentiableAt_const _
  have d : ∀ j : Fin 6, DifferentiableAt ℂ (fun X : Fin 6 → ℂ => X j) W :=
    fun j => differentiable_apply j W
  have hd01 : (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X 0 1) =
      fun X => (X 3 - X 0 - X 1) * (2 : ℂ)⁻¹ := by
    ext X; change (X 3 - X 0 - X 1) / 2 = _; rw [div_eq_mul_inv]
  have hd12 : (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X 1 2) =
      fun X => (X 4 - X 1 - X 2) * (2 : ℂ)⁻¹ := by
    ext X; change (X 4 - X 1 - X 2) / 2 = _; rw [div_eq_mul_inv]
  have hd02 : (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X 0 2) =
      fun X => (X 5 - X 3 - X 4 + X 1) * (2 : ℂ)⁻¹ := by
    ext X; change (X 5 - X 3 - X 4 + X 1) / 2 = _; rw [div_eq_mul_inv]
  rcases p52_fin3_cases a with rfl | rfl | rfl <;>
    rcases p52_fin3_cases b with rfl | rfl | rfl
  · exact d 0
  · rw [hd01]; exact (((d 3).sub (d 0)).sub (d 1)).mul hhalf
  · rw [hd02]; exact ((((d 5).sub (d 3)).sub (d 4)).add (d 1)).mul hhalf
  · have hd10 : (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X 1 0) =
        fun X => (X 3 - X 0 - X 1) * (2 : ℂ)⁻¹ := by
      ext X; change (X 3 - X 0 - X 1) / 2 = _; rw [div_eq_mul_inv]
    rw [hd10]; exact (((d 3).sub (d 0)).sub (d 1)).mul hhalf
  · exact d 1
  · rw [hd12]; exact (((d 4).sub (d 1)).sub (d 2)).mul hhalf
  · have hd20 : (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X 2 0) =
        fun X => (X 5 - X 3 - X 4 + X 1) * (2 : ℂ)⁻¹ := by
      ext X; change (X 5 - X 3 - X 4 + X 1) / 2 = _; rw [div_eq_mul_inv]
    rw [hd20]; exact ((((d 5).sub (d 3)).sub (d 4)).add (d 1)).mul hhalf
  · have hd21 : (fun X : Fin 6 → ℂ => gramMatrixOfInv4 X 2 1) =
        fun X => (X 4 - X 1 - X 2) * (2 : ℂ)⁻¹ := by
      ext X; change (X 4 - X 1 - X 2) / 2 = _; rw [div_eq_mul_inv]
    rw [hd21]; exact (((d 4).sub (d 1)).sub (d 2)).mul hhalf
  · exact d 2

private lemma p52_differentiableAt_invAlpha4 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ invAlpha4 W :=
  (differentiableAt_cutSqrt hW0).comp W (differentiable_apply 0 W)

private lemma p52_differentiableAt_invBeta4 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ invBeta4 W := by
  have heq : invBeta4 = fun X => gramMatrixOfInv4 X 0 1 * (invAlpha4 X)⁻¹ := by
    ext X
    dsimp [invBeta4]
    rw [div_eq_mul_inv]
  rw [heq]
  exact (p52_differentiableAt_gramMatrixOfInv4_entry 0 1 W).mul
    ((p52_differentiableAt_invAlpha4 hW0).inv (p52_invAlpha4_ne_zero hW0))

private lemma p52_differentiableAt_invGamma4 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ invGamma4 W := by
  have heq : invGamma4 = fun X => gramMatrixOfInv4 X 0 2 * (invAlpha4 X)⁻¹ := by
    ext X
    dsimp [invGamma4]
    rw [div_eq_mul_inv]
  rw [heq]
  exact (p52_differentiableAt_gramMatrixOfInv4_entry 0 2 W).mul
    ((p52_differentiableAt_invAlpha4 hW0).inv (p52_invAlpha4_ne_zero hW0))

private lemma p52_differentiableAt_invDelta1 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ invDelta1 W :=
  ((p52_differentiableAt_invBeta4 hW0).pow 2).sub (differentiable_apply 1 W)

private lemma p52_differentiableAt_invSigma4 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ invSigma4 W :=
  ((p52_differentiableAt_invBeta4 hW0).mul (p52_differentiableAt_invGamma4 hW0)).sub
    (p52_differentiableAt_gramMatrixOfInv4_entry 1 2 W)

private lemma p52_differentiableAt_invDelta2 {W : Fin 6 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ invDelta2 W :=
  ((p52_differentiableAt_invGamma4 hW0).pow 2).sub (differentiable_apply 2 W)

def p52_diffsToCfg (d0 d1 d2 : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![d0 + d1 + d2, d1 + d2, d2, 0]

private lemma p52_invariantMap4_diffsToCfg_eq {W : Fin 6 → ℂ} {d0 d1 d2 : Fin 4 → ℂ}
    (h00 : complexMinkowskiSq d0 = gramMatrixOfInv4 W 0 0)
    (h11 : complexMinkowskiSq d1 = gramMatrixOfInv4 W 1 1)
    (h22 : complexMinkowskiSq d2 = gramMatrixOfInv4 W 2 2)
    (h01 : complexMinkowskiBilin d0 d1 = gramMatrixOfInv4 W 0 1)
    (h12 : complexMinkowskiBilin d1 d2 = gramMatrixOfInv4 W 1 2)
    (h02 : complexMinkowskiBilin d0 d2 = gramMatrixOfInv4 W 0 2) :
    invariantMap4 (p52_diffsToCfg d0 d1 d2) = W := by
  have h10 : complexMinkowskiBilin d1 d0 = complexMinkowskiBilin d0 d1 :=
    p52_complexMinkowskiBilin_comm d1 d0
  have h21 : complexMinkowskiBilin d2 d1 = complexMinkowskiBilin d1 d2 :=
    p52_complexMinkowskiBilin_comm d2 d1
  have h20 : complexMinkowskiBilin d2 d0 = complexMinkowskiBilin d0 d2 :=
    p52_complexMinkowskiBilin_comm d2 d0
  have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
  have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
  have hg01 : gramMatrixOfInv4 W 0 1 = (W 3 - W 0 - W 1) / 2 := rfl
  have hg12 : gramMatrixOfInv4 W 1 2 = (W 4 - W 1 - W 2) / 2 := rfl
  have hg02 : gramMatrixOfInv4 W 0 2 = (W 5 - W 3 - W 4 + W 1) / 2 := rfl
  have h012 : complexMinkowskiSq (d0 + d1) = W 3 := by
    repeat rw [complexMinkowskiSq_explicit]
    have e00 := h00
    have e11 := h11
    have e01 := h01
    repeat rw [complexMinkowskiSq_explicit] at e00 e11
    rw [p52_complexMinkowskiBilin_explicit] at e01
    rw [hg00] at e00
    rw [hg11] at e11
    rw [hg01] at e01
    simp only [Pi.add_apply]
    linear_combination e00 + e11 + 2 * e01
  have h123 : complexMinkowskiSq (d1 + d2) = W 4 := by
    repeat rw [complexMinkowskiSq_explicit]
    have e11 := h11
    have e22 := h22
    have e12 := h12
    repeat rw [complexMinkowskiSq_explicit] at e11 e22
    rw [p52_complexMinkowskiBilin_explicit] at e12
    rw [hg11] at e11
    rw [hg22] at e22
    rw [hg12] at e12
    simp only [Pi.add_apply]
    linear_combination e11 + e22 + 2 * e12
  have h03 : complexMinkowskiSq (d0 + d1 + d2) = W 5 := by
    repeat rw [complexMinkowskiSq_explicit]
    have e00 := h00
    have e11 := h11
    have e22 := h22
    have e01 := h01
    have e12 := h12
    have e02 := h02
    repeat rw [complexMinkowskiSq_explicit] at e00 e11 e22
    rw [p52_complexMinkowskiBilin_explicit] at e01 e12 e02
    rw [hg00] at e00
    rw [hg11] at e11
    rw [hg22] at e22
    rw [hg01] at e01
    rw [hg12] at e12
    rw [hg02] at e02
    simp only [Pi.add_apply]
    linear_combination e00 + e11 + e22 + 2 * e01 + 2 * e12 + 2 * e02
  ext k
  rcases p52_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero]
    have hs : p52_diffsToCfg d0 d1 d2 0 - p52_diffsToCfg d0 d1 d2 1 = d0 := by
      ext μ; simp [p52_diffsToCfg]
    rw [hs]; exact h00
  · rw [invariantMap4_apply_one]
    have hs : p52_diffsToCfg d0 d1 d2 1 - p52_diffsToCfg d0 d1 d2 2 = d1 := by
      ext μ; simp [p52_diffsToCfg]
    rw [hs]; exact h11
  · rw [invariantMap4_apply_two]
    have hs : p52_diffsToCfg d0 d1 d2 2 - p52_diffsToCfg d0 d1 d2 3 = d2 := by
      ext μ; simp [p52_diffsToCfg]
    rw [hs]; exact h22
  · rw [invariantMap4_apply_three]
    have hs : p52_diffsToCfg d0 d1 d2 0 - p52_diffsToCfg d0 d1 d2 2 = d0 + d1 := by
      ext μ; simp [p52_diffsToCfg]
    rw [hs, h012]
  · rw [invariantMap4_apply_four]
    have hs : p52_diffsToCfg d0 d1 d2 1 - p52_diffsToCfg d0 d1 d2 3 = d1 + d2 := by
      ext μ; simp [p52_diffsToCfg]
    rw [hs, h123]
  · rw [invariantMap4_apply_five]
    have hs : p52_diffsToCfg d0 d1 d2 0 - p52_diffsToCfg d0 d1 d2 3 = d0 + d1 + d2 := by
      ext μ; simp [p52_diffsToCfg]
    rw [hs, h03]

private def p52_localSqrt (u₀ r₀ u : ℂ) : ℂ :=
  r₀ * (cutSqrt (-(u₀⁻¹) * u) / (-Complex.I))

private lemma p52_localSqrt_sq {u₀ r₀ u : ℂ} (hu₀ : u₀ ≠ 0) (hr₀ : r₀ ^ 2 = u₀)
    (hcut : -(u₀⁻¹) * u ∉ nonnegRealRay) : p52_localSqrt u₀ r₀ u ^ 2 = u := by
  dsimp [p52_localSqrt]
  have hcsq : cutSqrt (-(u₀⁻¹) * u) ^ 2 = -(u₀⁻¹) * u := cutSqrt_sq hcut
  have hI2 : (-Complex.I) ^ 2 = -1 := by
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  calc
    (r₀ * (cutSqrt (-(u₀⁻¹) * u) / (-Complex.I))) ^ 2
        = r₀ ^ 2 * (cutSqrt (-(u₀⁻¹) * u) ^ 2 / (-Complex.I) ^ 2) := by ring
    _ = u₀ * ((-(u₀⁻¹) * u) / (-1)) := by rw [hr₀, hcsq, hI2]
    _ = (u₀ * u₀⁻¹) * u := by ring
    _ = u := by rw [mul_inv_cancel₀ hu₀, one_mul]

private lemma p52_localSqrt_ne_zero {u₀ r₀ u : ℂ} (hu₀ : u₀ ≠ 0) (hr₀ : r₀ ^ 2 = u₀)
    (hcut : -(u₀⁻¹) * u ∉ nonnegRealRay) : p52_localSqrt u₀ r₀ u ≠ 0 := by
  intro h0
  have hsq : p52_localSqrt u₀ r₀ u ^ 2 = 0 := by rw [h0]; ring
  rw [p52_localSqrt_sq hu₀ hr₀ hcut] at hsq
  apply hcut
  rw [hsq, mul_zero]
  exact ⟨rfl, le_rfl⟩

private lemma p52_differentiableAt_localSqrt {u₀ r₀ u : ℂ}
    (hcut : -(u₀⁻¹) * u ∉ nonnegRealRay) :
    DifferentiableAt ℂ (p52_localSqrt u₀ r₀) u := by
  have hc : DifferentiableAt ℂ (fun x : ℂ => cutSqrt (-(u₀⁻¹) * x)) u :=
    (differentiableAt_cutSqrt hcut).comp u
      ((differentiableAt_const (-(u₀⁻¹))).mul differentiableAt_id)
  have hd : DifferentiableAt ℂ (fun x : ℂ => r₀ * (cutSqrt (-(u₀⁻¹) * x) * (-Complex.I)⁻¹)) u :=
    (differentiableAt_const r₀).mul (hc.mul (differentiableAt_const (-Complex.I)⁻¹))
  have heq : p52_localSqrt u₀ r₀ = fun x : ℂ => r₀ * (cutSqrt (-(u₀⁻¹) * x) * (-Complex.I)⁻¹) := by
    ext x
    dsimp [p52_localSqrt]
    rw [div_eq_mul_inv]
  rwa [heq]

private lemma p52_differentiableOn_diffsToCfg {V : Set (Fin 6 → ℂ)}
    {d0 d1 d2 : (Fin 6 → ℂ) → Fin 4 → ℂ}
    (hd0 : DifferentiableOn ℂ d0 V) (hd1 : DifferentiableOn ℂ d1 V)
    (hd2 : DifferentiableOn ℂ d2 V) :
    DifferentiableOn ℂ (fun W => p52_diffsToCfg (d0 W) (d1 W) (d2 W)) V := by
  intro W hW
  refine differentiableWithinAt_pi.mpr fun i => ?_
  rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
  · exact ((hd0 W hW).add (hd1 W hW)).add (hd2 W hW)
  · exact (hd1 W hW).add (hd2 W hW)
  · exact hd2 W hW
  · exact differentiableWithinAt_const 0

private lemma p52_isOpen_cut_inter {f : (Fin 6 → ℂ) → ℂ}
    (hf : ∀ W ∈ invariantCutDomain4, ContinuousAt f W) :
    IsOpen (invariantCutDomain4 ∩ { W | f W ∉ nonnegRealRay }) := by
  refine isOpen_iff_mem_nhds.mpr fun W hW => ?_
  exact Filter.inter_mem (isOpen_invariantCutDomain4.mem_nhds hW.1)
    ((hf W hW.1).preimage_mem_nhds (isOpen_compl_nonnegRealRay.mem_nhds hW.2))

private lemma p52_chart1_exists {W₀ : Fin 6 → ℂ} (hW₀ : W₀ ∈ invariantCutDomain4)
    (hΔ₁ : invDelta1 W₀ ≠ 0) :
    ∃ V : Set (Fin 6 → ℂ), IsOpen V ∧ W₀ ∈ V ∧ V ⊆ invariantCutDomain4 ∧
      ∃ s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ,
        DifferentiableOn ℂ s V ∧ ∀ W ∈ V, invariantMap4 (s W) = W := by
  let u₀ := invDelta1 W₀
  obtain ⟨r₀, hr₀⟩ := Geometry.complex_exists_sq u₀
  let V : Set (Fin 6 → ℂ) :=
    invariantCutDomain4 ∩ { W | -(u₀⁻¹) * invDelta1 W ∉ nonnegRealRay }
  have hV_open : IsOpen V := p52_isOpen_cut_inter fun W hW =>
    ((differentiableAt_const _).mul (p52_differentiableAt_invDelta1 (hW 0))).continuousAt
  have hW₀V : W₀ ∈ V := by
    refine ⟨hW₀, ?_⟩
    change -(u₀⁻¹) * u₀ ∉ nonnegRealRay
    rw [neg_mul, inv_mul_cancel₀ hΔ₁]
    intro ⟨_, hre⟩
    norm_num at hre
  let s₁ : (Fin 6 → ℂ) → ℂ := fun W => p52_localSqrt u₀ r₀ (invDelta1 W)
  let κ : (Fin 6 → ℂ) → ℂ := fun W => invDelta2 W - invSigma4 W ^ 2 / invDelta1 W
  let d0 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => ![invAlpha4 W, 0, 0, 0]
  let d1 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => ![invBeta4 W, s₁ W, 0, 0]
  let d2 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W =>
    ![invGamma4 W, invSigma4 W / s₁ W, (1 + κ W) / 2, (1 - κ W) / (2 * Complex.I)]
  let s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ := fun W => p52_diffsToCfg (d0 W) (d1 W) (d2 W)
  have hΔ₁_ne : ∀ W ∈ V, invDelta1 W ≠ 0 := fun W hW h0 => by
    apply hW.2
    rw [h0, mul_zero]
    exact ⟨rfl, le_rfl⟩
  have hs₁_sq : ∀ W ∈ V, s₁ W ^ 2 = invDelta1 W := fun W hW =>
    p52_localSqrt_sq hΔ₁ hr₀ hW.2
  have hs₁_ne : ∀ W ∈ V, s₁ W ≠ 0 := fun W hW =>
    p52_localSqrt_ne_zero hΔ₁ hr₀ hW.2
  have hs₁_diff : DifferentiableOn ℂ s₁ V := fun W hW =>
    ((p52_differentiableAt_localSqrt hW.2).comp W
      (p52_differentiableAt_invDelta1 (hW.1 0))).differentiableWithinAt
  have hκ_diff : DifferentiableOn ℂ κ V := by
    have heq : κ = fun W => invDelta2 W - invSigma4 W ^ 2 * (invDelta1 W)⁻¹ := by
      ext W
      dsimp [κ]
      rw [div_eq_mul_inv]
    rw [heq]
    exact fun W hW => ((p52_differentiableAt_invDelta2 (hW.1 0)).sub
      (((p52_differentiableAt_invSigma4 (hW.1 0)).pow 2).mul
        ((p52_differentiableAt_invDelta1 (hW.1 0)).inv (hΔ₁_ne W hW)))).differentiableWithinAt
  have hd0_diff : DifferentiableOn ℂ d0 V := fun W hW => by
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invAlpha4 (hW.1 0)).differentiableWithinAt
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
  have hd1_diff : DifferentiableOn ℂ d1 V := fun W hW => by
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invBeta4 (hW.1 0)).differentiableWithinAt
    · exact hs₁_diff W hW
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
  have hd2_diff : DifferentiableOn ℂ d2 V := fun W hW => by
    have h_div : (fun X => invSigma4 X / s₁ X) = fun X => invSigma4 X * (s₁ X)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    have h_c2 : (fun X => (1 + κ X) / 2) = fun X => (1 + κ X) * (2 : ℂ)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    have h_c3 : (fun X => (1 - κ X) / (2 * Complex.I)) =
        fun X => (1 - κ X) * (2 * Complex.I)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invGamma4 (hW.1 0)).differentiableWithinAt
    · change DifferentiableWithinAt ℂ (fun X => invSigma4 X / s₁ X) V W
      rw [h_div]
      exact (p52_differentiableAt_invSigma4 (hW.1 0)).differentiableWithinAt.mul
        ((hs₁_diff W hW).inv (hs₁_ne W hW))
    · change DifferentiableWithinAt ℂ (fun X => (1 + κ X) / 2) V W
      rw [h_c2]
      exact ((differentiableWithinAt_const (1 : ℂ)).add (hκ_diff W hW)).mul
        (differentiableWithinAt_const _)
    · change DifferentiableWithinAt ℂ (fun X => (1 - κ X) / (2 * Complex.I)) V W
      rw [h_c3]
      exact ((differentiableWithinAt_const (1 : ℂ)).sub (hκ_diff W hW)).mul
        (differentiableWithinAt_const _)
  refine ⟨V, hV_open, hW₀V, Set.inter_subset_left, s,
    p52_differentiableOn_diffsToCfg hd0_diff hd1_diff hd2_diff, fun W hW => ?_⟩
  have hW0 : W 0 ∉ nonnegRealRay := hW.1 0
  have hα_sq := p52_invAlpha4_sq hW0
  have h01 := p52_invAlpha4_mul_invBeta4 hW0
  have h02 := p52_invAlpha4_mul_invGamma4 hW0
  have hs1q := hs₁_sq W hW
  have hs1n := hs₁_ne W hW
  have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
  have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
  refine p52_invariantMap4_diffsToCfg_eq ?_ ?_ ?_ ?_ ?_ ?_
  · rw [complexMinkowskiSq_explicit]
    simp only [d0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hα_sq, hg00]; ring
  · rw [complexMinkowskiSq_explicit]
    simp only [d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hs1q, hg11]
    dsimp [invDelta1]
    ring
  · rw [complexMinkowskiSq_explicit]
    simp only [d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hid : ((1 + κ W) / 2) ^ 2 + ((1 - κ W) / (2 * Complex.I)) ^ 2 = κ W := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    have hsq_term : (invSigma4 W / s₁ W) ^ 2 = invSigma4 W ^ 2 / invDelta1 W := by
      rw [div_pow, hs1q]
    calc
      invGamma4 W ^ 2 - (invSigma4 W / s₁ W) ^ 2 -
          ((1 + κ W) / 2) ^ 2 - ((1 - κ W) / (2 * Complex.I)) ^ 2
          = invGamma4 W ^ 2 - invSigma4 W ^ 2 / invDelta1 W - κ W := by
            rw [hsq_term]
            linear_combination -hid
      _ = gramMatrixOfInv4 W 2 2 := by
            rw [hg22]
            dsimp [κ, invDelta2]
            ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d0, d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h01]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d1, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hss : s₁ W * (invSigma4 W / s₁ W) = invSigma4 W := mul_div_cancel₀ _ hs1n
    calc
      invBeta4 W * invGamma4 W - s₁ W * (invSigma4 W / s₁ W) -
          0 * ((1 + κ W) / 2) - 0 * ((1 - κ W) / (2 * Complex.I))
          = invBeta4 W * invGamma4 W - invSigma4 W := by rw [hss]; ring
      _ = gramMatrixOfInv4 W 1 2 := by dsimp [invSigma4]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d0, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h02]; ring

private lemma p52_chart2_exists {W₀ : Fin 6 → ℂ} (hW₀ : W₀ ∈ invariantCutDomain4)
    (hΔ₂ : invDelta2 W₀ ≠ 0) :
    ∃ V : Set (Fin 6 → ℂ), IsOpen V ∧ W₀ ∈ V ∧ V ⊆ invariantCutDomain4 ∧
      ∃ s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ,
        DifferentiableOn ℂ s V ∧ ∀ W ∈ V, invariantMap4 (s W) = W := by
  let u₀ := invDelta2 W₀
  obtain ⟨r₀, hr₀⟩ := Geometry.complex_exists_sq u₀
  let V : Set (Fin 6 → ℂ) :=
    invariantCutDomain4 ∩ { W | -(u₀⁻¹) * invDelta2 W ∉ nonnegRealRay }
  have hV_open : IsOpen V := p52_isOpen_cut_inter fun W hW =>
    ((differentiableAt_const _).mul (p52_differentiableAt_invDelta2 (hW 0))).continuousAt
  have hW₀V : W₀ ∈ V := by
    refine ⟨hW₀, ?_⟩
    change -(u₀⁻¹) * u₀ ∉ nonnegRealRay
    rw [neg_mul, inv_mul_cancel₀ hΔ₂]
    intro ⟨_, hre⟩
    norm_num at hre
  let s₂ : (Fin 6 → ℂ) → ℂ := fun W => p52_localSqrt u₀ r₀ (invDelta2 W)
  let κ : (Fin 6 → ℂ) → ℂ := fun W => invDelta1 W - invSigma4 W ^ 2 / invDelta2 W
  let d0 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => ![invAlpha4 W, 0, 0, 0]
  let d1 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W =>
    ![invBeta4 W, invSigma4 W / s₂ W, (1 + κ W) / 2, (1 - κ W) / (2 * Complex.I)]
  let d2 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => ![invGamma4 W, s₂ W, 0, 0]
  let s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ := fun W => p52_diffsToCfg (d0 W) (d1 W) (d2 W)
  have hΔ₂_ne : ∀ W ∈ V, invDelta2 W ≠ 0 := fun W hW h0 => by
    apply hW.2
    rw [h0, mul_zero]
    exact ⟨rfl, le_rfl⟩
  have hs₂_sq : ∀ W ∈ V, s₂ W ^ 2 = invDelta2 W := fun W hW =>
    p52_localSqrt_sq hΔ₂ hr₀ hW.2
  have hs₂_ne : ∀ W ∈ V, s₂ W ≠ 0 := fun W hW =>
    p52_localSqrt_ne_zero hΔ₂ hr₀ hW.2
  have hs₂_diff : DifferentiableOn ℂ s₂ V := fun W hW =>
    ((p52_differentiableAt_localSqrt hW.2).comp W
      (p52_differentiableAt_invDelta2 (hW.1 0))).differentiableWithinAt
  have hκ_diff : DifferentiableOn ℂ κ V := by
    have heq : κ = fun W => invDelta1 W - invSigma4 W ^ 2 * (invDelta2 W)⁻¹ := by
      ext W
      dsimp [κ]
      rw [div_eq_mul_inv]
    rw [heq]
    exact fun W hW => ((p52_differentiableAt_invDelta1 (hW.1 0)).sub
      (((p52_differentiableAt_invSigma4 (hW.1 0)).pow 2).mul
        ((p52_differentiableAt_invDelta2 (hW.1 0)).inv (hΔ₂_ne W hW)))).differentiableWithinAt
  have hd0_diff : DifferentiableOn ℂ d0 V := fun W hW => by
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invAlpha4 (hW.1 0)).differentiableWithinAt
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
  have hd1_diff : DifferentiableOn ℂ d1 V := fun W hW => by
    have h_div : (fun X => invSigma4 X / s₂ X) = fun X => invSigma4 X * (s₂ X)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    have h_c2 : (fun X => (1 + κ X) / 2) = fun X => (1 + κ X) * (2 : ℂ)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    have h_c3 : (fun X => (1 - κ X) / (2 * Complex.I)) =
        fun X => (1 - κ X) * (2 * Complex.I)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invBeta4 (hW.1 0)).differentiableWithinAt
    · change DifferentiableWithinAt ℂ (fun X => invSigma4 X / s₂ X) V W
      rw [h_div]
      exact (p52_differentiableAt_invSigma4 (hW.1 0)).differentiableWithinAt.mul
        ((hs₂_diff W hW).inv (hs₂_ne W hW))
    · change DifferentiableWithinAt ℂ (fun X => (1 + κ X) / 2) V W
      rw [h_c2]
      exact ((differentiableWithinAt_const (1 : ℂ)).add (hκ_diff W hW)).mul
        (differentiableWithinAt_const _)
    · change DifferentiableWithinAt ℂ (fun X => (1 - κ X) / (2 * Complex.I)) V W
      rw [h_c3]
      exact ((differentiableWithinAt_const (1 : ℂ)).sub (hκ_diff W hW)).mul
        (differentiableWithinAt_const _)
  have hd2_diff : DifferentiableOn ℂ d2 V := fun W hW => by
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invGamma4 (hW.1 0)).differentiableWithinAt
    · exact hs₂_diff W hW
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
  refine ⟨V, hV_open, hW₀V, Set.inter_subset_left, s,
    p52_differentiableOn_diffsToCfg hd0_diff hd1_diff hd2_diff, fun W hW => ?_⟩
  have hW0 : W 0 ∉ nonnegRealRay := hW.1 0
  have hα_sq := p52_invAlpha4_sq hW0
  have h01 := p52_invAlpha4_mul_invBeta4 hW0
  have h02 := p52_invAlpha4_mul_invGamma4 hW0
  have hs2q := hs₂_sq W hW
  have hs2n := hs₂_ne W hW
  have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
  have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
  refine p52_invariantMap4_diffsToCfg_eq ?_ ?_ ?_ ?_ ?_ ?_
  · rw [complexMinkowskiSq_explicit]
    simp only [d0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hα_sq, hg00]; ring
  · rw [complexMinkowskiSq_explicit]
    simp only [d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hid : ((1 + κ W) / 2) ^ 2 + ((1 - κ W) / (2 * Complex.I)) ^ 2 = κ W := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    have hsq_term : (invSigma4 W / s₂ W) ^ 2 = invSigma4 W ^ 2 / invDelta2 W := by
      rw [div_pow, hs2q]
    calc
      invBeta4 W ^ 2 - (invSigma4 W / s₂ W) ^ 2 -
          ((1 + κ W) / 2) ^ 2 - ((1 - κ W) / (2 * Complex.I)) ^ 2
          = invBeta4 W ^ 2 - invSigma4 W ^ 2 / invDelta2 W - κ W := by
            rw [hsq_term]
            linear_combination -hid
      _ = gramMatrixOfInv4 W 1 1 := by
            rw [hg11]
            dsimp [κ, invDelta1]
            ring
  · rw [complexMinkowskiSq_explicit]
    simp only [d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hs2q, hg22]
    dsimp [invDelta2]
    ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d0, d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h01]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d1, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hss : (invSigma4 W / s₂ W) * s₂ W = invSigma4 W := div_mul_cancel₀ _ hs2n
    calc
      invBeta4 W * invGamma4 W - (invSigma4 W / s₂ W) * s₂ W -
          ((1 + κ W) / 2) * 0 - ((1 - κ W) / (2 * Complex.I)) * 0
          = invBeta4 W * invGamma4 W - invSigma4 W := by rw [hss]; ring
      _ = gramMatrixOfInv4 W 1 2 := by dsimp [invSigma4]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d0, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h02]; ring

private lemma p52_chart3_exists {W₀ : Fin 6 → ℂ} (hW₀ : W₀ ∈ invariantCutDomain4)
    (hΔ₁₂ : invDelta1 W₀ + 2 * invSigma4 W₀ + invDelta2 W₀ ≠ 0) :
    ∃ V : Set (Fin 6 → ℂ), IsOpen V ∧ W₀ ∈ V ∧ V ⊆ invariantCutDomain4 ∧
      ∃ s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ,
        DifferentiableOn ℂ s V ∧ ∀ W ∈ V, invariantMap4 (s W) = W := by
  let Δ₁₂ : (Fin 6 → ℂ) → ℂ := fun W => invDelta1 W + 2 * invSigma4 W + invDelta2 W
  let σ₁₂ : (Fin 6 → ℂ) → ℂ := fun W => invSigma4 W + invDelta2 W
  let u₀ := Δ₁₂ W₀
  obtain ⟨r₀, hr₀⟩ := Geometry.complex_exists_sq u₀
  let V : Set (Fin 6 → ℂ) :=
    invariantCutDomain4 ∩ { W | -(u₀⁻¹) * Δ₁₂ W ∉ nonnegRealRay }
  have hΔ₁₂_diff : ∀ {W : Fin 6 → ℂ}, W 0 ∉ nonnegRealRay → DifferentiableAt ℂ Δ₁₂ W :=
    fun hW0 =>
      ((p52_differentiableAt_invDelta1 hW0).add
        ((differentiableAt_const 2).mul (p52_differentiableAt_invSigma4 hW0))).add
        (p52_differentiableAt_invDelta2 hW0)
  have hσ₁₂_diff : ∀ {W : Fin 6 → ℂ}, W 0 ∉ nonnegRealRay → DifferentiableAt ℂ σ₁₂ W :=
    fun hW0 => (p52_differentiableAt_invSigma4 hW0).add (p52_differentiableAt_invDelta2 hW0)
  have hV_open : IsOpen V := p52_isOpen_cut_inter fun W hW =>
    ((differentiableAt_const _).mul (hΔ₁₂_diff (hW 0))).continuousAt
  have hW₀V : W₀ ∈ V := by
    refine ⟨hW₀, ?_⟩
    change -(u₀⁻¹) * u₀ ∉ nonnegRealRay
    rw [neg_mul, inv_mul_cancel₀ hΔ₁₂]
    intro ⟨_, hre⟩
    norm_num at hre
  let s₁₂ : (Fin 6 → ℂ) → ℂ := fun W => p52_localSqrt u₀ r₀ (Δ₁₂ W)
  let κ : (Fin 6 → ℂ) → ℂ := fun W => invDelta2 W - σ₁₂ W ^ 2 / Δ₁₂ W
  let d0 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => ![invAlpha4 W, 0, 0, 0]
  let d12 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => ![invBeta4 W + invGamma4 W, s₁₂ W, 0, 0]
  let d2 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W =>
    ![invGamma4 W, σ₁₂ W / s₁₂ W, (1 + κ W) / 2, (1 - κ W) / (2 * Complex.I)]
  let d1 : (Fin 6 → ℂ) → Fin 4 → ℂ := fun W => d12 W - d2 W
  let s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ := fun W => p52_diffsToCfg (d0 W) (d1 W) (d2 W)
  have hΔ_ne : ∀ W ∈ V, Δ₁₂ W ≠ 0 := fun W hW h0 => by
    apply hW.2
    rw [h0, mul_zero]
    exact ⟨rfl, le_rfl⟩
  have hs_sq : ∀ W ∈ V, s₁₂ W ^ 2 = Δ₁₂ W := fun W hW =>
    p52_localSqrt_sq hΔ₁₂ hr₀ hW.2
  have hs_ne : ∀ W ∈ V, s₁₂ W ≠ 0 := fun W hW =>
    p52_localSqrt_ne_zero hΔ₁₂ hr₀ hW.2
  have hs_diff : DifferentiableOn ℂ s₁₂ V := fun W hW =>
    ((p52_differentiableAt_localSqrt hW.2).comp W
      (hΔ₁₂_diff (hW.1 0))).differentiableWithinAt
  have hκ_diff : DifferentiableOn ℂ κ V := by
    have heq : κ = fun W => invDelta2 W - σ₁₂ W ^ 2 * (Δ₁₂ W)⁻¹ := by
      ext W
      dsimp [κ]
      rw [div_eq_mul_inv]
    rw [heq]
    exact fun W hW => ((p52_differentiableAt_invDelta2 (hW.1 0)).sub
      (((hσ₁₂_diff (hW.1 0)).pow 2).mul
        ((hΔ₁₂_diff (hW.1 0)).inv (hΔ_ne W hW)))).differentiableWithinAt
  have hd0_diff : DifferentiableOn ℂ d0 V := fun W hW => by
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invAlpha4 (hW.1 0)).differentiableWithinAt
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
  have hd12_diff : DifferentiableOn ℂ d12 V := fun W hW => by
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact ((p52_differentiableAt_invBeta4 (hW.1 0)).add
        (p52_differentiableAt_invGamma4 (hW.1 0))).differentiableWithinAt
    · exact hs_diff W hW
    · exact differentiableWithinAt_const 0
    · exact differentiableWithinAt_const 0
  have hd2_diff : DifferentiableOn ℂ d2 V := fun W hW => by
    have h_div : (fun X => σ₁₂ X / s₁₂ X) = fun X => σ₁₂ X * (s₁₂ X)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    have h_c2 : (fun X => (1 + κ X) / 2) = fun X => (1 + κ X) * (2 : ℂ)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    have h_c3 : (fun X => (1 - κ X) / (2 * Complex.I)) =
        fun X => (1 - κ X) * (2 * Complex.I)⁻¹ := by
      ext X; rw [div_eq_mul_inv]
    refine differentiableWithinAt_pi.mpr fun μ => ?_
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (p52_differentiableAt_invGamma4 (hW.1 0)).differentiableWithinAt
    · change DifferentiableWithinAt ℂ (fun X => σ₁₂ X / s₁₂ X) V W
      rw [h_div]
      exact (hσ₁₂_diff (hW.1 0)).differentiableWithinAt.mul ((hs_diff W hW).inv (hs_ne W hW))
    · change DifferentiableWithinAt ℂ (fun X => (1 + κ X) / 2) V W
      rw [h_c2]
      exact ((differentiableWithinAt_const (1 : ℂ)).add (hκ_diff W hW)).mul
        (differentiableWithinAt_const _)
    · change DifferentiableWithinAt ℂ (fun X => (1 - κ X) / (2 * Complex.I)) V W
      rw [h_c3]
      exact ((differentiableWithinAt_const (1 : ℂ)).sub (hκ_diff W hW)).mul
        (differentiableWithinAt_const _)
  have hd1_diff : DifferentiableOn ℂ d1 V := fun W hW =>
    (hd12_diff W hW).sub (hd2_diff W hW)
  refine ⟨V, hV_open, hW₀V, Set.inter_subset_left, s,
    p52_differentiableOn_diffsToCfg hd0_diff hd1_diff hd2_diff, fun W hW => ?_⟩
  have hW0 : W 0 ∉ nonnegRealRay := hW.1 0
  have hα_sq := p52_invAlpha4_sq hW0
  have h01 := p52_invAlpha4_mul_invBeta4 hW0
  have h02 := p52_invAlpha4_mul_invGamma4 hW0
  have hssq := hs_sq W hW
  have hsn := hs_ne W hW
  have h_ss : s₁₂ W * (σ₁₂ W / s₁₂ W) = σ₁₂ W := mul_div_cancel₀ _ hsn
  have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
  have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
  have hg01 : gramMatrixOfInv4 W 0 1 = (W 3 - W 0 - W 1) / 2 := rfl
  have hg12 : gramMatrixOfInv4 W 1 2 = (W 4 - W 1 - W 2) / 2 := rfl
  have hg02 : gramMatrixOfInv4 W 0 2 = (W 5 - W 3 - W 4 + W 1) / 2 := rfl
  have hid : ((1 + κ W) / 2) ^ 2 + ((1 - κ W) / (2 * Complex.I)) ^ 2 = κ W := by
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hd2_sq : complexMinkowskiSq (d2 W) = gramMatrixOfInv4 W 2 2 := by
    rw [complexMinkowskiSq_explicit]
    simp only [d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq_term : (σ₁₂ W / s₁₂ W) ^ 2 = σ₁₂ W ^ 2 / Δ₁₂ W := by rw [div_pow, hssq]
    calc
      invGamma4 W ^ 2 - (σ₁₂ W / s₁₂ W) ^ 2 -
          ((1 + κ W) / 2) ^ 2 - ((1 - κ W) / (2 * Complex.I)) ^ 2
          = invGamma4 W ^ 2 - σ₁₂ W ^ 2 / Δ₁₂ W - κ W := by
            rw [hsq_term]
            linear_combination -hid
      _ = gramMatrixOfInv4 W 2 2 := by
            rw [hg22]
            dsimp [κ, invDelta2]
            ring
  have hd12_sq : complexMinkowskiSq (d12 W) =
      gramMatrixOfInv4 W 1 1 + 2 * gramMatrixOfInv4 W 1 2 + gramMatrixOfInv4 W 2 2 := by
    rw [complexMinkowskiSq_explicit]
    simp only [d12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hssq, hg11, hg12, hg22]
    dsimp [Δ₁₂, invDelta1, invSigma4, invDelta2]
    rw [hg12]
    ring
  have hd12_d2 : complexMinkowskiBilin (d12 W) (d2 W) =
      gramMatrixOfInv4 W 1 2 + gramMatrixOfInv4 W 2 2 := by
    rw [p52_complexMinkowskiBilin_explicit]
    simp only [d12, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      (invBeta4 W + invGamma4 W) * invGamma4 W - s₁₂ W * (σ₁₂ W / s₁₂ W) -
          0 * ((1 + κ W) / 2) - 0 * ((1 - κ W) / (2 * Complex.I))
          = (invBeta4 W + invGamma4 W) * invGamma4 W - σ₁₂ W := by rw [h_ss]; ring
      _ = gramMatrixOfInv4 W 1 2 + gramMatrixOfInv4 W 2 2 := by
            rw [hg22]
            dsimp [σ₁₂, invSigma4, invDelta2]
            ring
  refine p52_invariantMap4_diffsToCfg_eq ?_ ?_ hd2_sq ?_ ?_ ?_
  · rw [complexMinkowskiSq_explicit]
    simp only [d0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hα_sq, hg00]; ring
  · rw [complexMinkowskiSq_explicit]
    have e12s := hd12_sq
    have e22s := hd2_sq
    have e12d := hd12_d2
    rw [complexMinkowskiSq_explicit] at e12s e22s
    rw [p52_complexMinkowskiBilin_explicit] at e12d
    simp only [d1, Pi.sub_apply]
    linear_combination e12s - 2 * e12d + e22s
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d0, d1, d12, d2, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [← h01]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    have e22s := hd2_sq
    have e12d := hd12_d2
    rw [complexMinkowskiSq_explicit] at e22s
    rw [p52_complexMinkowskiBilin_explicit] at e12d
    simp only [d1, Pi.sub_apply]
    linear_combination e12d - e22s
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [d0, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h02]; ring

theorem exists_local_holo_section_invariantMap4 {W₀ : Fin 6 → ℂ} (hW₀ : W₀ ∈ invariantCutDomain4)
    (hrank : invDelta1 W₀ ≠ 0 ∨ invDelta2 W₀ ≠ 0 ∨
      invDelta1 W₀ + 2 * invSigma4 W₀ + invDelta2 W₀ ≠ 0) :
    ∃ V : Set (Fin 6 → ℂ), IsOpen V ∧ W₀ ∈ V ∧ V ⊆ invariantCutDomain4 ∧
      ∃ s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ,
        DifferentiableOn ℂ s V ∧ ∀ W ∈ V, invariantMap4 (s W) = W := by
  rcases hrank with h1 | h2 | h3
  · exact p52_chart1_exists hW₀ h1
  · exact p52_chart2_exists hW₀ h2
  · exact p52_chart3_exists hW₀ h3

def p52_csqrt (z : ℂ) : ℂ := Classical.choose (Geometry.complex_exists_sq z)

lemma p52_csqrt_sq (z : ℂ) : p52_csqrt z ^ 2 = z :=
  Classical.choose_spec (Geometry.complex_exists_sq z)

private lemma p52_norm_csqrt (z : ℂ) : ‖p52_csqrt z‖ = Real.sqrt ‖z‖ := by
  have hsq : ‖p52_csqrt z‖ ^ 2 = ‖z‖ := by
    rw [← norm_pow, p52_csqrt_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def p52_deltaMax (W : Fin 6 → ℂ) : ℝ :=
  max ‖invDelta1 W‖ (max ‖invSigma4 W‖ ‖invDelta2 W‖)

private noncomputable def p52_boundedSpatialPair (Δ₁ σ Δ₂ : ℂ) :
    (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  let M : ℝ := max ‖Δ₁‖ (max ‖σ‖ ‖Δ₂‖)
  if _hM : M = 0 then (0, 0)
  else if _h1 : ‖Δ₁‖ ≥ ‖Δ₂‖ ∧ ‖Δ₁‖ ≥ ‖σ‖ then
    let s := p52_csqrt Δ₁
    let v1 := σ / s
    let v2 := p52_csqrt (Δ₂ - v1 ^ 2)
    (![s, 0, 0], ![v1, v2, 0])
  else if _h2 : ‖Δ₂‖ ≥ ‖Δ₁‖ ∧ ‖Δ₂‖ ≥ ‖σ‖ then
    let s := p52_csqrt Δ₂
    let u1 := σ / s
    let u2 := p52_csqrt (Δ₁ - u1 ^ 2)
    (![u1, u2, 0], ![s, 0, 0])
  else
    let s := p52_csqrt σ
    let d1 := Δ₁ / σ
    let d2 := Δ₂ / σ
    (![(s / 2) * (1 + d1), (s / 2) * (-Complex.I + Complex.I * d1), 0],
     ![s, s * Complex.I, s * p52_csqrt d2])

noncomputable def boundedSection4 (W : Fin 6 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  let uv := p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)
  let d0 : Fin 4 → ℂ := ![invAlpha4 W, 0, 0, 0]
  let d1 : Fin 4 → ℂ := ![invBeta4 W, uv.1 0, uv.1 1, uv.1 2]
  let d2 : Fin 4 → ℂ := ![invGamma4 W, uv.2 0, uv.2 1, uv.2 2]
  p52_diffsToCfg d0 d1 d2

private lemma p52_boundedSpatialPair_spec (Δ₁ σ Δ₂ : ℂ) :
    let u := (p52_boundedSpatialPair Δ₁ σ Δ₂).1
    let v := (p52_boundedSpatialPair Δ₁ σ Δ₂).2
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = Δ₁ ∧
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = Δ₂ ∧
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = σ ∧
    (∀ k : Fin 3, ‖u k‖ ≤ 2 * Real.sqrt (max ‖Δ₁‖ (max ‖σ‖ ‖Δ₂‖))) ∧
    (∀ k : Fin 3, ‖v k‖ ≤ 2 * Real.sqrt (max ‖Δ₁‖ (max ‖σ‖ ‖Δ₂‖))) := by
  let M : ℝ := max ‖Δ₁‖ (max ‖σ‖ ‖Δ₂‖)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hΔ₁_M : ‖Δ₁‖ ≤ M := le_max_left _ _
  have hσ_M : ‖σ‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hΔ₂_M : ‖Δ₂‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_le2 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 4 * M → Real.sqrt x ≤ 2 * Real.sqrt M := by
    intro x _ hle
    calc
      Real.sqrt x ≤ Real.sqrt (4 * M) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (2 ^ 2 * M) := by norm_num
      _ = 2 * Real.sqrt M := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  dsimp [p52_boundedSpatialPair]
  split_ifs with hM h1 h2
  · have hΔ₁0 : Δ₁ = 0 := norm_eq_zero.mp (le_antisymm (by rw [← hM]; exact hΔ₁_M) (norm_nonneg _))
    have hσ0 : σ = 0 := norm_eq_zero.mp (le_antisymm (by rw [← hM]; exact hσ_M) (norm_nonneg _))
    have hΔ₂0 : Δ₂ = 0 := norm_eq_zero.mp (le_antisymm (by rw [← hM]; exact hΔ₂_M) (norm_nonneg _))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hΔ₁0]
    · simp [hΔ₂0]
    · simp [hσ0]
    · intro k; simp [Real.sqrt_nonneg]
    · intro k; simp [Real.sqrt_nonneg]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM)
    have hΔ₁_pos : 0 < ‖Δ₁‖ := by
      have hM_eq : M = ‖Δ₁‖ := by
        dsimp [M]
        exact max_eq_left (max_le h1.2 h1.1)
      linarith
    have hs_ne : p52_csqrt Δ₁ ≠ 0 := fun h0 => by
      have h : ‖Δ₁‖ = 0 := by rw [← p52_csqrt_sq Δ₁, h0, norm_pow, norm_zero]; norm_num
      linarith
    have h_v1 : p52_csqrt Δ₁ * (σ / p52_csqrt Δ₁) = σ := mul_div_cancel₀ _ hs_ne
    have h_ns : ‖p52_csqrt Δ₁‖ = Real.sqrt ‖Δ₁‖ := p52_norm_csqrt Δ₁
    have h_nv1 : ‖σ / p52_csqrt Δ₁‖ ≤ Real.sqrt M := by
      rw [norm_div, h_ns]
      calc
        ‖σ‖ / Real.sqrt ‖Δ₁‖ ≤ ‖Δ₁‖ / Real.sqrt ‖Δ₁‖ :=
          div_le_div_of_nonneg_right h1.2 (Real.sqrt_nonneg _)
        _ = Real.sqrt ‖Δ₁‖ := by
              rw [div_eq_iff (Real.sqrt_ne_zero'.mpr hΔ₁_pos), Real.mul_self_sqrt (norm_nonneg Δ₁)]
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hΔ₁_M
    have h_nv2_in : ‖Δ₂ - (σ / p52_csqrt Δ₁) ^ 2‖ ≤ 4 * M := by
      calc
        ‖Δ₂ - (σ / p52_csqrt Δ₁) ^ 2‖ ≤ ‖Δ₂‖ + ‖(σ / p52_csqrt Δ₁) ^ 2‖ := norm_sub_le _ _
        _ = ‖Δ₂‖ + ‖σ / p52_csqrt Δ₁‖ ^ 2 := by rw [norm_pow]
        _ ≤ M + (Real.sqrt M) ^ 2 := add_le_add hΔ₂_M
              (pow_le_pow_left₀ (norm_nonneg _) h_nv1 2)
        _ = 2 * M := by rw [Real.sq_sqrt hM_nn]; ring
        _ ≤ 4 * M := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [p52_csqrt_sq]
    · simp [p52_csqrt_sq]
    · simp [h_v1]
    · intro k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · change ‖p52_csqrt Δ₁‖ ≤ _
        rw [h_ns]
        exact h_le2 (norm_nonneg _) (by linarith)
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
    · intro k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · exact h_nv1.trans (by linarith [Real.sqrt_nonneg M])
      · change ‖p52_csqrt (Δ₂ - (σ / p52_csqrt Δ₁) ^ 2)‖ ≤ _
        rw [p52_norm_csqrt]
        exact h_le2 (norm_nonneg _) h_nv2_in
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM)
    have hΔ₂_pos : 0 < ‖Δ₂‖ := by
      have hM_eq : M = ‖Δ₂‖ := by
        dsimp [M]
        exact max_eq_right (le_trans h2.1 (le_max_right _ _)) |>.trans
          (by rw [max_eq_right h2.2])
      linarith
    have hs_ne : p52_csqrt Δ₂ ≠ 0 := fun h0 => by
      have h : ‖Δ₂‖ = 0 := by rw [← p52_csqrt_sq Δ₂, h0, norm_pow, norm_zero]; norm_num
      linarith
    have h_u1 : (σ / p52_csqrt Δ₂) * p52_csqrt Δ₂ = σ := div_mul_cancel₀ _ hs_ne
    have h_ns : ‖p52_csqrt Δ₂‖ = Real.sqrt ‖Δ₂‖ := p52_norm_csqrt Δ₂
    have h_nu1 : ‖σ / p52_csqrt Δ₂‖ ≤ Real.sqrt M := by
      rw [norm_div, h_ns]
      calc
        ‖σ‖ / Real.sqrt ‖Δ₂‖ ≤ ‖Δ₂‖ / Real.sqrt ‖Δ₂‖ :=
          div_le_div_of_nonneg_right h2.2 (Real.sqrt_nonneg _)
        _ = Real.sqrt ‖Δ₂‖ := by
              rw [div_eq_iff (Real.sqrt_ne_zero'.mpr hΔ₂_pos), Real.mul_self_sqrt (norm_nonneg Δ₂)]
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hΔ₂_M
    have h_nu2_in : ‖Δ₁ - (σ / p52_csqrt Δ₂) ^ 2‖ ≤ 4 * M := by
      calc
        ‖Δ₁ - (σ / p52_csqrt Δ₂) ^ 2‖ ≤ ‖Δ₁‖ + ‖(σ / p52_csqrt Δ₂) ^ 2‖ := norm_sub_le _ _
        _ = ‖Δ₁‖ + ‖σ / p52_csqrt Δ₂‖ ^ 2 := by rw [norm_pow]
        _ ≤ M + (Real.sqrt M) ^ 2 := add_le_add hΔ₁_M
              (pow_le_pow_left₀ (norm_nonneg _) h_nu1 2)
        _ = 2 * M := by rw [Real.sq_sqrt hM_nn]; ring
        _ ≤ 4 * M := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [p52_csqrt_sq]
    · simp [p52_csqrt_sq]
    · simp [h_u1]
    · intro k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · exact h_nu1.trans (by linarith [Real.sqrt_nonneg M])
      · change ‖p52_csqrt (Δ₁ - (σ / p52_csqrt Δ₂) ^ 2)‖ ≤ _
        rw [p52_norm_csqrt]
        exact h_le2 (norm_nonneg _) h_nu2_in
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
    · intro k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · change ‖p52_csqrt Δ₂‖ ≤ _
        rw [h_ns]
        exact h_le2 (norm_nonneg _) (by linarith)
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM)
    have hσ_gt_Δ₁ : ‖Δ₁‖ < ‖σ‖ := by
      by_contra hle
      push Not at hle
      rcases le_or_gt ‖Δ₁‖ ‖Δ₂‖ with h12 | h21
      · by_cases h2σ : ‖Δ₂‖ ≥ ‖σ‖
        · exact h2 ⟨h12, h2σ⟩
        · push Not at h2σ
          linarith
      · exact h1 ⟨h21.le, hle⟩
    have hσ_gt_Δ₂ : ‖Δ₂‖ < ‖σ‖ := by
      by_contra hle
      push Not at hle
      rcases le_or_gt ‖Δ₂‖ ‖Δ₁‖ with h21 | h12
      · by_cases h1σ : ‖Δ₁‖ ≥ ‖σ‖
        · exact h1 ⟨h21, h1σ⟩
        · push Not at h1σ
          linarith
      · exact h2 ⟨h12.le, hle⟩
    have hσ_pos : 0 < ‖σ‖ := lt_of_le_of_lt (norm_nonneg _) hσ_gt_Δ₁
    have hσ_ne : σ ≠ 0 := norm_pos_iff.mp hσ_pos
    have h_d1_norm : ‖Δ₁ / σ‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one hσ_pos).mpr hσ_gt_Δ₁.le
    have h_d2_norm : ‖Δ₂ / σ‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one hσ_pos).mpr hσ_gt_Δ₂.le
    have h_ns : ‖p52_csqrt σ‖ = Real.sqrt ‖σ‖ := p52_norm_csqrt σ
    have h_sM : ‖p52_csqrt σ‖ ≤ Real.sqrt M := by
      rw [h_ns]
      exact Real.sqrt_le_sqrt hσ_M
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hid : ((p52_csqrt σ / 2) * (1 + Δ₁ / σ)) ^ 2 +
          ((p52_csqrt σ / 2) * (-Complex.I + Complex.I * (Δ₁ / σ))) ^ 2 + 0 ^ 2 =
          p52_csqrt σ ^ 2 * (Δ₁ / σ) * (1 - Complex.I ^ 2) / 2 +
            (p52_csqrt σ ^ 2 / 4) * (1 + Complex.I ^ 2) * (1 + (Δ₁ / σ) ^ 2) := by ring
      rw [hid, p52_csqrt_sq, Complex.I_sq]
      field_simp [hσ_ne]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hid : p52_csqrt σ ^ 2 + (p52_csqrt σ * Complex.I) ^ 2 +
          (p52_csqrt σ * p52_csqrt (Δ₂ / σ)) ^ 2 =
          p52_csqrt σ ^ 2 * (1 + Complex.I ^ 2) +
            p52_csqrt σ ^ 2 * p52_csqrt (Δ₂ / σ) ^ 2 := by ring
      rw [hid, Complex.I_sq, p52_csqrt_sq, p52_csqrt_sq]
      field_simp [hσ_ne]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hid : ((p52_csqrt σ / 2) * (1 + Δ₁ / σ)) * p52_csqrt σ +
          ((p52_csqrt σ / 2) * (-Complex.I + Complex.I * (Δ₁ / σ))) *
            (p52_csqrt σ * Complex.I) + 0 * (p52_csqrt σ * p52_csqrt (Δ₂ / σ)) =
          (p52_csqrt σ ^ 2 / 2) * ((1 - Complex.I ^ 2) + (1 + Complex.I ^ 2) * (Δ₁ / σ)) := by ring
      rw [hid, Complex.I_sq, p52_csqrt_sq]
      ring
    · intro k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · change ‖(p52_csqrt σ / 2) * (1 + Δ₁ / σ)‖ ≤ _
        rw [norm_mul, norm_div, Complex.norm_ofNat]
        calc
          (‖p52_csqrt σ‖ / 2) * ‖1 + Δ₁ / σ‖
              ≤ (Real.sqrt M / 2) * (‖(1 : ℂ)‖ + ‖Δ₁ / σ‖) :=
                mul_le_mul (div_le_div_of_nonneg_right h_sM (by norm_num))
                  (norm_add_le _ _) (norm_nonneg _) (by positivity)
          _ ≤ (Real.sqrt M / 2) * (1 + 1) := by
                rw [norm_one]
                exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h_d1_norm) (by positivity)
          _ = Real.sqrt M := by ring
          _ ≤ 2 * Real.sqrt M := by linarith [Real.sqrt_nonneg M]
      · change ‖(p52_csqrt σ / 2) * (-Complex.I + Complex.I * (Δ₁ / σ))‖ ≤ _
        rw [norm_mul, norm_div, Complex.norm_ofNat]
        have hsum : ‖-Complex.I + Complex.I * (Δ₁ / σ)‖ ≤ 2 := by
          calc
            ‖-Complex.I + Complex.I * (Δ₁ / σ)‖ ≤ ‖-Complex.I‖ + ‖Complex.I * (Δ₁ / σ)‖ :=
              norm_add_le _ _
            _ = 1 + 1 * ‖Δ₁ / σ‖ := by rw [norm_neg, Complex.norm_I, norm_mul, Complex.norm_I]
            _ ≤ 1 + 1 := add_le_add le_rfl (by linarith)
            _ = 2 := by norm_num
        calc
          (‖p52_csqrt σ‖ / 2) * ‖-Complex.I + Complex.I * (Δ₁ / σ)‖
              ≤ (Real.sqrt M / 2) * 2 :=
                mul_le_mul (div_le_div_of_nonneg_right h_sM (by norm_num)) hsum
                  (norm_nonneg _) (by positivity)
          _ = Real.sqrt M := by ring
          _ ≤ 2 * Real.sqrt M := by linarith [Real.sqrt_nonneg M]
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
    · intro k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · exact h_sM.trans (by linarith [Real.sqrt_nonneg M])
      · change ‖p52_csqrt σ * Complex.I‖ ≤ _
        rw [norm_mul, Complex.norm_I, mul_one]
        exact h_sM.trans (by linarith [Real.sqrt_nonneg M])
      · change ‖p52_csqrt σ * p52_csqrt (Δ₂ / σ)‖ ≤ _
        rw [norm_mul, p52_norm_csqrt (Δ₂ / σ)]
        calc
          ‖p52_csqrt σ‖ * Real.sqrt ‖Δ₂ / σ‖ ≤ Real.sqrt M * Real.sqrt 1 :=
            mul_le_mul h_sM (Real.sqrt_le_sqrt h_d2_norm) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt M := by rw [Real.sqrt_one, mul_one]
          _ ≤ 2 * Real.sqrt M := by linarith [Real.sqrt_nonneg M]

lemma invariantMap4_boundedSection4 {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) :
    invariantMap4 (boundedSection4 W) = W := by
  have hW0 := hW 0
  have hα_sq := p52_invAlpha4_sq hW0
  have h01 := p52_invAlpha4_mul_invBeta4 hW0
  have h02 := p52_invAlpha4_mul_invGamma4 hW0
  have hsp := p52_boundedSpatialPair_spec (invDelta1 W) (invSigma4 W) (invDelta2 W)
  have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
  have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
  dsimp [boundedSection4]
  refine p52_invariantMap4_diffsToCfg_eq ?_ ?_ ?_ ?_ ?_ ?_
  · rw [complexMinkowskiSq_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hα_sq, hg00]
    ring
  · rw [complexMinkowskiSq_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      invBeta4 W ^ 2 - (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 ^ 2 -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 ^ 2 -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 ^ 2
          = invBeta4 W ^ 2 -
              ((p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 ^ 2 +
               (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 ^ 2 +
               (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 ^ 2) := by
            ring
      _ = invBeta4 W ^ 2 - invDelta1 W := by rw [hsp.1]
      _ = gramMatrixOfInv4 W 1 1 := by rw [hg11]; dsimp [invDelta1]; ring
  · rw [complexMinkowskiSq_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      invGamma4 W ^ 2 - (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 ^ 2 -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 ^ 2 -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2 ^ 2
          = invGamma4 W ^ 2 -
              ((p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 ^ 2 +
               (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 ^ 2 +
               (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2 ^ 2) := by
            ring
      _ = invGamma4 W ^ 2 - invDelta2 W := by rw [hsp.2.1]
      _ = gramMatrixOfInv4 W 2 2 := by rw [hg22]; dsimp [invDelta2]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h01]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      invBeta4 W * invGamma4 W -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 *
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 *
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 -
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 *
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2
          = invBeta4 W * invGamma4 W -
              ((p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 *
                (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 +
               (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 *
                (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 +
               (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 *
                (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2) := by ring
      _ = invBeta4 W * invGamma4 W - invSigma4 W := by rw [hsp.2.2.1]
      _ = gramMatrixOfInv4 W 1 2 := by dsimp [invSigma4]; ring
  · rw [p52_complexMinkowskiBilin_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h02]; ring

private def p52_rank1Model (W : Fin 6 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  p52_diffsToCfg ![invAlpha4 W, 0, 0, 0] ![invBeta4 W, 0, 0, 0] ![invGamma4 W, 0, 0, 0]

private lemma p52_norm_sub_rank1Model_le (W : Fin 6 → ℂ) :
    ‖boundedSection4 W - p52_rank1Model W‖ ≤ 4 * Real.sqrt (p52_deltaMax W) := by
  have hsp := p52_boundedSpatialPair_spec (invDelta1 W) (invSigma4 W) (invDelta2 W)
  have hM_nn : 0 ≤ p52_deltaMax W := le_trans (norm_nonneg _) (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, pi_norm_le_iff_of_nonneg (by positivity)]
  intro μ
  rw [Pi.sub_apply]
  have h_diff_0 : boundedSection4 W i 0 - p52_rank1Model W i 0 = 0 := by
    dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
    rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
    · change (invAlpha4 W + invBeta4 W + invGamma4 W) -
        (invAlpha4 W + invBeta4 W + invGamma4 W) = 0; ring
    · change (invBeta4 W + invGamma4 W) - (invBeta4 W + invGamma4 W) = 0; ring
    · change invGamma4 W - invGamma4 W = 0; ring
    · change (0 : ℂ) - 0 = 0; ring
  have h_u : ∀ k : Fin 3,
      ‖(p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 k‖ ≤
        2 * Real.sqrt (p52_deltaMax W) := hsp.2.2.2.1
  have h_v : ∀ k : Fin 3,
      ‖(p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 k‖ ≤
        2 * Real.sqrt (p52_deltaMax W) := hsp.2.2.2.2
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
  · rw [h_diff_0, norm_zero]; positivity
  · rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
    · have hid : boundedSection4 W 0 1 - p52_rank1Model W 0 1 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 +
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change (0 + (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 +
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0) -
          (0 + 0 + 0) = _
        ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith [h_u 0, h_v 0])
    · have hid : boundedSection4 W 1 1 - p52_rank1Model W 1 1 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 +
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change ((p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 0 +
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0) -
          (0 + 0) = _
        ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith [h_u 0, h_v 0])
    · have hid : boundedSection4 W 2 1 - p52_rank1Model W 2 1 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 0 - 0 = _
        ring
      rw [hid]
      exact (h_v 0).trans (by linarith [Real.sqrt_nonneg (p52_deltaMax W)])
    · have hid : boundedSection4 W 3 1 - p52_rank1Model W 3 1 = 0 := by
        change (0 : ℂ) - 0 = 0
        ring
      rw [hid, norm_zero]; positivity
  · rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
    · have hid : boundedSection4 W 0 2 - p52_rank1Model W 0 2 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 +
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change (0 + (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 +
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1) -
          (0 + 0 + 0) = _
        ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith [h_u 1, h_v 1])
    · have hid : boundedSection4 W 1 2 - p52_rank1Model W 1 2 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 +
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change ((p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 1 +
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1) -
          (0 + 0) = _
        ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith [h_u 1, h_v 1])
    · have hid : boundedSection4 W 2 2 - p52_rank1Model W 2 2 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 1 - 0 = _
        ring
      rw [hid]
      exact (h_v 1).trans (by linarith [Real.sqrt_nonneg (p52_deltaMax W)])
    · have hid : boundedSection4 W 3 2 - p52_rank1Model W 3 2 = 0 := by
        change (0 : ℂ) - 0 = 0
        ring
      rw [hid, norm_zero]; positivity
  · rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
    · have hid : boundedSection4 W 0 3 - p52_rank1Model W 0 3 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 +
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change (0 + (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 +
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2) -
          (0 + 0 + 0) = _
        ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith [h_u 2, h_v 2])
    · have hid : boundedSection4 W 1 3 - p52_rank1Model W 1 3 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 +
            (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change ((p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).1 2 +
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2) -
          (0 + 0) = _
        ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith [h_u 2, h_v 2])
    · have hid : boundedSection4 W 2 3 - p52_rank1Model W 2 3 =
          (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2 := by
        dsimp only [boundedSection4, p52_rank1Model, p52_diffsToCfg]
        change (p52_boundedSpatialPair (invDelta1 W) (invSigma4 W) (invDelta2 W)).2 2 - 0 = _
        ring
      rw [hid]
      exact (h_v 2).trans (by linarith [Real.sqrt_nonneg (p52_deltaMax W)])
    · have hid : boundedSection4 W 3 3 - p52_rank1Model W 3 3 = 0 := by
        change (0 : ℂ) - 0 = 0
        ring
      rw [hid, norm_zero]; positivity

private lemma p52_continuousOn_rank1Model : ContinuousOn p52_rank1Model invariantCutDomain4 := by
  intro W hW
  have hW0 := hW 0
  have ha := (p52_differentiableAt_invAlpha4 hW0).continuousAt
  have hb := (p52_differentiableAt_invBeta4 hW0).continuousAt
  have hg := (p52_differentiableAt_invGamma4 hW0).continuousAt
  refine (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun μ => ?_).continuousWithinAt
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
  · exact (ha.add hb).add hg
  · exact hb.add hg
  · exact hg
  · dsimp only [p52_rank1Model, p52_diffsToCfg]
    simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    exact continuousAt_const
  all_goals
    dsimp only [p52_rank1Model, p52_diffsToCfg]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero]
    exact continuousAt_const

private lemma p52_continuousOn_deltaMax : ContinuousOn p52_deltaMax invariantCutDomain4 := by
  intro W hW
  have hW0 := hW 0
  have h1 := (p52_differentiableAt_invDelta1 hW0).continuousAt.norm
  have h2 := (p52_differentiableAt_invSigma4 hW0).continuousAt.norm
  have h3 := (p52_differentiableAt_invDelta2 hW0).continuousAt.norm
  have h23 : ContinuousAt (fun X => max ‖invSigma4 X‖ ‖invDelta2 X‖) W :=
    continuous_max.continuousAt.comp (h2.prodMk h3)
  exact (continuous_max.continuousAt.comp (h1.prodMk h23)).continuousWithinAt

lemma boundedSection4_bddOn_compact {K : Set (Fin 6 → ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ invariantCutDomain4) :
    ∃ R : ℝ, ∀ W ∈ K, ‖boundedSection4 W‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ h => False.elim h⟩
  · obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn
      (p52_continuousOn_rank1Model.mono hK_sub)
    obtain ⟨R₂, hR₂⟩ := hK.exists_bound_of_continuousOn
      (p52_continuousOn_deltaMax.mono hK_sub)
    let R := max R₁ 0 + 4 * Real.sqrt (max R₂ 0)
    refine ⟨R, fun W hW => ?_⟩
    have h1 : ‖p52_rank1Model W‖ ≤ max R₁ 0 := (hR₁ W hW).trans (le_max_left _ _)
    have h2 : p52_deltaMax W ≤ max R₂ 0 := by
      have h_norm := hR₂ W hW
      have h_nn : 0 ≤ p52_deltaMax W := le_trans (norm_nonneg _) (le_max_left _ _)
      rw [Real.norm_of_nonneg h_nn] at h_norm
      exact h_norm.trans (le_max_left _ _)
    have h3 : ‖boundedSection4 W - p52_rank1Model W‖ ≤ 4 * Real.sqrt (max R₂ 0) :=
      (p52_norm_sub_rank1Model_le W).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by norm_num))
    calc
      ‖boundedSection4 W‖ = ‖p52_rank1Model W + (boundedSection4 W - p52_rank1Model W)‖ := by
        congr 1; abel
      _ ≤ ‖p52_rank1Model W‖ + ‖boundedSection4 W - p52_rank1Model W‖ := norm_add_le _ _
      _ ≤ R := add_le_add h1 h3

private lemma p52_continuousAt_boundedSection4_of_rankOne {W₀ : Fin 6 → ℂ}
    (hW₀ : W₀ ∈ invariantCutDomain4)
    (h1 : invDelta1 W₀ = 0) (hsig : invSigma4 W₀ = 0) (h2 : invDelta2 W₀ = 0) :
    ContinuousAt boundedSection4 W₀ := by
  have hW0 := hW₀ 0
  have hM0 : p52_deltaMax W₀ = 0 := by simp [p52_deltaMax, h1, hsig, h2]
  have h_tend_model : Tendsto p52_rank1Model (𝓝 W₀) (𝓝 (p52_rank1Model W₀)) :=
    (p52_continuousOn_rank1Model W₀ hW₀).continuousAt (isOpen_invariantCutDomain4.mem_nhds hW₀)
  have h_tend_M : Tendsto p52_deltaMax (𝓝 W₀) (𝓝 0) := by
    rw [← hM0]
    exact (p52_continuousOn_deltaMax W₀ hW₀).continuousAt (isOpen_invariantCutDomain4.mem_nhds hW₀)
  have h_tend_bound : Tendsto (fun W => 4 * Real.sqrt (p52_deltaMax W)) (𝓝 W₀) (𝓝 0) := by
    have h_sqrt : Tendsto (fun W => Real.sqrt (p52_deltaMax W)) (𝓝 W₀) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp h_tend_M
    rw [Real.sqrt_zero] at h_sqrt
    simpa using h_sqrt.const_mul (4 : ℝ)
  have h_tend_rem : Tendsto (fun W => boundedSection4 W - p52_rank1Model W) (𝓝 W₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) p52_norm_sub_rank1Model_le h_tend_bound)
  have h_eq_at : boundedSection4 W₀ = p52_rank1Model W₀ := by
    have hle := p52_norm_sub_rank1Model_le W₀
    rw [hM0, Real.sqrt_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have h_tend : Tendsto boundedSection4 (𝓝 W₀) (𝓝 (p52_rank1Model W₀ + 0)) := by
    have hadd := h_tend_model.add h_tend_rem
    refine hadd.congr fun W => ?_
    abel
  rw [add_zero, ← h_eq_at] at h_tend
  exact h_tend

theorem exists_continuousAt_section_invariantMap4 {W₀ : Fin 6 → ℂ}
    (hW₀ : W₀ ∈ invariantCutDomain4) :
    ∃ s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ,
      ContinuousAt s W₀ ∧ ∀ᶠ W in 𝓝 W₀, invariantMap4 (s W) = W := by
  by_cases hrank : invDelta1 W₀ ≠ 0 ∨ invDelta2 W₀ ≠ 0 ∨
      invDelta1 W₀ + 2 * invSigma4 W₀ + invDelta2 W₀ ≠ 0
  · obtain ⟨V, hV_open, hW₀V, _, s, hs_diff, hs_eq⟩ :=
      exists_local_holo_section_invariantMap4 hW₀ hrank
    exact ⟨s, (hs_diff W₀ hW₀V).continuousWithinAt.continuousAt (hV_open.mem_nhds hW₀V),
      Filter.eventually_of_mem (hV_open.mem_nhds hW₀V) hs_eq⟩
  · push Not at hrank
    have h1 : invDelta1 W₀ = 0 := hrank.1
    have h2 : invDelta2 W₀ = 0 := hrank.2.1
    have hsig : invSigma4 W₀ = 0 := by
      have h3 := hrank.2.2
      rw [h1, h2] at h3
      linear_combination h3 / 2
    exact ⟨boundedSection4, p52_continuousAt_boundedSection4_of_rankOne hW₀ h1 hsig h2,
      Filter.eventually_of_mem (isOpen_invariantCutDomain4.mem_nhds hW₀) fun _ hW =>
        invariantMap4_boundedSection4 hW⟩

def zCollinear4 : Fin 4 → Fin 4 → ℂ :=
  ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 2, 0, 0], ![0, 3, 0, 0]]

def wCollinear4Inv : Fin 6 → ℂ :=
  invariantMap4 zCollinear4

lemma zCollinear4_mem_extendedTube4 : zCollinear4 ∈ extended_tube_n 4 := by
  have htx : (0 : ℂ) ^ 2 - (-Complex.I) ^ 2 = 1 := by
    rw [zero_pow (by decide), neg_sq, Complex.I_sq]
    ring
  let Λ : SpecialSpecialComplexLorentzGroup :=
    givensToSpecialComplexLorentz (IsGivens.tx 0 (-Complex.I) htx)
  have h_fwd : Λ • zCollinear4 ∈ forward_tube_n 4 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h_step : ∀ v : Fin 4 → ℂ, v = ![0, -1, 0, 0] →
        Λ • v = ![-Complex.I, 0, 0, 0] := by
      intro v rfl
      change givens_t_x 0 (-Complex.I) *ᵥ ![0, -1, 0, 0] = ![-Complex.I, 0, 0, 0]
      rw [givens_t_x_mulVec]
      ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    have hdiff : Λ • (zCollinear4 i - zCollinear4 ⟨i.val + 1, hi⟩) = ![-Complex.I, 0, 0, 0] := by
      apply h_step
      rcases hi_cases with rfl | rfl | rfl <;> ext μ <;>
        rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [zCollinear4] <;> norm_num
    have h_act : (Λ • zCollinear4) i - (Λ • zCollinear4) ⟨i.val + 1, hi⟩ =
        ![-Complex.I, 0, 0, 0] := by
      change Λ • zCollinear4 i - Λ • zCollinear4 ⟨i.val + 1, hi⟩ = ![-Complex.I, 0, 0, 0]
      rw [p52_complexLorentz_smul_sub]
      exact hdiff
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [h_act]
      norm_num
    · rw [minkowskiInner_explicit, h_act]
      simp
  rw [← extended_tube_n_smul_iff 4 Λ]
  exact forward_tube_subset_extended_tube_n 4 h_fwd

lemma wCollinear4Inv_eq :
    wCollinear4Inv = ![(-1 : ℂ), (-1 : ℂ), (-1 : ℂ), (-4 : ℂ), (-4 : ℂ), (-9 : ℂ)] := by
  ext k
  rcases p52_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [wCollinear4Inv, invariantMap4_apply_zero, complexMinkowskiSq_explicit]
    simp [zCollinear4]
  · rw [wCollinear4Inv, invariantMap4_apply_one, complexMinkowskiSq_explicit]
    simp [zCollinear4]; norm_num
  · rw [wCollinear4Inv, invariantMap4_apply_two, complexMinkowskiSq_explicit]
    simp [zCollinear4]; norm_num
  · rw [wCollinear4Inv, invariantMap4_apply_three, complexMinkowskiSq_explicit]
    simp [zCollinear4]; norm_num
  · rw [wCollinear4Inv, invariantMap4_apply_four, complexMinkowskiSq_explicit]
    simp [zCollinear4]; norm_num
  · rw [wCollinear4Inv, invariantMap4_apply_five, complexMinkowskiSq_explicit]
    simp [zCollinear4]; norm_num

lemma wCollinear4Inv_mem_invariantExtendedTube4 :
    wCollinear4Inv ∈ invariantExtendedTube4 :=
  ⟨zCollinear4, zCollinear4_mem_extendedTube4, rfl⟩

private lemma p52_complex_vec3_isotropic_dep_coord {u v : Fin 3 → ℂ}
    (huu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0)
    (hvv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0)
    (hu0 : u 0 ≠ 0) :
    (-v 0) • u + (u 0) • v = 0 := by
  let w : Fin 3 → ℂ := (-v 0) • u + (u 0) • v
  have hw0 : w 0 = 0 := by
    dsimp [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hwu : w 1 * u 1 + w 2 * u 2 = 0 := by
    have heq : (-v 0) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
        u 0 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) = 0 := by
      rw [huu, huv]; ring
    dsimp [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination heq
  have hwsq : w 1 ^ 2 + w 2 ^ 2 = 0 := by
    have heq : (-v 0) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
        2 * (-v 0) * u 0 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) +
        u 0 ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 0 := by
      rw [huu, huv, hvv]; ring
    dsimp [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination heq
  have hw2_u0 : w 2 ^ 2 * u 0 ^ 2 = 0 := by
    have hid : w 2 ^ 2 * u 0 ^ 2 =
        w 2 ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
          u 1 ^ 2 * (w 1 ^ 2 + w 2 ^ 2) +
          (w 1 * u 1 + w 2 * u 2) * (w 1 * u 1 - w 2 * u 2) := by ring
    rw [huu, hwsq, hwu] at hid
    linear_combination hid
  have hw2 : w 2 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hw2_u0).resolve_right (pow_ne_zero 2 hu0))
  have hw1 : w 1 = 0 := by
    rw [hw2, zero_pow (by decide), add_zero] at hwsq
    exact sq_eq_zero_iff.mp hwsq
  ext k
  rcases p52_fin3_cases k with rfl | rfl | rfl
  · exact hw0
  · exact hw1
  · exact hw2

lemma p52_complex_vec3_isotropic_dep {u v : Fin 3 → ℂ}
    (huu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0)
    (hvv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0 := by
  by_cases hu0 : u 0 ≠ 0
  · exact ⟨-v 0, u 0, Or.inr hu0, p52_complex_vec3_isotropic_dep_coord huu hvv huv hu0⟩
  · by_cases hu1 : u 1 ≠ 0
    · let u' : Fin 3 → ℂ := ![u 1, u 2, u 0]
      let v' : Fin 3 → ℂ := ![v 1, v 2, v 0]
      have h' := p52_complex_vec3_isotropic_dep_coord
        (u := u') (v := v')
        (by dsimp [u']; linear_combination huu)
        (by dsimp [v']; linear_combination hvv)
        (by dsimp [u', v']; linear_combination huv)
        hu1
      refine ⟨-v 1, u 1, Or.inr hu1, ?_⟩
      ext k
      rcases p52_fin3_cases k with rfl | rfl | rfl
      · simpa [u', v'] using congrFun h' 2
      · simpa [u', v'] using congrFun h' 0
      · simpa [u', v'] using congrFun h' 1
    · by_cases hu2 : u 2 ≠ 0
      · let u' : Fin 3 → ℂ := ![u 2, u 0, u 1]
        let v' : Fin 3 → ℂ := ![v 2, v 0, v 1]
        have h' := p52_complex_vec3_isotropic_dep_coord
          (u := u') (v := v')
          (by dsimp [u']; linear_combination huu)
          (by dsimp [v']; linear_combination hvv)
          (by dsimp [u', v']; linear_combination huv)
          hu2
        refine ⟨-v 2, u 2, Or.inr hu2, ?_⟩
        ext k
        rcases p52_fin3_cases k with rfl | rfl | rfl
        · simpa [u', v'] using congrFun h' 1
        · simpa [u', v'] using congrFun h' 2
        · simpa [u', v'] using congrFun h' 0
      · push Not at hu0 hu1 hu2
        have hu_zero : u = 0 := by
          ext k; rcases p52_fin3_cases k with rfl | rfl | rfl <;> assumption
        exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu_zero]⟩

private noncomputable def p52_isoLinCLM (a b : ℂ) : (Fin 6 → ℂ) →L[ℂ] ℂ :=
  (a ^ 2 * 2 + a * b * 3 + b ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 0 +
  (a ^ 2 * 2 - a * b - b ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 1 +
  (-a * b + b ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 2 +
  (-a ^ 2 + b ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 3 +
  (a * b * 2 + b ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 4 +
  (-a * b - b ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 5

private lemma p52_isoLinCLM_invariantMap4 (a b : ℂ) (z : Fin 4 → Fin 4 → ℂ) :
    p52_isoLinCLM a b (invariantMap4 z) =
      complexMinkowskiSq (a • (diffTuple4 z 1 - diffTuple4 z 0) +
        b • (diffTuple4 z 2 - diffTuple4 z 0)) := by
  dsimp [p52_isoLinCLM]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [invariantMap4_apply_zero, invariantMap4_apply_one, invariantMap4_apply_two,
    invariantMap4_apply_three, invariantMap4_apply_four, invariantMap4_apply_five]
  dsimp [diffTuple4]
  repeat rw [complexMinkowskiSq_explicit]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma p52_isoLinCLM_ne_zero {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    p52_isoLinCLM a b ≠ 0 := by
  intro h0
  have h2 : -a * b + b ^ 2 = 0 := by
    simpa [p52_isoLinCLM] using congrFun (congrArg DFunLike.coe h0) (Pi.single 2 1)
  have h5 : -a * b - b ^ 2 = 0 := by
    simpa [p52_isoLinCLM] using congrFun (congrArg DFunLike.coe h0) (Pi.single 5 1)
  have h3 : -a ^ 2 + b ^ 2 = 0 := by
    simpa [p52_isoLinCLM] using congrFun (congrArg DFunLike.coe h0) (Pi.single 3 1)
  have hb_sq : b ^ 2 = 0 := by linear_combination (h2 - h5) / 2
  have hb : b = 0 := sq_eq_zero_iff.mp hb_sq
  have ha_sq : a ^ 2 = 0 := by linear_combination hb_sq - h3
  have ha : a = 0 := sq_eq_zero_iff.mp ha_sq
  exact hab.elim (fun h => h ha) (fun h => h hb)

private lemma p52_hasFDerivAt_complexMinkowskiSq_zero :
    HasFDerivAt complexMinkowskiSq (0 : (Fin 4 → ℂ) →L[ℂ] ℂ) (0 : Fin 4 → ℂ) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, _root_.zero_apply, sub_zero]
  have h0 : complexMinkowskiSq (0 : Fin 4 → ℂ) = 0 := by
    rw [complexMinkowskiSq_explicit]; norm_num
  rw [h0]
  simp only [sub_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos hc (by norm_num : (0 : ℝ) < 4)))
    fun h hh => ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hn : ∀ μ : Fin 4, ‖h μ‖ ≤ ‖h‖ := fun μ => norm_le_pi_norm h μ
  have hsq : ‖complexMinkowskiSq h‖ ≤ 4 * ‖h‖ ^ 2 := by
    rw [complexMinkowskiSq_explicit]
    calc
      ‖h 0 ^ 2 - h 1 ^ 2 - h 2 ^ 2 - h 3 ^ 2‖
          ≤ ‖h 0 ^ 2‖ + ‖h 1 ^ 2‖ + ‖h 2 ^ 2‖ + ‖h 3 ^ 2‖ := by
            have t1 := norm_sub_le (h 0 ^ 2 - h 1 ^ 2 - h 2 ^ 2) (h 3 ^ 2)
            have t2 := norm_sub_le (h 0 ^ 2 - h 1 ^ 2) (h 2 ^ 2)
            have t3 := norm_sub_le (h 0 ^ 2) (h 1 ^ 2)
            linarith
      _ = ‖h 0‖ ^ 2 + ‖h 1‖ ^ 2 + ‖h 2‖ ^ 2 + ‖h 3‖ ^ 2 := by
            simp only [norm_pow]
      _ ≤ ‖h‖ ^ 2 + ‖h‖ ^ 2 + ‖h‖ ^ 2 + ‖h‖ ^ 2 :=
            add_le_add (add_le_add (add_le_add
              (pow_le_pow_left₀ (norm_nonneg _) (hn 0) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hn 1) 2))
              (pow_le_pow_left₀ (norm_nonneg _) (hn 2) 2))
              (pow_le_pow_left₀ (norm_nonneg _) (hn 3) 2)
      _ = 4 * ‖h‖ ^ 2 := by ring
  calc
    ‖complexMinkowskiSq h‖ ≤ (4 * ‖h‖) * ‖h‖ := by
      have hid : 4 * ‖h‖ ^ 2 = (4 * ‖h‖) * ‖h‖ := by ring
      linarith
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma p52_complexMinkowskiBilin_lorentz_invariant
    (Λ : SpecialSpecialComplexLorentzGroup) (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin (Λ • ζ₁) (Λ • ζ₂) = complexMinkowskiBilin ζ₁ ζ₂ := by
  have hsq : complexMinkowskiSq (Λ • (ζ₁ + ζ₂)) - complexMinkowskiSq (Λ • (ζ₁ - ζ₂)) =
      complexMinkowskiSq (ζ₁ + ζ₂) - complexMinkowskiSq (ζ₁ - ζ₂) := by
    rw [complexMinkowskiSq_lorentz_invariant, complexMinkowskiSq_lorentz_invariant]
  have hL : complexMinkowskiSq (Λ • (ζ₁ + ζ₂)) - complexMinkowskiSq (Λ • (ζ₁ - ζ₂)) =
      4 * complexMinkowskiBilin (Λ • ζ₁) (Λ • ζ₂) := by
    have ha : Λ • (ζ₁ + ζ₂) = Λ • ζ₁ + Λ • ζ₂ := by
      change Λ.val.val *ᵥ (ζ₁ + ζ₂) = Λ.val.val *ᵥ ζ₁ + Λ.val.val *ᵥ ζ₂
      exact Matrix.mulVec_add _ _ _
    have hs : Λ • (ζ₁ - ζ₂) = Λ • ζ₁ - Λ • ζ₂ := (p52_complexLorentz_smul_sub Λ ζ₁ ζ₂).symm
    rw [ha, hs]
    repeat rw [complexMinkowskiSq_explicit]
    rw [p52_complexMinkowskiBilin_explicit]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hR : complexMinkowskiSq (ζ₁ + ζ₂) - complexMinkowskiSq (ζ₁ - ζ₂) =
      4 * complexMinkowskiBilin ζ₁ ζ₂ := by
    repeat rw [complexMinkowskiSq_explicit]
    rw [p52_complexMinkowskiBilin_explicit]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hL, hR] at hsq
  linear_combination hsq / 4

theorem no_local_differentiable_section_invariantMap4_at_zCollinear4 :
    ¬ ∃ (s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ),
      DifferentiableAt ℂ s wCollinear4Inv ∧
        ∀ᶠ W in 𝓝 wCollinear4Inv, invariantMap4 (s W) = W := by
  rintro ⟨s, hs_diff, hs_eq⟩
  let z := s wCollinear4Inv
  have hz_inv : invariantMap4 z = wCollinear4Inv := hs_eq.self_of_nhds
  let ξ₀ := diffTuple4 z 0
  let ξ₁ := diffTuple4 z 1
  let ξ₂ := diffTuple4 z 2
  have hgram : gramMatrix4 z = gramMatrixOfInv4 wCollinear4Inv := by
    rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 z, hz_inv]
  have hg_entries : ∀ a b : Fin 3,
      complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) = -1 := by
    intro a b
    have hab : complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) =
        gramMatrixOfInv4 wCollinear4Inv a b := congrFun (congrFun hgram a) b
    rw [hab, wCollinear4Inv_eq]
    rcases p52_fin3_cases a with rfl | rfl | rfl <;>
      rcases p52_fin3_cases b with rfl | rfl | rfl
    all_goals
      dsimp only [gramMatrixOfInv4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals norm_num
  have hI0_sq : complexMinkowskiSq (Complex.I • ξ₀) = 1 := by
    rw [complexMinkowskiSq_smul, ← p52_complexMinkowskiBilin_self, hg_entries 0 0, Complex.I_sq]
    ring
  have hI0_eq : (Complex.I • ξ₀) 0 ^ 2 -
      ((Complex.I • ξ₀) 1 ^ 2 + (Complex.I • ξ₀) 2 ^ 2 + (Complex.I • ξ₀) 3 ^ 2) = 1 := by
    have hex := complexMinkowskiSq_explicit (Complex.I • ξ₀)
    rw [hI0_sq] at hex
    linear_combination -hex
  obtain ⟨G, hG, hG_e0⟩ := reduce_to_e0 (Complex.I • ξ₀) hI0_eq
  let Λ := givensToSpecialComplexLorentz hG
  have hΛ0 : Λ • ξ₀ = ![-Complex.I, 0, 0, 0] := by
    have hmul : Λ • (Complex.I • ξ₀) = ![1, 0, 0, 0] := hG_e0
    have hsc : Λ • (Complex.I • ξ₀) = Complex.I • (Λ • ξ₀) := by
      change G *ᵥ (Complex.I • ξ₀) = Complex.I • (G *ᵥ ξ₀)
      exact Matrix.mulVec_smul G Complex.I ξ₀
    rw [hsc] at hmul
    ext μ
    have hμ := congrFun hmul μ
    simp only [Pi.smul_apply, smul_eq_mul] at hμ
    have hinv : (Λ • ξ₀) μ = (-Complex.I) * (Complex.I * (Λ • ξ₀) μ) := by
      calc (Λ • ξ₀) μ = 1 * (Λ • ξ₀) μ := (one_mul _).symm
        _ = (-Complex.I * Complex.I) * (Λ • ξ₀) μ := by rw [neg_mul, Complex.I_mul_I, neg_neg]
        _ = (-Complex.I) * (Complex.I * (Λ • ξ₀) μ) := by ring
    rw [hinv, hμ]
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  let u := Λ • (ξ₁ - ξ₀)
  let v := Λ • (ξ₂ - ξ₀)
  have hu_ξ0 : complexMinkowskiBilin (Λ • ξ₀) u = 0 := by
    dsimp [u]
    have hsub : Λ • (ξ₁ - ξ₀) = Λ • ξ₁ - Λ • ξ₀ := (p52_complexLorentz_smul_sub Λ ξ₁ ξ₀).symm
    have h1 := p52_complexMinkowskiBilin_lorentz_invariant Λ ξ₀ ξ₁
    have h0 := p52_complexMinkowskiBilin_lorentz_invariant Λ ξ₀ ξ₀
    have hl : complexMinkowskiBilin (Λ • ξ₀) (Λ • ξ₁ - Λ • ξ₀) =
        complexMinkowskiBilin (Λ • ξ₀) (Λ • ξ₁) - complexMinkowskiBilin (Λ • ξ₀) (Λ • ξ₀) := by
      repeat rw [p52_complexMinkowskiBilin_explicit]
      simp only [Pi.sub_apply]; ring
    rw [hsub, hl, h1, h0, hg_entries 0 1, hg_entries 0 0, sub_self]
  have hv_ξ0 : complexMinkowskiBilin (Λ • ξ₀) v = 0 := by
    dsimp [v]
    have hsub : Λ • (ξ₂ - ξ₀) = Λ • ξ₂ - Λ • ξ₀ := (p52_complexLorentz_smul_sub Λ ξ₂ ξ₀).symm
    have h2 := p52_complexMinkowskiBilin_lorentz_invariant Λ ξ₀ ξ₂
    have h0 := p52_complexMinkowskiBilin_lorentz_invariant Λ ξ₀ ξ₀
    have hl : complexMinkowskiBilin (Λ • ξ₀) (Λ • ξ₂ - Λ • ξ₀) =
        complexMinkowskiBilin (Λ • ξ₀) (Λ • ξ₂) - complexMinkowskiBilin (Λ • ξ₀) (Λ • ξ₀) := by
      repeat rw [p52_complexMinkowskiBilin_explicit]
      simp only [Pi.sub_apply]; ring
    rw [hsub, hl, h2, h0, hg_entries 0 2, hg_entries 0 0, sub_self]
  have hu0 : u 0 = 0 := by
    rw [p52_complexMinkowskiBilin_explicit, hΛ0] at hu_ξ0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero] at hu_ξ0
    exact (mul_eq_zero.mp hu_ξ0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hv0 : v 0 = 0 := by
    rw [p52_complexMinkowskiBilin_explicit, hΛ0] at hv_ξ0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero] at hv_ξ0
    exact (mul_eq_zero.mp hv_ξ0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hu_sq : complexMinkowskiSq u = 0 := by
    dsimp [u]
    rw [complexMinkowskiSq_lorentz_invariant, ← p52_complexMinkowskiBilin_self]
    have hl : complexMinkowskiBilin (ξ₁ - ξ₀) (ξ₁ - ξ₀) =
        complexMinkowskiBilin ξ₁ ξ₁ - 2 * complexMinkowskiBilin ξ₀ ξ₁ +
          complexMinkowskiBilin ξ₀ ξ₀ := by
      repeat rw [p52_complexMinkowskiBilin_explicit]
      simp only [Pi.sub_apply]; ring
    rw [hl, hg_entries 1 1, hg_entries 0 1, hg_entries 0 0]
    ring
  have hv_sq : complexMinkowskiSq v = 0 := by
    dsimp [v]
    rw [complexMinkowskiSq_lorentz_invariant]
    have hl : complexMinkowskiSq (ξ₂ - ξ₀) =
        complexMinkowskiBilin ξ₂ ξ₂ - 2 * complexMinkowskiBilin ξ₀ ξ₂ +
          complexMinkowskiBilin ξ₀ ξ₀ := by
      rw [complexMinkowskiSq_explicit]
      repeat rw [p52_complexMinkowskiBilin_explicit]
      simp only [Pi.sub_apply]; ring
    rw [hl, hg_entries 2 2, hg_entries 0 2, hg_entries 0 0]
    ring
  have huv_bil : complexMinkowskiBilin u v = 0 := by
    dsimp [u, v]
    rw [p52_complexMinkowskiBilin_lorentz_invariant]
    have hl : complexMinkowskiBilin (ξ₁ - ξ₀) (ξ₂ - ξ₀) =
        complexMinkowskiBilin ξ₁ ξ₂ - complexMinkowskiBilin ξ₀ ξ₁ -
          complexMinkowskiBilin ξ₀ ξ₂ + complexMinkowskiBilin ξ₀ ξ₀ := by
      repeat rw [p52_complexMinkowskiBilin_explicit]
      simp only [Pi.sub_apply]; ring
    rw [hl, hg_entries 1 2, hg_entries 0 1, hg_entries 0 2, hg_entries 0 0]
    ring
  let u₃ : Fin 3 → ℂ := fun k => u k.succ
  let v₃ : Fin 3 → ℂ := fun k => v k.succ
  have hu₃ : u₃ 0 ^ 2 + u₃ 1 ^ 2 + u₃ 2 ^ 2 = 0 := by
    have hex := complexMinkowskiSq_explicit u
    rw [hu_sq, hu0] at hex
    dsimp [u₃]; linear_combination hex
  have hv₃ : v₃ 0 ^ 2 + v₃ 1 ^ 2 + v₃ 2 ^ 2 = 0 := by
    have hex := complexMinkowskiSq_explicit v
    rw [hv_sq, hv0] at hex
    dsimp [v₃]; linear_combination hex
  have huv₃ : u₃ 0 * v₃ 0 + u₃ 1 * v₃ 1 + u₃ 2 * v₃ 2 = 0 := by
    have hex := p52_complexMinkowskiBilin_explicit u v
    rw [huv_bil, hu0, hv0] at hex
    dsimp [u₃, v₃]; linear_combination hex
  obtain ⟨a, b, hab, hcomb₃⟩ := p52_complex_vec3_isotropic_dep hu₃ hv₃ huv₃
  have hcomb_uv : a • u + b • v = 0 := by
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · simp [hu0, hv0]
    · exact congrFun hcomb₃ 0
    · exact congrFun hcomb₃ 1
    · exact congrFun hcomb₃ 2
  have hcomb_z : a • (ξ₁ - ξ₀) + b • (ξ₂ - ξ₀) = 0 := by
    have hact : Λ • (a • (ξ₁ - ξ₀) + b • (ξ₂ - ξ₀)) = 0 := by
      change G *ᵥ (a • (ξ₁ - ξ₀) + b • (ξ₂ - ξ₀)) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact hcomb_uv
    have hinv : Λ⁻¹.val.val *ᵥ (Λ.val.val *ᵥ (a • (ξ₁ - ξ₀) + b • (ξ₂ - ξ₀))) =
        Λ⁻¹.val.val *ᵥ 0 := congrArg (Λ⁻¹.val.val *ᵥ ·) hact
    have hcancel : Λ⁻¹.val.val * Λ.val.val = 1 := by
      change (Λ⁻¹ * Λ).val.val = (1 : SpecialSpecialComplexLorentzGroup).val.val
      rw [inv_mul_cancel]
    rw [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  let L := p52_isoLinCLM a b
  let q : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ := fun w =>
    a • (diffTuple4 w 1 - diffTuple4 w 0) + b • (diffTuple4 w 2 - diffTuple4 w 0)
  have hq_diff : DifferentiableAt ℂ q z := by
    let da : Fin 3 → (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ := fun idx w => diffTuple4 w idx
    have hda : ∀ idx : Fin 3, DifferentiableAt ℂ (da idx) z := fun idx => by
      rcases p52_fin3_cases idx with rfl | rfl | rfl
      · exact (differentiable_apply 0).differentiableAt.sub
          (differentiable_apply 1).differentiableAt
      · exact (differentiable_apply 1).differentiableAt.sub
          (differentiable_apply 2).differentiableAt
      · exact (differentiable_apply 2).differentiableAt.sub
          (differentiable_apply 3).differentiableAt
    exact ((hda 1).sub (hda 0)).const_smul a |>.add (((hda 2).sub (hda 0)).const_smul b)
  have h_comp_fderiv :
      HasFDerivAt (fun W => L (invariantMap4 (s W))) (0 : (Fin 6 → ℂ) →L[ℂ] ℂ) wCollinear4Inv := by
    have h_eq_fn : (fun W => L (invariantMap4 (s W))) = fun W => complexMinkowskiSq (q (s W)) := by
      ext W
      exact p52_isoLinCLM_invariantMap4 a b (s W)
    rw [h_eq_fn]
    have hsq0 : HasFDerivAt complexMinkowskiSq (0 : (Fin 4 → ℂ) →L[ℂ] ℂ) (q z) := by
      change HasFDerivAt complexMinkowskiSq (0 : (Fin 4 → ℂ) →L[ℂ] ℂ)
        (a • (ξ₁ - ξ₀) + b • (ξ₂ - ξ₀))
      rw [hcomb_z]
      exact p52_hasFDerivAt_complexMinkowskiSq_zero
    have h_qs := hq_diff.hasFDerivAt.comp wCollinear4Inv hs_diff.hasFDerivAt
    have h_res := hsq0.comp wCollinear4Inv h_qs
    rw [ContinuousLinearMap.zero_comp] at h_res
    exact h_res
  have h_ev_L : (fun W => L (invariantMap4 (s W))) =ᶠ[𝓝 wCollinear4Inv] L :=
    hs_eq.mono fun W hW => by dsimp; rw [hW]
  have h_L_fderiv : HasFDerivAt L (0 : (Fin 6 → ℂ) →L[ℂ] ℂ) wCollinear4Inv :=
    h_comp_fderiv.congr_of_eventuallyEq h_ev_L.symm
  have hL_eq0 : L = 0 := (L.hasFDerivAt (x := wCollinear4Inv)).unique h_L_fderiv
  exact p52_isoLinCLM_ne_zero hab hL_eq0

lemma p52_vec4_proj (a b c d : ℂ) :
    (![a, b, c, d] : Fin 4 → ℂ) 0 = a ∧ (![a, b, c, d] : Fin 4 → ℂ) 1 = b ∧
      (![a, b, c, d] : Fin 4 → ℂ) 2 = c ∧ (![a, b, c, d] : Fin 4 → ℂ) 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma p52_complexLorentz_mul_smul (Λ₁ Λ₂ : SpecialSpecialComplexLorentzGroup)
    (v : Fin 4 → ℂ) : (Λ₁ * Λ₂) • v = Λ₁ • (Λ₂ • v) := by
  change (Λ₁.val.val * Λ₂.val.val) *ᵥ v = Λ₁.val.val *ᵥ (Λ₂.val.val *ᵥ v)
  exact (Matrix.mulVec_mulVec _ _ _).symm

lemma p52_complexLorentz_inv_smul_smul (Λ : SpecialSpecialComplexLorentzGroup)
    (v : Fin 4 → ℂ) : Λ⁻¹ • (Λ • v) = v := by
  change Λ⁻¹.val.val *ᵥ (Λ.val.val *ᵥ v) = v
  rw [Matrix.mulVec_mulVec]
  have hmul : Λ⁻¹.val.val * Λ.val.val = 1 := congrArg (fun g => g.val.val) (inv_mul_cancel Λ)
  rw [hmul, Matrix.one_mulVec]

lemma p52_complexLorentz_smul_inv_smul (Λ : SpecialSpecialComplexLorentzGroup)
    (v : Fin 4 → ℂ) : Λ • (Λ⁻¹ • v) = v := by
  change Λ.val.val *ᵥ (Λ⁻¹.val.val *ᵥ v) = v
  rw [Matrix.mulVec_mulVec]
  have hmul : Λ.val.val * Λ⁻¹.val.val = 1 := congrArg (fun g => g.val.val) (mul_inv_cancel Λ)
  rw [hmul, Matrix.one_mulVec]

lemma p52_complexLorentz_one_smul (v : Fin 4 → ℂ) :
    (1 : SpecialSpecialComplexLorentzGroup) • v = v := by
  change (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v = v
  exact Matrix.one_mulVec v

lemma p52_complexLorentz_smul_zero (Λ : SpecialSpecialComplexLorentzGroup) :
    Λ • (0 : Fin 4 → ℂ) = 0 := by
  change Λ.val.val *ᵥ 0 = 0
  exact Matrix.mulVec_zero _

private lemma p52_minkowskiInner_real_lt_zero {n : Fin 4 → ℂ}
    (hn_ne : n ≠ 0) (hn_sq : complexMinkowskiSq n = 0)
    {ξ : Fin 4 → ℂ} (hξ : ξ ∈ forward_tube) (hnξ : complexMinkowskiBilin n ξ = 0) :
    let a : Fin 4 → ℝ := fun μ => (n μ).re
    let b : Fin 4 → ℝ := fun μ => (n μ).im
    minkowskiInner a a < 0 ∧ minkowskiInner b b = minkowskiInner a a ∧ minkowskiInner a b = 0 := by
  let a : Fin 4 → ℝ := fun μ => (n μ).re
  let b : Fin 4 → ℝ := fun μ => (n μ).im
  have hre_sq : minkowskiInner a a - minkowskiInner b b = 0 := by
    have h0 := congrArg Complex.re hn_sq
    rw [complexMinkowskiSq_explicit] at h0
    rw [minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [Complex.sub_re, Complex.zero_re, sq, Complex.mul_re] at h0
    dsimp [a, b]
    linarith
  have him_sq : minkowskiInner a b = 0 := by
    have h0 := congrArg Complex.im hn_sq
    rw [complexMinkowskiSq_explicit] at h0
    rw [minkowskiInner_explicit]
    simp only [Complex.sub_im, Complex.zero_im, sq, Complex.mul_im] at h0
    dsimp [a, b]
    linarith
  have h_bb_eq : minkowskiInner b b = minkowskiInner a a := by linarith
  have h_not_pos : ¬ 0 < minkowskiInner a a := by
    intro hpos
    have hposb : 0 < minkowskiInner b b := by linarith
    rw [minkowskiInner_explicit] at hpos hposb him_sq
    have hcs := sq_nonneg (a 1 * b 2 - a 2 * b 1)
    have hcs2 := sq_nonneg (a 1 * b 3 - a 3 * b 1)
    have hcs3 := sq_nonneg (a 2 * b 3 - a 3 * b 2)
    have ha0 : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 < a 0 ^ 2 := by linarith
    have hb0 : b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 < b 0 ^ 2 := by linarith
    have ha_nn : 0 ≤ a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by positivity
    have h_prod : (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) <
        a 0 ^ 2 * b 0 ^ 2 := by nlinarith
    have hid : (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 +
        ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 1 * b 3 - a 3 * b 1) ^ 2 +
          (a 2 * b 3 - a 3 * b 2) ^ 2) =
        (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) := by ring
    have heq : a 0 * b 0 = a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by linarith
    have heq_sq : (a 0 * b 0) ^ 2 = (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 := by rw [heq]
    have hsq0 : (a 0 * b 0) ^ 2 = a 0 ^ 2 * b 0 ^ 2 := by ring
    linarith
  have h_ne_zero : minkowskiInner a a ≠ 0 := by
    intro haa0
    have hbb0 : minkowskiInner b b = 0 := by rw [h_bb_eq, haa0]
    let τ : Fin 4 → ℝ := fun μ => (ξ μ).re
    let η : Fin 4 → ℝ := fun μ => -(ξ μ).im
    have hη0 : 0 < η 0 := hξ.1
    have hη_sq : η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 < η 0 ^ 2 := by
      have h2 := hξ.2
      rw [minkowskiInner_explicit] at h2
      dsimp [η]
      linarith
    have h_bil_re : minkowskiInner a τ + minkowskiInner b η = 0 := by
      have h0 := congrArg Complex.re hnξ
      rw [p52_complexMinkowskiBilin_explicit] at h0
      rw [minkowskiInner_explicit, minkowskiInner_explicit]
      simp only [Complex.sub_re, Complex.mul_re, Complex.zero_re] at h0
      dsimp [a, b, τ, η]
      linarith
    have h_bil_im : minkowskiInner b τ - minkowskiInner a η = 0 := by
      have h0 := congrArg Complex.im hnξ
      rw [p52_complexMinkowskiBilin_explicit] at h0
      rw [minkowskiInner_explicit, minkowskiInner_explicit]
      simp only [Complex.sub_im, Complex.mul_im, Complex.zero_im] at h0
      dsimp [a, b, τ, η]
      linarith
    have h_prop : a 0 * b 1 = a 1 * b 0 ∧ a 0 * b 2 = a 2 * b 0 ∧ a 0 * b 3 = a 3 * b 0 := by
      have h1 := haa0
      have h2 := hbb0
      have h3 := him_sq
      rw [minkowskiInner_explicit] at h1 h2 h3
      have hsum : (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
          (a 0 * b 3 - a 3 * b 0) ^ 2 = 0 := by
        have haq : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = a 0 ^ 2 := by linarith
        have hbq : b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = b 0 ^ 2 := by linarith
        have habq : a 1 * b 1 + a 2 * b 2 + a 3 * b 3 = a 0 * b 0 := by linarith
        calc
          (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
              (a 0 * b 3 - a 3 * b 0) ^ 2
              = a 0 ^ 2 * (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) -
                  2 * a 0 * b 0 * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) +
                  b 0 ^ 2 * (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) := by ring
          _ = a 0 ^ 2 * b 0 ^ 2 - 2 * a 0 * b 0 * (a 0 * b 0) + b 0 ^ 2 * a 0 ^ 2 := by
                rw [haq, hbq, habq]
          _ = 0 := by ring
      have hs1 := sq_nonneg (a 0 * b 1 - a 1 * b 0)
      have hs2 := sq_nonneg (a 0 * b 2 - a 2 * b 0)
      have hs3 := sq_nonneg (a 0 * b 3 - a 3 * b 0)
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
    by_cases ha0 : a 0 = 0
    · have ha_all : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
        have h1 := haa0
        rw [minkowskiInner_explicit, ha0] at h1
        have hs1 := sq_nonneg (a 1)
        have hs2 := sq_nonneg (a 2)
        have hs3 := sq_nonneg (a 3)
        exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
          sq_eq_zero_iff.mp (by linarith)⟩
      have hb0_ne : b 0 ≠ 0 := by
        intro hb0
        have hb_all : b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 0 := by
          have h2 := hbb0
          rw [minkowskiInner_explicit, hb0] at h2
          have hs1 := sq_nonneg (b 1)
          have hs2 := sq_nonneg (b 2)
          have hs3 := sq_nonneg (b 3)
          exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
            sq_eq_zero_iff.mp (by linarith)⟩
        apply hn_ne
        ext μ
        rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
          exact Complex.ext (by simp [a, ha0, ha_all]) (by simp [b, hb0, hb_all])
      have haη : minkowskiInner a η = 0 := by
        rw [minkowskiInner_explicit, ha0, ha_all.1, ha_all.2.1, ha_all.2.2]; ring
      have haτ : minkowskiInner a τ = 0 := by
        rw [minkowskiInner_explicit, ha0, ha_all.1, ha_all.2.1, ha_all.2.2]; ring
      have hbη : minkowskiInner b η = 0 := by linarith
      rw [minkowskiInner_explicit] at hbb0 hbη
      have hb_cs : (b 1 * η 1 + b 2 * η 2 + b 3 * η 3) ^ 2 ≤
          (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := by
        have h12 := sq_nonneg (b 1 * η 2 - b 2 * η 1)
        have h13 := sq_nonneg (b 1 * η 3 - b 3 * η 1)
        have h23 := sq_nonneg (b 2 * η 3 - b 3 * η 2)
        have hid : (b 1 * η 1 + b 2 * η 2 + b 3 * η 3) ^ 2 +
            ((b 1 * η 2 - b 2 * η 1) ^ 2 + (b 1 * η 3 - b 3 * η 1) ^ 2 +
              (b 2 * η 3 - b 3 * η 2) ^ 2) =
            (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := by ring
        linarith
      have hb0_sq_pos : 0 < b 0 ^ 2 := sq_pos_of_ne_zero hb0_ne
      have hbq : b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = b 0 ^ 2 := by
        have h0s : b 0 * b 0 = b 0 ^ 2 := (sq _).symm
        have h1s : b 1 * b 1 = b 1 ^ 2 := (sq _).symm
        have h2s : b 2 * b 2 = b 2 ^ 2 := (sq _).symm
        have h3s : b 3 * b 3 = b 3 ^ 2 := (sq _).symm
        linarith
      have hbη_eq : b 0 * η 0 = b 1 * η 1 + b 2 * η 2 + b 3 * η 3 := by linarith
      have hb_lt : b 0 ^ 2 * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) < b 0 ^ 2 * η 0 ^ 2 :=
        mul_lt_mul_of_pos_left hη_sq hb0_sq_pos
      have hb_sq : (b 0 * η 0) ^ 2 = (b 1 * η 1 + b 2 * η 2 + b 3 * η 3) ^ 2 := by rw [hbη_eq]
      have hb_pow : (b 0 * η 0) ^ 2 = b 0 ^ 2 * η 0 ^ 2 := by ring
      rw [hbq] at hb_cs
      linarith
    · have ha0_sq_pos : 0 < a 0 ^ 2 := sq_pos_of_ne_zero ha0
      have h_scale_η : a 0 * minkowskiInner b η = b 0 * minkowskiInner a η := by
        repeat rw [minkowskiInner_explicit]
        dsimp [η]
        linear_combination (ξ 1).im * h_prop.1 + (ξ 2).im * h_prop.2.1 +
          (ξ 3).im * h_prop.2.2
      have h_scale_τ : a 0 * minkowskiInner b τ = b 0 * minkowskiInner a τ := by
        repeat rw [minkowskiInner_explicit]
        dsimp [τ]
        linear_combination -((ξ 1).re) * h_prop.1 - ((ξ 2).re) * h_prop.2.1 -
          ((ξ 3).re) * h_prop.2.2
      have haη_eq : (a 0 ^ 2 + b 0 ^ 2) * minkowskiInner a η = 0 := by
        linear_combination (-a 0 ^ 2) * h_bil_im + (a 0 * b 0) * h_bil_re +
          a 0 * h_scale_τ - b 0 * h_scale_η
      have haη : minkowskiInner a η = 0 :=
        (mul_eq_zero.mp haη_eq).resolve_left (by positivity)
      rw [minkowskiInner_explicit] at haa0 haη
      have ha_cs : (a 1 * η 1 + a 2 * η 2 + a 3 * η 3) ^ 2 ≤
          (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := by
        have h12 := sq_nonneg (a 1 * η 2 - a 2 * η 1)
        have h13 := sq_nonneg (a 1 * η 3 - a 3 * η 1)
        have h23 := sq_nonneg (a 2 * η 3 - a 3 * η 2)
        have hid : (a 1 * η 1 + a 2 * η 2 + a 3 * η 3) ^ 2 +
            ((a 1 * η 2 - a 2 * η 1) ^ 2 + (a 1 * η 3 - a 3 * η 1) ^ 2 +
              (a 2 * η 3 - a 3 * η 2) ^ 2) =
            (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := by ring
        linarith
      have haq : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = a 0 ^ 2 := by
        have h0s : a 0 * a 0 = a 0 ^ 2 := (sq _).symm
        have h1s : a 1 * a 1 = a 1 ^ 2 := (sq _).symm
        have h2s : a 2 * a 2 = a 2 ^ 2 := (sq _).symm
        have h3s : a 3 * a 3 = a 3 ^ 2 := (sq _).symm
        linarith
      have haη_eq' : a 0 * η 0 = a 1 * η 1 + a 2 * η 2 + a 3 * η 3 := by linarith
      have ha_lt : a 0 ^ 2 * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) < a 0 ^ 2 * η 0 ^ 2 :=
        mul_lt_mul_of_pos_left hη_sq ha0_sq_pos
      have ha_sq : (a 0 * η 0) ^ 2 = (a 1 * η 1 + a 2 * η 2 + a 3 * η 3) ^ 2 := by rw [haη_eq']
      have ha_pow : (a 0 * η 0) ^ 2 = a 0 ^ 2 * η 0 ^ 2 := by ring
      rw [haq] at ha_cs
      linarith
  exact ⟨lt_of_le_of_ne (not_lt.mp h_not_pos) h_ne_zero, h_bb_eq, him_sq⟩

private lemma p52_real_reduce_spacelike (u : Fin 4 → ℝ) (hu : minkowskiInner u u = -1) :
    ∃ G : Matrix (Fin 4) (Fin 4) ℝ, RealGivens.IsRealGivens G ∧ G *ᵥ u = ![0, 0, 1, 0] := by
  obtain ⟨c1, s1, hc1, hs1, _⟩ := RealGivens.reduce_v2_to_0 (u 0) (u 1) (u 2) (u 3)
  let G1 := RealGivens.givens_xy c1 s1
  have hG1 : RealGivens.IsRealGivens G1 := RealGivens.IsRealGivens.xy c1 s1 hc1
  let u1 := G1 *ᵥ u
  have hu1_0 : u1 0 = u 0 := by dsimp [u1, G1]; rw [RealGivens.givens_xy_mulVec]; rfl
  have hu1_1 : u1 1 = c1 * u 1 - s1 * u 2 := by
    dsimp [u1, G1]; rw [RealGivens.givens_xy_mulVec]; rfl
  have hu1_2 : u1 2 = 0 := by dsimp [u1, G1]; rw [RealGivens.givens_xy_mulVec]; exact hs1
  have hu1_3 : u1 3 = u 3 := by dsimp [u1, G1]; rw [RealGivens.givens_xy_mulVec]; rfl
  obtain ⟨c2, s2, hc2, hs2, _⟩ := RealGivens.reduce_v3_to_0 (u1 0) (u1 1) (u1 3)
  let G2 := RealGivens.givens_zx c2 s2
  have hG2 : RealGivens.IsRealGivens G2 := RealGivens.IsRealGivens.zx c2 s2 hc2
  let u2 := G2 *ᵥ u1
  have hu2_2 : u2 2 = 0 := by
    dsimp [u2, G2]; rw [RealGivens.givens_zx_mulVec]; exact hu1_2
  have hu2_3 : u2 3 = 0 := by dsimp [u2, G2]; rw [RealGivens.givens_zx_mulVec]; exact hs2
  have hu2_inn : u2 0 ^ 2 - u2 1 ^ 2 = -1 := by
    have hP1 := RealGivens.IsRealGivens_preserves_mass_shell hG1 u
    have hP2 := RealGivens.IsRealGivens_preserves_mass_shell hG2 u1
    rw [minkowskiInner_explicit] at hu
    have h_eq : u2 0 ^ 2 - (u2 1 ^ 2 + u2 2 ^ 2 + u2 3 ^ 2) = -1 := by
      dsimp [u2, u1]
      rw [hP2, hP1]
      linear_combination hu
    rw [hu2_2, hu2_3] at h_eq
    linear_combination h_eq
  let σ : ℝ := if 0 ≤ u2 1 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_pos : 0 < σ * u2 1 := by
    have h1 : 1 ≤ u2 1 ^ 2 := by linarith [sq_nonneg (u2 0)]
    dsimp [σ]
    split_ifs with hle
    · rw [one_mul]; nlinarith
    · push Not at hle; nlinarith
  let c3 := σ * u2 1
  let s3 := σ * u2 0
  have hc3 : c3 ^ 2 - s3 ^ 2 = 1 := by
    dsimp [c3, s3]
    calc (σ * u2 1) ^ 2 - (σ * u2 0) ^ 2 = σ ^ 2 * (u2 1 ^ 2 - u2 0 ^ 2) := by ring
      _ = 1 * 1 := by rw [hσ_sq]; linear_combination -hu2_inn
      _ = 1 := by ring
  let G3 := RealGivens.givens_t_x c3 s3
  have hG3 : RealGivens.IsRealGivens G3 := RealGivens.IsRealGivens.tx c3 s3 hc3 hσ_pos
  let u3 := G3 *ᵥ u2
  have hu3_0 : u3 0 = 0 := by
    dsimp [u3, G3]; rw [RealGivens.givens_t_x_mulVec]
    change c3 * u2 0 - s3 * u2 1 = 0
    dsimp [c3, s3]; ring
  have hu3_1 : u3 1 = σ := by
    dsimp [u3, G3]; rw [RealGivens.givens_t_x_mulVec]
    change -s3 * u2 0 + c3 * u2 1 = σ
    dsimp [c3, s3]
    calc -(σ * u2 0) * u2 0 + (σ * u2 1) * u2 1 = σ * (u2 1 ^ 2 - u2 0 ^ 2) := by ring
      _ = σ * 1 := by linear_combination σ * (-hu2_inn)
      _ = σ := by ring
  have hu3_2 : u3 2 = 0 := by dsimp [u3, G3]; rw [RealGivens.givens_t_x_mulVec]; exact hu2_2
  have hu3_3 : u3 3 = 0 := by dsimp [u3, G3]; rw [RealGivens.givens_t_x_mulVec]; exact hu2_3
  let G4 := RealGivens.givens_xy 0 σ
  have hG4 : RealGivens.IsRealGivens G4 :=
    RealGivens.IsRealGivens.xy 0 σ (by rw [zero_pow (by decide), zero_add, hσ_sq])
  refine ⟨G4 * (G3 * (G2 * G1)), RealGivens.IsRealGivens.mul hG4
    (RealGivens.IsRealGivens.mul hG3 (RealGivens.IsRealGivens.mul hG2 hG1)), ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change G4 *ᵥ u3 = ![0, 0, 1, 0]
  dsimp [G4]
  rw [RealGivens.givens_xy_mulVec, hu3_0, hu3_1, hu3_2, hu3_3]
  have hσ_mul : σ * σ = 1 := by linear_combination hσ_sq
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, hσ_mul]

private lemma p52_real_reduce_spacelike_e3 (v : Fin 4 → ℝ) (hv2 : v 2 = 0)
    (hv : minkowskiInner v v = -1) :
    ∃ G : Matrix (Fin 4) (Fin 4) ℝ, RealGivens.IsRealGivens G ∧
      G *ᵥ ![0, 0, 1, 0] = ![0, 0, 1, 0] ∧ G *ᵥ v = ![0, 0, 0, 1] := by
  obtain ⟨c1, s1, hc1, hs1, _⟩ := RealGivens.reduce_v3_to_0 (v 0) (v 1) (v 3)
  let G1 := RealGivens.givens_zx c1 s1
  have hG1 : RealGivens.IsRealGivens G1 := RealGivens.IsRealGivens.zx c1 s1 hc1
  let v1 := G1 *ᵥ v
  have hv1_2 : v1 2 = 0 := by dsimp [v1, G1]; rw [RealGivens.givens_zx_mulVec]; exact hv2
  have hv1_3 : v1 3 = 0 := by dsimp [v1, G1]; rw [RealGivens.givens_zx_mulVec]; exact hs1
  have hv1_inn : v1 0 ^ 2 - v1 1 ^ 2 = -1 := by
    have hP1 := RealGivens.IsRealGivens_preserves_mass_shell hG1 v
    rw [minkowskiInner_explicit] at hv
    have h_eq : v1 0 ^ 2 - (v1 1 ^ 2 + v1 2 ^ 2 + v1 3 ^ 2) = -1 := by
      dsimp [v1]; rw [hP1]; linear_combination hv
    rw [hv1_2, hv1_3] at h_eq
    linear_combination h_eq
  let σ : ℝ := if 0 ≤ v1 1 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_pos : 0 < σ * v1 1 := by
    have h1 : 1 ≤ v1 1 ^ 2 := by linarith [sq_nonneg (v1 0)]
    dsimp [σ]
    split_ifs with hle
    · rw [one_mul]; nlinarith
    · push Not at hle; nlinarith
  let c2 := σ * v1 1
  let s2 := σ * v1 0
  have hc2 : c2 ^ 2 - s2 ^ 2 = 1 := by
    dsimp [c2, s2]
    calc (σ * v1 1) ^ 2 - (σ * v1 0) ^ 2 = σ ^ 2 * (v1 1 ^ 2 - v1 0 ^ 2) := by ring
      _ = 1 * 1 := by rw [hσ_sq]; linear_combination -hv1_inn
      _ = 1 := by ring
  let G2 := RealGivens.givens_t_x c2 s2
  have hG2 : RealGivens.IsRealGivens G2 := RealGivens.IsRealGivens.tx c2 s2 hc2 hσ_pos
  let v2 := G2 *ᵥ v1
  have hv2_0 : v2 0 = 0 := by
    dsimp [v2, G2]; rw [RealGivens.givens_t_x_mulVec]
    change c2 * v1 0 - s2 * v1 1 = 0; dsimp [c2, s2]; ring
  have hv2_1 : v2 1 = σ := by
    dsimp [v2, G2]; rw [RealGivens.givens_t_x_mulVec]
    change -s2 * v1 0 + c2 * v1 1 = σ; dsimp [c2, s2]
    calc -(σ * v1 0) * v1 0 + (σ * v1 1) * v1 1 = σ * (v1 1 ^ 2 - v1 0 ^ 2) := by ring
      _ = σ * 1 := by linear_combination σ * (-hv1_inn)
      _ = σ := by ring
  have hv2_2 : v2 2 = 0 := by dsimp [v2, G2]; rw [RealGivens.givens_t_x_mulVec]; exact hv1_2
  have hv2_3 : v2 3 = 0 := by dsimp [v2, G2]; rw [RealGivens.givens_t_x_mulVec]; exact hv1_3
  let G3 := RealGivens.givens_zx 0 (-σ)
  have hG3 : RealGivens.IsRealGivens G3 :=
    RealGivens.IsRealGivens.zx 0 (-σ) (by rw [zero_pow (by decide), zero_add, neg_sq, hσ_sq])
  refine ⟨G3 * (G2 * G1),
    RealGivens.IsRealGivens.mul hG3 (RealGivens.IsRealGivens.mul hG2 hG1), ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h_fix : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (c s : ℝ),
        M = RealGivens.givens_zx c s → M *ᵥ ![0, 0, 1, 0] = ![0, 0, 1, 0] := by
      rintro M c s rfl
      rw [RealGivens.givens_zx_mulVec]
      ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    have h_fix_tx : ∀ c s : ℝ,
        RealGivens.givens_t_x c s *ᵥ ![0, 0, 1, 0] = ![0, 0, 1, 0] := by
      intro c s
      rw [RealGivens.givens_t_x_mulVec]
      ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    rw [h_fix G1 c1 s1 rfl, h_fix_tx c2 s2, h_fix G3 0 (-σ) rfl]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change G3 *ᵥ v2 = ![0, 0, 0, 1]
    dsimp [G3]
    rw [RealGivens.givens_zx_mulVec, hv2_0, hv2_1, hv2_2, hv2_3]
    have hσ_mul : σ * σ = 1 := by linear_combination hσ_sq
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, hσ_mul]

private lemma p52_realGivens_complex_smul (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : RealGivens.IsRealGivens G) (v : Fin 4 → ℂ) :
    (real_to_complex_lorentz (real_givens_pol G hG)) • v =
      (RingHom.mapMatrix (algebraMap ℝ ℂ) G) *ᵥ v := rfl

theorem exists_real_lorentz_null_canonical {n : Fin 4 → ℂ}
    (hn_ne : n ≠ 0) (hn_sq : complexMinkowskiSq n = 0)
    (hξ : ∃ ξ ∈ forward_tube, complexMinkowskiBilin n ξ = 0) :
    ∃ (R : ProperOrthochronousLorentzGroup) (r : ℝ), 0 < r ∧
      (real_to_complex_lorentz R) • n = ![(0 : ℂ), 0, (r : ℂ), (r : ℂ) * Complex.I] := by
  rcases hξ with ⟨ξ, hξ_ft, hnξ⟩
  have hreal := p52_minkowskiInner_real_lt_zero hn_ne hn_sq hξ_ft hnξ
  let a : Fin 4 → ℝ := fun μ => (n μ).re
  let b : Fin 4 → ℝ := fun μ => (n μ).im
  have haa_neg : minkowskiInner a a < 0 := hreal.1
  have hbb_eq : minkowskiInner b b = minkowskiInner a a := hreal.2.1
  have hab_eq : minkowskiInner a b = 0 := hreal.2.2
  let r : ℝ := Real.sqrt (-minkowskiInner a a)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = -minkowskiInner a a := Real.sq_sqrt (by linarith)
  let e : Fin 4 → ℝ := r⁻¹ • a
  let f : Fin 4 → ℝ := r⁻¹ • b
  have hee : minkowskiInner e e = -1 := by
    have haa : a 0 ^ 2 - (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) = -(r ^ 2) := by
      have h0 : minkowskiInner a a = -(r ^ 2) := by linarith
      rw [minkowskiInner_explicit] at h0
      linear_combination h0
    rw [minkowskiInner_explicit]
    dsimp [e, Pi.smul_apply, smul_eq_mul]
    calc r⁻¹ * a 0 * (r⁻¹ * a 0) - r⁻¹ * a 1 * (r⁻¹ * a 1) -
          r⁻¹ * a 2 * (r⁻¹ * a 2) - r⁻¹ * a 3 * (r⁻¹ * a 3)
        = (a 0 ^ 2 - (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2)) / r ^ 2 := by ring
      _ = -(r ^ 2) / r ^ 2 := by rw [haa]
      _ = -1 := by field_simp [hr_ne]
  have hff : minkowskiInner f f = -1 := by
    have hbb : b 0 ^ 2 - (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) = -(r ^ 2) := by
      have h0 : minkowskiInner b b = -(r ^ 2) := by linarith
      rw [minkowskiInner_explicit] at h0
      linear_combination h0
    rw [minkowskiInner_explicit]
    dsimp [f, Pi.smul_apply, smul_eq_mul]
    calc r⁻¹ * b 0 * (r⁻¹ * b 0) - r⁻¹ * b 1 * (r⁻¹ * b 1) -
          r⁻¹ * b 2 * (r⁻¹ * b 2) - r⁻¹ * b 3 * (r⁻¹ * b 3)
        = (b 0 ^ 2 - (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2)) / r ^ 2 := by ring
      _ = -(r ^ 2) / r ^ 2 := by rw [hbb]
      _ = -1 := by field_simp [hr_ne]
  have hef : minkowskiInner e f = 0 := by
    rw [minkowskiInner_explicit] at hab_eq ⊢
    dsimp [e, f, Pi.smul_apply, smul_eq_mul]
    calc r⁻¹ * a 0 * (r⁻¹ * b 0) - r⁻¹ * a 1 * (r⁻¹ * b 1) -
          r⁻¹ * a 2 * (r⁻¹ * b 2) - r⁻¹ * a 3 * (r⁻¹ * b 3)
        = (r⁻¹) ^ 2 * (a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3) := by ring
      _ = (r⁻¹) ^ 2 * 0 := by rw [hab_eq]
      _ = 0 := by ring
  obtain ⟨G1, hG1, hG1_e⟩ := p52_real_reduce_spacelike e hee
  let f' := G1 *ᵥ f
  have hG1_metric := (is_real_givens_proper G1 hG1).1
  have hff' : minkowskiInner f' f' = -1 := by
    dsimp [f']; rw [minkowskiInner_mulVec_eq G1 hG1_metric f f, hff]
  have hf'_2 : f' 2 = 0 := by
    have h_inn : minkowskiInner (G1 *ᵥ e) f' = 0 := by
      dsimp [f']; rw [minkowskiInner_mulVec_eq G1 hG1_metric e f, hef]
    rw [hG1_e, minkowskiInner_explicit] at h_inn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h_inn
    linarith
  obtain ⟨G2, hG2, hG2_fix, hG2_f'⟩ := p52_real_reduce_spacelike_e3 f' hf'_2 hff'
  let G := G2 * G1
  have hG : RealGivens.IsRealGivens G := RealGivens.IsRealGivens.mul hG2 hG1
  let R := real_givens_pol G hG
  refine ⟨R, r, hr_pos, ?_⟩
  have hGe : G *ᵥ e = ![0, 0, 1, 0] := by
    dsimp [G]; rw [← Matrix.mulVec_mulVec, hG1_e, hG2_fix]
  have hGf : G *ᵥ f = ![0, 0, 0, 1] := by
    dsimp [G]; rw [← Matrix.mulVec_mulVec]; exact hG2_f'
  have hGa : G *ᵥ a = r • ![0, 0, 1, 0] := by
    have ha_eq : a = r • e := by
      ext μ; dsimp [e, Pi.smul_apply, smul_eq_mul]; rw [mul_inv_cancel_left₀ hr_ne]
    rw [ha_eq, Matrix.mulVec_smul, hGe]
  have hGb : G *ᵥ b = r • ![0, 0, 0, 1] := by
    have hb_eq : b = r • f := by
      ext μ; dsimp [f, Pi.smul_apply, smul_eq_mul]; rw [mul_inv_cancel_left₀ hr_ne]
    rw [hb_eq, Matrix.mulVec_smul, hGf]
  rw [p52_realGivens_complex_smul G hG n]
  have hn_decomp : n = (fun μ => (a μ : ℂ)) + Complex.I • (fun μ => (b μ : ℂ)) := by
    ext μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Complex.re_add_im (n μ)).symm.trans (by ring)
  rw [hn_decomp, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hc_vec : ∀ v : Fin 4 → ℝ,
      (RingHom.mapMatrix (algebraMap ℝ ℂ) G) *ᵥ (fun μ => (v μ : ℂ)) =
        fun μ => ((G *ᵥ v) μ : ℂ) := by
    intro v; ext μ
    have hAlg : ∀ x : ℝ, (algebraMap ℝ ℂ) x = (x : ℂ) := fun _ => rfl
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      hAlg, Fin.sum_univ_four]
    push_cast
    rfl
  rw [hc_vec a, hc_vec b, hGa, hGb]
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm]

def p52_drop23Vec (v : Fin 4 → ℂ) : Fin 4 → ℂ := ![v 0, v 1, 0, 0]

def p52_drop23 (z : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i => p52_drop23Vec (z i)

lemma p52_drop23_mem_forwardTube4 {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 4) :
    p52_drop23 z ∈ forward_tube_n 4 := by
  intro i hi
  have hzi := hz i hi
  refine ⟨hzi.1, ?_⟩
  have h_pos := hzi.2
  rw [minkowskiInner_explicit] at h_pos ⊢
  simp only [Pi.sub_apply, Complex.sub_im] at h_pos ⊢
  dsimp [p52_drop23, p52_drop23Vec]
  have hsq2 : 0 ≤ (-(z i 2).im + (z ⟨i.val + 1, hi⟩ 2).im) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (-(z i 3).im + (z ⟨i.val + 1, hi⟩ 3).im) ^ 2 := sq_nonneg _
  linarith

lemma p52_gramMatrix4_eq_of_diffs (z w : Fin 4 → Fin 4 → ℂ) :
    (∀ a b : Fin 3,
      complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) =
        complexMinkowskiBilin (diffTuple4 w a) (diffTuple4 w b)) →
    invariantMap4 z = invariantMap4 w := by
  intro h
  ext k
  rcases p52_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero, invariantMap4_apply_zero,
      ← p52_complexMinkowskiBilin_self, ← p52_complexMinkowskiBilin_self]
    exact h 0 0
  · rw [invariantMap4_apply_one, invariantMap4_apply_one,
      ← p52_complexMinkowskiBilin_self, ← p52_complexMinkowskiBilin_self]
    exact h 1 1
  · rw [invariantMap4_apply_two, invariantMap4_apply_two,
      ← p52_complexMinkowskiBilin_self, ← p52_complexMinkowskiBilin_self]
    exact h 2 2
  · rw [invariantMap4_apply_three, invariantMap4_apply_three]
    have hs : ∀ x : Fin 4 → Fin 4 → ℂ, x 0 - x 2 = diffTuple4 x 0 + diffTuple4 x 1 := by
      intro x; ext μ; simp [diffTuple4]
    rw [hs z, hs w]
    repeat rw [complexMinkowskiSq_explicit]
    have e0 := h 0 0; have e1 := h 1 1; have e01 := h 0 1
    rw [p52_complexMinkowskiBilin_explicit, p52_complexMinkowskiBilin_explicit] at e0 e1 e01
    simp only [Pi.add_apply]; linear_combination e0 + e1 + 2 * e01
  · rw [invariantMap4_apply_four, invariantMap4_apply_four]
    have hs : ∀ x : Fin 4 → Fin 4 → ℂ, x 1 - x 3 = diffTuple4 x 1 + diffTuple4 x 2 := by
      intro x; ext μ; simp [diffTuple4]
    rw [hs z, hs w]
    repeat rw [complexMinkowskiSq_explicit]
    have e1 := h 1 1; have e2 := h 2 2; have e12 := h 1 2
    rw [p52_complexMinkowskiBilin_explicit, p52_complexMinkowskiBilin_explicit] at e1 e2 e12
    simp only [Pi.add_apply]; linear_combination e1 + e2 + 2 * e12
  · rw [invariantMap4_apply_five, invariantMap4_apply_five]
    have hs : ∀ x : Fin 4 → Fin 4 → ℂ,
        x 0 - x 3 = diffTuple4 x 0 + diffTuple4 x 1 + diffTuple4 x 2 := by
      intro x; ext μ; simp [diffTuple4]
    rw [hs z, hs w]
    repeat rw [complexMinkowskiSq_explicit]
    have e0 := h 0 0; have e1 := h 1 1; have e2 := h 2 2
    have e01 := h 0 1; have e12 := h 1 2; have e02 := h 0 2
    rw [p52_complexMinkowskiBilin_explicit, p52_complexMinkowskiBilin_explicit] at e0 e1 e2
    rw [p52_complexMinkowskiBilin_explicit, p52_complexMinkowskiBilin_explicit] at e01 e12 e02
    simp only [Pi.add_apply]; linear_combination e0 + e1 + e2 + 2 * e01 + 2 * e12 + 2 * e02


end

end QFT
