import QFT.Scattering.HaagRuelle

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix

namespace QFT

noncomputable section

section MatrixIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma starStructure_conj_mul_self {R : HolomorphicLorentzRep ι} (S : StarStructure R) :
    S.C.map star * S.C = 1 :=
  mul_eq_one_comm.mp S.involutive

lemma starStructure_intertwine_rep {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (A : SL2C) :
    S.C * R.rep A = (R.rep A).map star * S.C := by
  have h := S.intertwine A (sl2c_conj A)
  rw [sl2c_conj_conj] at h
  exact h

lemma starStructure_rep_inv_bra_ket {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (A : SL2C) (α δ : ι) :
    (∑ γ : ι, ∑ β : ι, star (R.rep A⁻¹ α γ) * S.C γ β * R.rep A β δ) = S.C α δ := by
  have hmap_eq : ∀ M : Matrix ι ι ℂ, M.map star = M.map (starRingEnd ℂ) := fun _ => rfl
  have hmat : (R.rep A⁻¹).map (starRingEnd ℂ) * (S.C * R.rep A) = S.C := by
    rw [starStructure_intertwine_rep S A, hmap_eq, ← Matrix.mul_assoc]
    have hmul : (R.rep A⁻¹).map (starRingEnd ℂ) * (R.rep A).map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hmul, Matrix.one_mul]
  have hentry := congrArg (fun M : Matrix ι ι ℂ => M α δ) hmat
  dsimp only [Matrix.mul_apply, Matrix.map_apply] at hentry
  simp_rw [Finset.mul_sum, ← mul_assoc, ← Complex.star_def] at hentry
  exact hentry

lemma pctMatrix_conj_mul_C {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {ε : ℂ} (hε : R.HasSpinParity ε) :
    (pctMatrix S).map star * S.C = ε • R.σ (-1, 1) := by
  unfold pctMatrix
  have hmap : (S.C * R.σ (-1, 1)).map star = S.C.map star * (R.σ (-1, 1)).map star := by
    change (S.C * R.σ (-1, 1)).map (starRingEnd ℂ) =
      S.C.map (starRingEnd ℂ) * (R.σ (-1, 1)).map (starRingEnd ℂ)
    exact Matrix.map_mul
  rw [hmap, Matrix.mul_assoc]
  have hint : (R.σ (-1, 1)).map star * S.C = S.C * R.σ (1, -1) := by
    have h := S.intertwine 1 (-1)
    have hcm1 : sl2c_conj (-1 : SL2C) = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2c_conj]
    rw [sl2c_conj_one, hcm1] at h
    exact h.symm
  rw [hint, ← Matrix.mul_assoc, starStructure_conj_mul_self S, Matrix.one_mul]
  have h1m1 : ((1 : SL2C), (-1 : SL2C)) = ((-1 : SL2C), (-1 : SL2C)) * (-1, 1) := by
    ext <;> simp
  rw [h1m1, map_mul, hε.1, Algebra.smul_mul_assoc, Matrix.one_mul]

lemma pctMatrix_conj_mul_self {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {ε : ℂ} (hε : R.HasSpinParity ε) :
    (pctMatrix S).map star * pctMatrix S = ε • (1 : Matrix ι ι ℂ) := by
  have h_assoc : (pctMatrix S).map star * pctMatrix S =
      ((pctMatrix S).map star * S.C) * R.σ (-1, 1) := by
    unfold pctMatrix
    rw [Matrix.mul_assoc]
  rw [h_assoc, pctMatrix_conj_mul_C S hε, Algebra.smul_mul_assoc, ← map_mul]
  have hsq : ((-1 : SL2C), (1 : SL2C)) * (-1, 1) = 1 := by
    ext <;> simp
  rw [hsq, map_one]

lemma pctMatrix_comm_rep {R : HolomorphicLorentzRep ι} (S : StarStructure R) (A : SL2C) :
    (R.rep A).map star * pctMatrix S = pctMatrix S * R.rep A := by
  unfold pctMatrix
  rw [← Matrix.mul_assoc, ← starStructure_intertwine_rep S A, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  change R.σ (A, sl2c_conj A) * R.σ (-1, 1) = R.σ (-1, 1) * R.σ (A, sl2c_conj A)
  rw [← map_mul, ← map_mul]
  have hcomm : (A, sl2c_conj A) * (-1, (1 : SL2C)) = (-1, (1 : SL2C)) * (A, sl2c_conj A) := by
    ext <;> simp
  rw [hcomm]

lemma rep_neg_one_of_hasSpinParity {R : HolomorphicLorentzRep ι} {ε : ℂ}
    (hε : R.HasSpinParity ε) :
    R.rep (-1 : SL2C) = ε • (1 : Matrix ι ι ℂ) := by
  have hcm1 : sl2c_conj (-1 : SL2C) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2c_conj]
  change R.σ (-1, sl2c_conj (-1)) = ε • 1
  rw [hcm1, hε.1]

lemma lorentzOfSL2C_neg_one : lorentzOfSL2C (-1 : SL2C) = 1 := by
  have hstd : stdRep.rep (-1 : SL2C) = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simpa using rep_neg_one_of_hasSpinParity stdRep_spinParity
  rw [stdRep_rep] at hstd
  ext μ ν
  have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M μ ν).re) hstd
  rw [Matrix.one_apply] at hentry ⊢
  by_cases hμν : μ = ν
  · rw [ite_eq_left hμν] at hentry ⊢
    simpa using hentry
  · rw [ite_eq_right hμν] at hentry ⊢
    simpa using hentry

theorem wightman_eq_zero_of_odd_of_spinParity_neg_one
    {R : HolomorphicLorentzRep ι} {W : WightmanFamily ι}
    (hP : PoincareCovariant R W) (hε : R.HasSpinParity (-1))
    {n : ℕ} (hn : Odd n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = 0 := by
  have h_act : ∀ x : Fin n → Fin 4 → ℝ,
      f (fun i => poincareAct 0 (-1) (x i)) = f x := by
    intro x
    congr 1
    ext i μ
    simp [poincareAct, lorentzOfSL2C_neg_one]
  have hcov := hP n 0 (-1) f f h_act α
  have hrep := rep_neg_one_of_hasSpinParity hε
  have hsum : (∑ β : Fin n → ι, (∏ i : Fin n, R.rep (-1) (α i) (β i)) * W n β f) =
      ((-1 : ℂ) ^ n) * W n α f := by
    have hterm : ∀ β : Fin n → ι,
        (∏ i : Fin n, R.rep (-1) (α i) (β i)) =
          if α = β then (-1 : ℂ) ^ n else 0 := by
      intro β
      simp_rw [hrep]
      by_cases hαβ : α = β
      · subst hαβ
        simp
      · rw [ite_eq_right hαβ]
        obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
          by_contra hc
          push Not at hc
          exact hαβ (funext hc)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])
    simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum, hn.neg_one_pow, neg_one_mul] at hcov
  linear_combination (1 / 2 : ℂ) * hcov

end MatrixIdentities

section SpinorLorentzHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wightmanSpinorLorentzBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) (C : WightmanConfig ι) :
    WightmanPreHilbertSpace WData :=
  ∑ γ : Fin C.1 → ι,
    (∏ i : Fin C.1, R.rep A⁻¹ (C.2.1 i) (γ i)) •
      wightmanBasisPre WData ⟨C.1, (γ, compactSchwartzLorentz C.1 A C.2.2)⟩

def wightmanSpinorLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] WightmanPreHilbertSpace WData :=
  (Finsupp.linearCombination ℂ (wightmanSpinorLorentzBasis WData A)).comp
    (WightmanPreHilbertSpace.equivFinsupp WData).toLinearMap

@[simp]
lemma wightmanSpinorLorentzLM_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) (C : WightmanConfig ι) :
    wightmanSpinorLorentzLM WData A (wightmanBasisPre WData C) =
      wightmanSpinorLorentzBasis WData A C := by
  unfold wightmanSpinorLorentzLM
  change Finsupp.linearCombination ℂ (wightmanSpinorLorentzBasis WData A)
      (Finsupp.single C 1) = wightmanSpinorLorentzBasis WData A C
  simp

omit [Fintype ι] in
lemma prod_one_matrix_eq_ite {n : ℕ} (α γ : Fin n → ι) :
    (∏ i : Fin n, (1 : Matrix ι ι ℂ) (α i) (γ i)) = if α = γ then 1 else 0 := by
  by_cases hαγ : α = γ
  · subst hαγ
    simp
  · rw [ite_eq_right hαγ]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ γ i := by
      by_contra hc
      push Not at hc
      exact hαγ (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [DecidableEq ι] in
lemma sum_prod_matrix_mul {n : ℕ} (M N : Matrix ι ι ℂ) (α δ : Fin n → ι) :
    (∑ γ : Fin n → ι, (∏ i : Fin n, M (α i) (γ i)) * (∏ i : Fin n, N (γ i) (δ i))) =
      ∏ i : Fin n, (M * N) (α i) (δ i) := by
  simp_rw [← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum fun (i : Fin n) (c : ι) => M (α i) c * N c (δ i)).symm

@[simp]
lemma wightmanSpinorLorentzLM_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    wightmanSpinorLorentzLM WData 1 = LinearMap.id := by
  apply LinearMap.ext
  intro Ψ
  conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  conv_rhs => rw [LinearMap.id_apply, wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smul, wightmanSpinorLorentzLM_wightmanBasisPre]
  congr 1
  rcases C with ⟨n, α, f⟩
  unfold wightmanSpinorLorentzBasis
  have h1 : R.rep (1 : SL2C)⁻¹ = (1 : Matrix ι ι ℂ) := by rw [inv_one, map_one]
  change (∑ γ : Fin n → ι,
      (∏ i : Fin n, R.rep (1 : SL2C)⁻¹ (α i) (γ i)) •
        wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n 1 f)⟩) =
    wightmanBasisPre WData ⟨n, (α, f)⟩
  rw [Finset.sum_eq_single α]
  · rw [h1, prod_one_matrix_eq_ite (ι := ι) α α, ite_eq_left rfl, one_smul,
      compactSchwartzLorentz_one]
  · intro γ _ hγα
    rw [h1, prod_one_matrix_eq_ite (ι := ι) α γ, ite_eq_right hγα.symm, zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma wightmanSpinorLorentzLM_basis_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A B : SL2C) (C : WightmanConfig ι) :
    wightmanSpinorLorentzBasis WData (A * B) C =
      wightmanSpinorLorentzLM WData A (wightmanSpinorLorentzBasis WData B C) := by
  rcases C with ⟨n, α, f⟩
  have h_lhs : wightmanSpinorLorentzBasis WData (A * B) ⟨n, (α, f)⟩ =
      ∑ δ : Fin n → ι,
        (∏ i : Fin n, R.rep (A * B)⁻¹ (α i) (δ i)) •
          wightmanBasisPre WData ⟨n, (δ, compactSchwartzLorentz n (A * B) f)⟩ := rfl
  have h_rhs : wightmanSpinorLorentzBasis WData B ⟨n, (α, f)⟩ =
      ∑ γ : Fin n → ι,
        (∏ i : Fin n, R.rep B⁻¹ (α i) (γ i)) •
          wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n B f)⟩ := rfl
  rw [h_lhs, h_rhs, map_sum]
  have hstep : ∀ γ : Fin n → ι,
      wightmanSpinorLorentzLM WData A
          ((∏ i : Fin n, R.rep B⁻¹ (α i) (γ i)) •
            wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n B f)⟩) =
        ∑ δ : Fin n → ι,
          ((∏ i : Fin n, R.rep B⁻¹ (α i) (γ i)) *
            (∏ i : Fin n, R.rep A⁻¹ (γ i) (δ i))) •
            wightmanBasisPre WData ⟨n, (δ, compactSchwartzLorentz n (A * B) f)⟩ := by
    intro γ
    rw [map_smul, wightmanSpinorLorentzLM_wightmanBasisPre]
    change (∏ i : Fin n, R.rep B⁻¹ (α i) (γ i)) •
        (∑ δ : Fin n → ι,
          (∏ i : Fin n, R.rep A⁻¹ (γ i) (δ i)) •
            wightmanBasisPre WData
              ⟨n, (δ, compactSchwartzLorentz n A (compactSchwartzLorentz n B f))⟩) = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [smul_smul, ← compactSchwartzLorentz_mul n A B f]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← Finset.sum_smul, sum_prod_matrix_mul]
  have hmul : R.rep (A * B)⁻¹ = R.rep B⁻¹ * R.rep A⁻¹ := by
    rw [_root_.mul_inv_rev, map_mul]
  rw [hmul]

lemma wightmanSpinorLorentzLM_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A B : SL2C) :
    wightmanSpinorLorentzLM WData (A * B) =
      (wightmanSpinorLorentzLM WData A).comp (wightmanSpinorLorentzLM WData B) := by
  apply LinearMap.ext
  intro Ψ
  rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ,
      map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun C _ => ?_
  rw [map_smul, LinearMap.comp_apply, map_smul, wightmanSpinorLorentzLM_wightmanBasisPre,
      wightmanSpinorLorentzLM_wightmanBasisPre, map_smul, wightmanSpinorLorentzLM_basis_mul]

@[simp]
lemma wightmanSpinorLorentzLM_vacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) :
    wightmanSpinorLorentzLM WData A (wightmanVacuumPre WData) =
      wightmanVacuumPre WData := by
  unfold wightmanVacuumPre
  rw [wightmanSpinorLorentzLM_wightmanBasisPre]
  change (∑ γ : Fin 0 → ι,
      (∏ i : Fin 0, R.rep A⁻¹ (Fin.elim0 i) (γ i)) •
        wightmanBasisPre WData
          ⟨0, (γ, compactSchwartzLorentz 0 A (momentumWavepacketCompactSchwartz 0 0))⟩) =
    wightmanBasisPre WData (wightmanVacuumConfig ι)
  rw [Fintype.sum_eq_single Fin.elim0 fun γ hne => False.elim (hne (Subsingleton.elim _ _))]
  simp [wightmanVacuumConfig, wightmanBaseConfig, compactSchwartzLorentz_fin0]

lemma wightmanSpinorLorentzLM_comp_translateLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) (a : Fin 4 → ℝ) :
    (wightmanSpinorLorentzLM WData A).comp (wightmanTranslateLM WData a) =
      (wightmanTranslateLM WData ((lorentzOfSL2C A).mulVec a)).comp
        (wightmanSpinorLorentzLM WData A) := by
  apply LinearMap.ext
  intro Ψ
  rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ,
      map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun C _ => ?_
  simp only [LinearMap.comp_apply, map_smul, wightmanTranslateLM_wightmanBasisPre,
    wightmanSpinorLorentzLM_wightmanBasisPre]
  congr 1
  rcases C with ⟨n, α, f⟩
  change (∑ γ : Fin n → ι,
      (∏ i : Fin n, R.rep A⁻¹ (α i) (γ i)) •
        wightmanBasisPre WData
          ⟨n, (γ, compactSchwartzLorentz n A (compactSchwartzTranslate n a f))⟩) =
    wightmanTranslateLM WData ((lorentzOfSL2C A).mulVec a)
      (∑ γ : Fin n → ι,
        (∏ i : Fin n, R.rep A⁻¹ (α i) (γ i)) •
          wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n A f)⟩)
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul, wightmanTranslateLM_wightmanBasisPre]
  dsimp only [wightmanConfigTranslate]
  rw [compactSchwartzLorentz_translate n A a f]

lemma wightmanKernel_pair
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (j k : ℕ) (α : Fin j → ι) (f : CompactSchwartz j)
    (α' : Fin k → ι) (g : CompactSchwartz k) :
    wightmanKernel S W ⟨j, (α, f)⟩ ⟨k, (α', g)⟩ =
      ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (osConcatIdx j k β α') (wightmanConcatSchwartz j k f g) := rfl

private lemma wightmanSpinorLorentzBasis_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C)
    (n : ℕ) (α : Fin n → ι) (f : CompactSchwartz n) :
    wightmanSpinorLorentzBasis WData A ⟨n, (α, f)⟩ =
      ∑ γ : Fin n → ι,
        (∏ i : Fin n, R.rep A⁻¹ (α i) (γ i)) •
          wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n A f)⟩ := rfl

lemma inner_wightmanSpinorLorentzBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (C₁ C₂ : WightmanConfig ι) :
    ⟪wightmanSpinorLorentzBasis WData A C₁,
      wightmanSpinorLorentzBasis WData A C₂⟫_ℂ =
      wightmanKernel S WData.W C₁ C₂ := by
  rcases C₁ with ⟨j, α, f⟩
  rcases C₂ with ⟨k, α', g⟩
  rw [wightmanSpinorLorentzBasis_eq, wightmanSpinorLorentzBasis_eq, sum_inner]
  simp_rw [inner_smul_left, ← Complex.star_def, inner_sum, inner_smul_right,
    inner_wightmanBasisPre, wightmanKernel_pair]
  have h_poinc : ∀ (β : Fin j → ι) (γ' : Fin k → ι),
      WData.W (j + k) (osConcatIdx j k β γ')
          (wightmanConcatSchwartz j k (compactSchwartzLorentz j A f)
            (compactSchwartzLorentz k A g)) =
        ∑ δ₁ : Fin j → ι, ∑ δ₂ : Fin k → ι,
          (∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
            (∏ i : Fin k, R.rep A (γ' i) (δ₂ i)) *
            WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g) := by
    intro β γ'
    have hrel : ∀ x : Fin (j + k) → Fin 4 → ℝ,
        wightmanConcatSchwartz j k (compactSchwartzLorentz j A f)
          (compactSchwartzLorentz k A g) (fun i => poincareAct 0 A (x i)) =
          wightmanConcatSchwartz j k f g x := by
      intro x
      simpa [poincareAct] using wightmanConcatSchwartz_lorentz_rel j k A f g x
    rw [hP (j + k) 0 A _ _ hrel (osConcatIdx j k β γ'),
        ← (osConcatIdxEquiv j k).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun δ₁ _ => Finset.sum_congr rfl fun δ₂ _ => ?_
    dsimp only [osConcatIdxEquiv, Equiv.coe_fn_mk]
    have hprod : (∏ i : Fin (j + k),
        R.rep A (osConcatIdx j k β γ' i) (osConcatIdx j k δ₁ δ₂ i)) =
        (∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
          (∏ i : Fin k, R.rep A (γ' i) (δ₂ i)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · rw [← Equiv.prod_comp (finRevPerm j)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [osConcatIdx, finRevPerm]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [osConcatIdx]
    rw [hprod]
  simp_rw [h_poinc]
  have hinv_mat : R.rep A⁻¹ * R.rep A = (1 : Matrix ι ι ℂ) := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h_ket : ∀ (γ : Fin j → ι) (β : Fin j → ι),
      (∑ γ' : Fin k → ι, (∏ i : Fin k, R.rep A⁻¹ (α' i) (γ' i)) *
        ∑ δ₁ : Fin j → ι, ∑ δ₂ : Fin k → ι,
          (∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
            (∏ i : Fin k, R.rep A (γ' i) (δ₂ i)) *
            WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g)) =
      ∑ δ₁ : Fin j → ι,
        (∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
          WData.W (j + k) (osConcatIdx j k δ₁ α') (wightmanConcatSchwartz j k f g) := by
    intro _ β
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ₁ _ => ?_
    rw [Finset.sum_comm]
    have h_inner_k : ∀ δ₂ : Fin k → ι,
        (∑ γ' : Fin k → ι, (∏ i : Fin k, R.rep A⁻¹ (α' i) (γ' i)) *
          ((∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
            (∏ i : Fin k, R.rep A (γ' i) (δ₂ i)) *
            WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g))) =
        (if α' = δ₂ then 1 else 0) *
          ((∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
            WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g)) := by
      intro δ₂
      have h_factor : ∀ γ' : Fin k → ι,
          (∏ i : Fin k, R.rep A⁻¹ (α' i) (γ' i)) *
            ((∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
              (∏ i : Fin k, R.rep A (γ' i) (δ₂ i)) *
              WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g)) =
          ((∏ i : Fin k, R.rep A⁻¹ (α' i) (γ' i)) * (∏ i : Fin k, R.rep A (γ' i) (δ₂ i))) *
            ((∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
              WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g)) :=
        fun _ => by ring
      simp_rw [h_factor, ← Finset.sum_mul, sum_prod_matrix_mul, hinv_mat,
        prod_one_matrix_eq_ite (ι := ι) α' δ₂]
    simp_rw [h_inner_k, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h_ket_full : ∀ γ : Fin j → ι,
      (∑ γ' : Fin k → ι,
        (∏ i : Fin k, R.rep A⁻¹ (α' i) (γ' i)) *
          ∑ β : Fin j → ι,
            (∏ i : Fin j, S.C (γ i) (β i)) *
              ∑ δ₁ : Fin j → ι, ∑ δ₂ : Fin k → ι,
                (∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
                  (∏ i : Fin k, R.rep A (γ' i) (δ₂ i)) *
                    WData.W (j + k) (osConcatIdx j k δ₁ δ₂) (wightmanConcatSchwartz j k f g)) =
      ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (γ i) (β i)) *
          ∑ δ₁ : Fin j → ι,
            (∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
              WData.W (j + k) (osConcatIdx j k δ₁ α') (wightmanConcatSchwartz j k f g) := by
    intro γ
    rw [Finset.sum_congr rfl fun γ' _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_congr rfl fun γ' _ => mul_left_comm _ _ _, ← Finset.mul_sum, h_ket γ β]
  simp_rw [h_ket_full]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun β _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ₁ _ => ?_
  have h_rearr : ∀ (β γ : Fin j → ι),
      star (∏ i : Fin j, R.rep A⁻¹ (α i) (γ i)) *
        ((∏ i : Fin j, S.C (γ i) (β i)) *
          ((∏ i : Fin j, R.rep A (β i) (δ₁ i)) *
            WData.W (j + k) (osConcatIdx j k δ₁ α') (wightmanConcatSchwartz j k f g))) =
      ((∏ i : Fin j, star (R.rep A⁻¹ (α i) (γ i))) *
        (∏ i : Fin j, S.C (γ i) (β i)) *
        (∏ i : Fin j, R.rep A (β i) (δ₁ i))) *
        WData.W (j + k) (osConcatIdx j k δ₁ α') (wightmanConcatSchwartz j k f g) := by
    intro β γ
    rw [star_prod]
    ring
  simp_rw [h_rearr]
  rw [Finset.sum_congr rfl fun β _ => (Finset.sum_mul _ _ _).symm, ← Finset.sum_mul]
  congr 1
  have h_prod3 : ∀ (β γ : Fin j → ι),
      (∏ i : Fin j, star (R.rep A⁻¹ (α i) (γ i))) *
        (∏ i : Fin j, S.C (γ i) (β i)) *
        (∏ i : Fin j, R.rep A (β i) (δ₁ i)) =
      ∏ i : Fin j, (star (R.rep A⁻¹ (α i) (γ i)) * S.C (γ i) (β i) * R.rep A (β i) (δ₁ i)) := by
    intro β γ
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => h_prod3 β γ]
  rw [Finset.sum_comm]
  have h_fub :
      (∑ γ : Fin j → ι, ∑ β : Fin j → ι,
        ∏ i : Fin j,
          (star (R.rep A⁻¹ (α i) (γ i)) * S.C (γ i) (β i) * R.rep A (β i) (δ₁ i))) =
      ∏ i : Fin j, ∑ γ : ι, ∑ β : ι,
        (star (R.rep A⁻¹ (α i) γ) * S.C γ β * R.rep A β (δ₁ i)) := by
    rw [Finset.sum_congr rfl fun γ _ => (Fintype.prod_sum fun (i : Fin j) (β : ι) =>
      star (R.rep A⁻¹ (α i) (γ i)) * S.C (γ i) β * R.rep A β (δ₁ i)).symm]
    exact (Fintype.prod_sum fun (i : Fin j) (γ : ι) =>
      ∑ β : ι, star (R.rep A⁻¹ (α i) γ) * S.C γ β * R.rep A β (δ₁ i)).symm
  rw [h_fub]
  exact Finset.prod_congr rfl fun i _ => starStructure_rep_inv_bra_ket S A (α i) (δ₁ i)

theorem inner_wightmanSpinorLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪wightmanSpinorLorentzLM WData A Ψ,
      wightmanSpinorLorentzLM WData A Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  conv_lhs =>
    rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ,
        wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Φ]
  rw [map_finsuppSum, map_finsuppSum]
  unfold Finsupp.sum
  rw [sum_inner]
  simp_rw [map_smul, inner_smul_left, inner_sum, inner_smul_right,
    wightmanSpinorLorentzLM_wightmanBasisPre,
    inner_wightmanSpinorLorentzBasis WData hP A, Finset.mul_sum, ← mul_assoc]
  rw [WightmanPreHilbertSpace.inner_def]
  unfold wightmanPreInner Finsupp.sum
  refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => ?_
  rfl

theorem norm_wightmanSpinorLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (Ψ : WightmanPreHilbertSpace WData) :
    ‖wightmanSpinorLorentzLM WData A Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanSpinorLorentzLM WData hP A Ψ Ψ]

def wightmanSpinorLorentzPreCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C) :
    WightmanPreHilbertSpace WData →L[ℂ] WightmanPreHilbertSpace WData :=
  (wightmanSpinorLorentzLM WData A).mkContinuous 1 fun Ψ => by
    rw [one_mul, norm_wightmanSpinorLorentzLM WData hP A Ψ]

def wightmanSpinorLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C) :
    WightmanHilbert WData →L[ℂ] WightmanHilbert WData :=
  (wightmanSpinorLorentzPreCLM WData hP A).completion

@[simp]
lemma wightmanSpinorLorentz_toWightmanHilbert
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanSpinorLorentz WData hP A (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData (wightmanSpinorLorentzLM WData A Ψ) :=
  ContinuousLinearMap.completion_apply_coe (wightmanSpinorLorentzPreCLM WData hP A) Ψ

@[simp]
theorem wightmanSpinorLorentz_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) :
    wightmanSpinorLorentz WData hP 1 = ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanSpinorLorentz WData hP 1 (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData Ψ
    rw [wightmanSpinorLorentz_toWightmanHilbert, wightmanSpinorLorentzLM_one, LinearMap.id_apply]

theorem wightmanSpinorLorentz_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A B : SL2C) :
    wightmanSpinorLorentz WData hP (A * B) =
      (wightmanSpinorLorentz WData hP A).comp (wightmanSpinorLorentz WData hP B) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanSpinorLorentz WData hP (A * B) (toWightmanHilbert WData Ψ) =
      wightmanSpinorLorentz WData hP A
        (wightmanSpinorLorentz WData hP B (toWightmanHilbert WData Ψ))
    rw [wightmanSpinorLorentz_toWightmanHilbert, wightmanSpinorLorentz_toWightmanHilbert,
        wightmanSpinorLorentz_toWightmanHilbert, wightmanSpinorLorentzLM_mul,
        LinearMap.comp_apply]

@[simp]
theorem wightmanSpinorLorentz_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C) :
    wightmanSpinorLorentz WData hP A (wightmanVacuum WData) = wightmanVacuum WData := by
  dsimp [wightmanVacuum]
  rw [wightmanSpinorLorentz_toWightmanHilbert, wightmanSpinorLorentzLM_vacuumPre]

theorem inner_wightmanSpinorLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C)
    (x y : WightmanHilbert WData) :
    ⟪wightmanSpinorLorentz WData hP A x, wightmanSpinorLorentz WData hP A y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪wightmanSpinorLorentz WData hP A (toWightmanHilbert WData Ψ),
        wightmanSpinorLorentz WData hP A (toWightmanHilbert WData Φ)⟫_ℂ =
      ⟪toWightmanHilbert WData Ψ, toWightmanHilbert WData Φ⟫_ℂ
    rw [wightmanSpinorLorentz_toWightmanHilbert, wightmanSpinorLorentz_toWightmanHilbert,
        inner_toWightmanHilbert, inner_toWightmanHilbert,
        inner_wightmanSpinorLorentzLM WData hP A Ψ Φ]

@[simp]
theorem norm_wightmanSpinorLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C)
    (x : WightmanHilbert WData) :
    ‖wightmanSpinorLorentz WData hP A x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanSpinorLorentz WData hP A x x]

theorem wightmanSpinorLorentz_comp_wightmanTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (a : Fin 4 → ℝ) :
    (wightmanSpinorLorentz WData hP A).comp
        (wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) a) =
      (wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP)
          ((lorentzOfSL2C A).mulVec a)).comp
        (wightmanSpinorLorentz WData hP A) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanSpinorLorentz WData hP A
        (wightmanTranslate WData _ a (toWightmanHilbert WData Ψ)) =
      wightmanTranslate WData _ ((lorentzOfSL2C A).mulVec a)
        (wightmanSpinorLorentz WData hP A (toWightmanHilbert WData Ψ))
    rw [wightmanTranslate_toWightmanHilbert, wightmanSpinorLorentz_toWightmanHilbert,
        wightmanSpinorLorentz_toWightmanHilbert, wightmanTranslate_toWightmanHilbert,
        ← LinearMap.comp_apply, wightmanSpinorLorentzLM_comp_translateLM, LinearMap.comp_apply]

def wightmanSpinorLorentzEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C) :
    WightmanHilbert WData ≃ₗᵢ[ℂ] WightmanHilbert WData where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (wightmanSpinorLorentz WData hP A).toLinearMap
    (wightmanSpinorLorentz WData hP A⁻¹).toLinearMap
    (by
      ext x
      change (wightmanSpinorLorentz WData hP A).comp (wightmanSpinorLorentz WData hP A⁻¹) x = x
      rw [← wightmanSpinorLorentz_mul, mul_inv_cancel, wightmanSpinorLorentz_one,
          ContinuousLinearMap.id_apply])
    (by
      ext x
      change (wightmanSpinorLorentz WData hP A⁻¹).comp (wightmanSpinorLorentz WData hP A) x = x
      rw [← wightmanSpinorLorentz_mul, inv_mul_cancel, wightmanSpinorLorentz_one,
          ContinuousLinearMap.id_apply])
  norm_map' x := norm_wightmanSpinorLorentz WData hP A x

@[simp]
lemma wightmanSpinorLorentzEquiv_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C)
    (x : WightmanHilbert WData) :
    wightmanSpinorLorentzEquiv WData hP A x = wightmanSpinorLorentz WData hP A x := rfl

@[simp]
lemma wightmanSpinorLorentzEquiv_symm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C) :
    (wightmanSpinorLorentzEquiv WData hP A).symm = wightmanSpinorLorentzEquiv WData hP A⁻¹ := by
  ext x
  rfl

@[simp]
theorem wightmanSpinorLorentzEquiv_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) :
    wightmanSpinorLorentzEquiv WData hP 1 = LinearIsometryEquiv.refl ℂ (WightmanHilbert WData) := by
  ext x
  simp

theorem wightmanSpinorLorentzEquiv_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A B : SL2C)
    (x : WightmanHilbert WData) :
    wightmanSpinorLorentzEquiv WData hP (A * B) x =
      wightmanSpinorLorentzEquiv WData hP A (wightmanSpinorLorentzEquiv WData hP B x) := by
  change wightmanSpinorLorentz WData hP (A * B) x =
    (wightmanSpinorLorentz WData hP A).comp (wightmanSpinorLorentz WData hP B) x
  rw [wightmanSpinorLorentz_mul]

@[simp]
theorem wightmanSpinorLorentzEquiv_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) (A : SL2C) :
    wightmanSpinorLorentzEquiv WData hP A (wightmanVacuum WData) = wightmanVacuum WData :=
  wightmanSpinorLorentz_vacuum WData hP A

theorem wightmanSpinorLorentzEquiv_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (a : Fin 4 → ℝ) (x : WightmanHilbert WData) :
    wightmanSpinorLorentzEquiv WData hP A
        (wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) a x) =
      wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP)
        ((lorentzOfSL2C A).mulVec a) (wightmanSpinorLorentzEquiv WData hP A x) := by
  change (wightmanSpinorLorentz WData hP A).comp
      (wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) a) x = _
  rw [wightmanSpinorLorentz_comp_wightmanTranslate]
  rfl

def wightmanPoincareEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (a : Fin 4 → ℝ) (A : SL2C) :
    WightmanHilbert WData ≃ₗᵢ[ℂ] WightmanHilbert WData :=
  (wightmanSpinorLorentzEquiv WData hP A).trans
    (wightmanTranslateLinearIsometryEquiv WData
      (wightmanTranslationInvariant_of_poincare R hP) a)

@[simp]
lemma wightmanPoincareEquiv_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (a : Fin 4 → ℝ) (A : SL2C) (x : WightmanHilbert WData) :
    wightmanPoincareEquiv WData hP a A x =
      wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) a
        (wightmanSpinorLorentzEquiv WData hP A x) := rfl

@[simp]
theorem wightmanPoincareEquiv_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W) :
    wightmanPoincareEquiv WData hP 0 1 = LinearIsometryEquiv.refl ℂ (WightmanHilbert WData) := by
  ext x
  simp [wightmanTranslate_zero]

@[simp]
theorem wightmanPoincareEquiv_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (a : Fin 4 → ℝ) (A : SL2C) :
    wightmanPoincareEquiv WData hP a A (wightmanVacuum WData) = wightmanVacuum WData := by
  simp [wightmanTranslate_vacuum]

theorem wightmanPoincareEquiv_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (a₁ a₂ : Fin 4 → ℝ) (A₁ A₂ : SL2C) (x : WightmanHilbert WData) :
    wightmanPoincareEquiv WData hP a₁ A₁ (wightmanPoincareEquiv WData hP a₂ A₂ x) =
      wightmanPoincareEquiv WData hP (a₁ + (lorentzOfSL2C A₁).mulVec a₂) (A₁ * A₂) x := by
  simp only [wightmanPoincareEquiv_apply]
  rw [wightmanSpinorLorentzEquiv_translate, wightmanSpinorLorentzEquiv_mul,
      ← ContinuousLinearMap.comp_apply, ← wightmanTranslate_add]

theorem wightmanSpinorLorentz_wightmanBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (C : WightmanConfig ι) :
    wightmanSpinorLorentz WData hP A (wightmanBasis WData C) =
      ∑ γ : Fin C.1 → ι,
        (∏ i : Fin C.1, R.rep A⁻¹ (C.2.1 i) (γ i)) •
          wightmanBasis WData ⟨C.1, (γ, compactSchwartzLorentz C.1 A C.2.2)⟩ := by
  dsimp [wightmanBasis]
  rw [wightmanSpinorLorentz_toWightmanHilbert, wightmanSpinorLorentzLM_wightmanBasisPre]
  unfold wightmanSpinorLorentzBasis
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => map_smul _ _ _

theorem wightmanSpinorLorentz_wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (j : ℕ) (α : Fin j → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    wightmanSpinorLorentz WData hP A (wightmanSchwartzVec WData j α f) =
      ∑ γ : Fin j → ι,
        (∏ i : Fin j, R.rep A⁻¹ (α i) (γ i)) •
          wightmanSchwartzVec WData j γ (schwartzLorentzCLM j A⁻¹ f) := by
  have h_lhs : Tendsto
      (fun m : ℕ => wightmanSpinorLorentz WData hP A
        (wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩))
      atTop (𝓝 (wightmanSpinorLorentz WData hP A (wightmanSchwartzVec WData j α f))) :=
    ((wightmanSpinorLorentz WData hP A).continuous.tendsto _).comp
      (tendsto_wightmanBasis_compactCutoff WData j α f)
  have h_rhs : Tendsto
      (fun m : ℕ => ∑ γ : Fin j → ι,
        (∏ i : Fin j, R.rep A⁻¹ (α i) (γ i)) •
          wightmanSchwartzVec WData j γ
            (schwartzLorentzCLM j A⁻¹ (schwartzCutoffSeq j f m)))
      atTop (𝓝 (∑ γ : Fin j → ι,
        (∏ i : Fin j, R.rep A⁻¹ (α i) (γ i)) •
          wightmanSchwartzVec WData j γ (schwartzLorentzCLM j A⁻¹ f))) := by
    refine tendsto_finsetSum Finset.univ fun γ _ => ?_
    exact (((wightmanSchwartzVec WData j γ).continuous.tendsto _).comp
      (((schwartzLorentzCLM j A⁻¹).continuous.tendsto _).comp
        (schwartzCutoffSeq_tendsto j f))).const_smul _
  have h_eq : (fun m : ℕ => wightmanSpinorLorentz WData hP A
        (wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩)) =
      fun m : ℕ => ∑ γ : Fin j → ι,
        (∏ i : Fin j, R.rep A⁻¹ (α i) (γ i)) •
          wightmanSchwartzVec WData j γ
            (schwartzLorentzCLM j A⁻¹ (schwartzCutoffSeq j f m)) := by
    ext m
    rw [wightmanSpinorLorentz_wightmanBasis]
    dsimp only
    refine Finset.sum_congr rfl fun γ _ => ?_
    congr 1
    rw [← wightmanSchwartzVec_compact WData j γ
      (compactSchwartzLorentz j A (compactCutoff j f m))]
    rfl
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

def lorentzIndexedSchwartz (R : HolomorphicLorentzRep ι) (k : ℕ) (A : SL2C)
    (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι k :=
  fun γ => ∑ α : Fin k → ι,
    (∏ i : Fin k, R.rep A⁻¹ (α i) (γ i)) • schwartzLorentzCLM k A⁻¹ (Φ α)

theorem wightmanSpinorLorentz_wightmanIndexedVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (k : ℕ) (Φ : IndexedSchwartz ι k) :
    wightmanSpinorLorentz WData hP A (wightmanIndexedVec WData k Φ) =
      wightmanIndexedVec WData k (lorentzIndexedSchwartz R k A Φ) := by
  unfold wightmanIndexedVec lorentzIndexedSchwartz
  rw [map_sum]
  simp_rw [wightmanSpinorLorentz_wightmanSchwartzVec WData hP A k, map_sum, map_smul]
  exact Finset.sum_comm

end SpinorLorentzHilbert

section AntiunitaryPCTHilbert

def schwartzPTConjLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ⋆[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ where
  toFun f := schwartzConj (schwartzNeg n f)
  map_add' f g := by rw [map_add, schwartzConj_add]
  map_smul' c f := by rw [map_smul, schwartzConj_smul]; rfl

lemma continuous_schwartzPTConjLM (n : ℕ) : Continuous (schwartzPTConjLM n) := by
  have h_with : WithSeminorms (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ) :=
    schwartz_withSeminorms ℝ _ _
  refine continuous_of_continuousAt_zero (schwartzPTConjLM n).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, h_with.tendsto_nhds _ 0]
  intro p ε hε
  let K : ℝ := ‖Complex.conjCLE.toContinuousLinearMap‖
  have h_bd : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      SchwartzMap.seminorm ℝ p.1 p.2 (schwartzPTConjLM n f) ≤
        K * SchwartzMap.seminorm ℝ p.1 p.2 (schwartzNeg n f) :=
    fun f => seminorm_schwartzConj_le p.1 p.2 (schwartzNeg n f)
  have h_zero : Tendsto
      (fun f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ =>
        K * SchwartzMap.seminorm ℝ p.1 p.2 (schwartzNeg n f))
      (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ =>
        SchwartzMap.seminorm ℝ p.1 p.2 (schwartzNeg n f)) :=
      (h_with.continuous_seminorm p).comp (schwartzNeg n).continuous
    simpa [map_zero, mul_zero] using (hcont.tendsto 0).const_mul K
  have ht := squeeze_zero (fun f => apply_nonneg _ _) h_bd h_zero
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with f hf
  rw [sub_zero]
  exact hf

def schwartzPTConj (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →SL[starRingEnd ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  { schwartzPTConjLM n with cont := continuous_schwartzPTConjLM n }

@[simp]
lemma schwartzPTConj_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzPTConj n f x = star (f (-x)) := rfl

@[simp]
lemma schwartzPTConj_involutive (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzPTConj n (schwartzPTConj n f) = f := by
  ext x
  simp

lemma hasCompactSupport_schwartzPTConj (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :
    HasCompactSupport (schwartzPTConj n f : (Fin n → Fin 4 → ℝ) → ℂ) := by
  have hK : IsCompact ((fun y : Fin n → Fin 4 → ℝ => -y) ''
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :=
    hf.isCompact.image continuous_neg
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hne : f (-x) ≠ 0 := by
    intro h0
    apply hx
    simp [h0]
  exact ⟨-x, subset_tsupport _ (Function.mem_support.mpr hne), neg_neg x⟩

def compactSchwartzPTConj (n : ℕ) (f : CompactSchwartz n) : CompactSchwartz n :=
  ⟨schwartzPTConj n f.val, hasCompactSupport_schwartzPTConj n f.val f.property⟩

@[simp]
lemma compactSchwartzPTConj_val (n : ℕ) (f : CompactSchwartz n) :
    (compactSchwartzPTConj n f).val = schwartzPTConj n f.val := rfl

@[simp]
lemma compactSchwartzPTConj_involutive (n : ℕ) (f : CompactSchwartz n) :
    compactSchwartzPTConj n (compactSchwartzPTConj n f) = f := by
  apply Subtype.ext
  exact schwartzPTConj_involutive n f.val

@[simp]
lemma compactSchwartzPTConj_vacuum :
    compactSchwartzPTConj 0 (momentumWavepacketCompactSchwartz 0 0) =
      momentumWavepacketCompactSchwartz 0 0 := by
  apply Subtype.ext
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  change star (momentumWavepacketSchwartz 0 0 (-x)) = momentumWavepacketSchwartz 0 0 x
  rw [hx, neg_zero, momentumWavepacketSchwartz_zero_eval_zero, star_one]

lemma compactSchwartzPTConj_translate (n : ℕ) (a : Fin 4 → ℝ) (f : CompactSchwartz n) :
    compactSchwartzPTConj n (compactSchwartzTranslate n a f) =
      compactSchwartzTranslate n (-a) (compactSchwartzPTConj n f) := by
  ext x
  change star (f.val (fun i => (-x) i - a)) = star (f.val (-fun i => x i - (-a)))
  congr 2
  ext i μ
  simp only [Pi.neg_apply, Pi.sub_apply]
  ring

lemma compactSchwartzPTConj_lorentz (n : ℕ) (A : SL2C) (f : CompactSchwartz n) :
    compactSchwartzPTConj n (compactSchwartzLorentz n A f) =
      compactSchwartzLorentz n A (compactSchwartzPTConj n f) := by
  ext x
  change star (f.val (fun i => (lorentzOfSL2C A⁻¹).mulVec ((-x) i))) =
    star (f.val (-fun i => (lorentzOfSL2C A⁻¹).mulVec (x i)))
  congr 2
  ext i μ
  change ((lorentzOfSL2C A⁻¹).mulVec (-x i)) μ = -((lorentzOfSL2C A⁻¹).mulVec (x i)) μ
  rw [Matrix.mulVec_neg]
  rfl

lemma chooseTwo_add (j k : ℕ) :
    (j + k) * (j + k - 1) / 2 = j * (j - 1) / 2 + k * (k - 1) / 2 + j * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (j + (k + 1)) * (j + (k + 1) - 1) / 2 =
        (j + k) * (j + k - 1) / 2 + j + k := by
      have hmul : (j + (k + 1)) * (j + k) = (j + k) * (j + k - 1) + 2 * (j + k) := by
        cases h : j + k with
        | zero => omega
        | succ m =>
          have h1' : j + (k + 1) = m + 2 := by omega
          rw [h1']
          simp
          ring
      have hexpr : j + (k + 1) - 1 = j + k := by omega
      rw [hexpr, hmul]
      omega
    have h2 : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ m => simp; ring
      rw [hmul]
      omega
    have h3 : (k + 1) * ((k + 1) - 1) / 2 = (k + 1) * k / 2 := rfl
    rw [h1, h3, h2, ih]
    ring

lemma neg_one_pow_chooseTwo_even {j k : ℕ} (heven : Even (j + k)) :
    (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (j * (j - 1) / 2) * (-1 : ℂ) ^ k =
      (-1 : ℂ) ^ ((j + k) * (j + k - 1) / 2) := by
  rw [chooseTwo_add j k, pow_add, pow_add]
  have hjk : (-1 : ℂ) ^ (j * k) = (-1 : ℂ) ^ k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [(hk.mul_left j).neg_one_pow, hk.neg_one_pow]
    · have hj : Odd j := by
        rcases Nat.even_or_odd j with hj_ev | hj_odd
        · exfalso
          exact Nat.not_even_iff_odd.mpr (hk.add_even hj_ev) (Nat.add_comm j k ▸ heven)
        · exact hj_odd
      rw [(hj.mul hk).neg_one_pow, hk.neg_one_pow]
  rw [hjk]
  ring

def schwartzIndexCast (n₁ n₂ : ℕ) (h : n₁ = n₂) :
    SchwartzMap (Fin n₂ → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n₁ → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => Fin 4 → ℝ) (finCongr h))

@[simp]
lemma schwartzIndexCast_apply (n₁ n₂ : ℕ) (h : n₁ = n₂)
    (f : SchwartzMap (Fin n₂ → Fin 4 → ℝ) ℂ) (x : Fin n₁ → Fin 4 → ℝ) :
    schwartzIndexCast n₁ n₂ h f x = f (fun i => x (Fin.cast h.symm i)) := by
  subst h
  change f (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => Fin 4 → ℝ) (Equiv.refl _) x) = f x
  congr 1

lemma wightmanConcatSchwartz_pt_rev_rel (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) (x : Fin (j + k) → Fin 4 → ℝ) :
    schwartzIndexCast (j + k) (k + j) (Nat.add_comm j k)
        (wightmanConcatSchwartz k j (compactSchwartzPTConj k g) (compactSchwartzPTConj j f))
        (fun t => -x (Fin.rev t)) =
      wightmanConcatSchwartz j k f g x := by
  rw [schwartzIndexCast_apply, wightmanConcatSchwartz_apply, wightmanConcatSchwartz_apply]
  simp only [compactSchwartzPTConj_val, schwartzPTConj_apply]
  have h1 : (-fun i : Fin k =>
      -x (Fin.rev (Fin.cast (Nat.add_comm j k).symm (Fin.castAdd j (Fin.rev i))))) =
      fun i : Fin k => x (Fin.natAdd j i) := by
    ext i μ
    simp only [Pi.neg_apply, neg_neg]
    congr 1
    ext
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h2 : (-fun i : Fin j =>
      -x (Fin.rev (Fin.cast (Nat.add_comm j k).symm (Fin.natAdd k i)))) =
      fun i : Fin j => x (Fin.castAdd k (Fin.rev i)) := by
    ext i μ
    simp only [Pi.neg_apply, neg_neg]
    congr 1
    ext
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    omega
  rw [h1, h2, ← Complex.star_def, star_star, mul_comm]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wightmanPCTBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) (C : WightmanConfig ι) :
    WightmanPreHilbertSpace WData :=
  (η ^ (C.1 * (C.1 - 1) / 2)) •
    ∑ μ : Fin C.1 → ι,
      (∏ i : Fin C.1, pctMatrix S (C.2.1 i) (μ i)) •
        wightmanBasisPre WData ⟨C.1, (μ, compactSchwartzPTConj C.1 C.2.2)⟩

def finsuppConj (ι : Type*) : (WightmanConfig ι →₀ ℂ) →ₗ⋆[ℂ] (WightmanConfig ι →₀ ℂ) where
  toFun Ψ := Ψ.mapRange (starRingEnd ℂ) (map_zero _)
  map_add' Ψ Φ := Finsupp.mapRange_add (map_add _) Ψ Φ
  map_smul' c Ψ := by
    ext A
    simp

def wightmanPCTPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) :
    WightmanPreHilbertSpace WData →ₗ⋆[ℂ] WightmanPreHilbertSpace WData :=
  (Finsupp.linearCombination ℂ (wightmanPCTBasis WData η)).comp
    ((finsuppConj ι).comp (WightmanPreHilbertSpace.equivFinsupp WData).toLinearMap)

@[simp]
lemma wightmanPCTPreLM_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) (C : WightmanConfig ι) :
    wightmanPCTPreLM WData η (wightmanBasisPre WData C) = wightmanPCTBasis WData η C := by
  unfold wightmanPCTPreLM finsuppConj
  change Finsupp.linearCombination ℂ (wightmanPCTBasis WData η)
      ((Finsupp.single C (1 : ℂ)).mapRange (starRingEnd ℂ) (map_zero _)) =
    wightmanPCTBasis WData η C
  simp

@[simp]
lemma wightmanPCTPreLM_vacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) :
    wightmanPCTPreLM WData η (wightmanVacuumPre WData) = wightmanVacuumPre WData := by
  unfold wightmanVacuumPre
  rw [wightmanPCTPreLM_wightmanBasisPre]
  change (η ^ (0 * (0 - 1) / 2)) •
      (∑ μ : Fin 0 → ι,
        (∏ i : Fin 0, pctMatrix S (Fin.elim0 i) (μ i)) •
          wightmanBasisPre WData
            ⟨0, (μ, compactSchwartzPTConj 0 (momentumWavepacketCompactSchwartz 0 0))⟩) =
    wightmanBasisPre WData (wightmanVacuumConfig ι)
  rw [Fintype.sum_eq_single Fin.elim0 fun μ hne => False.elim (hne (Subsingleton.elim _ _))]
  simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul, Finset.univ_eq_empty,
    Finset.prod_empty, compactSchwartzPTConj_vacuum]
  rfl

lemma wightmanPCTPreLM_basis_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {η : ℂ} (hε : R.HasSpinParity η)
    (C : WightmanConfig ι) :
    wightmanPCTPreLM WData η (wightmanPCTBasis WData η C) =
      wightmanSpinorLorentzBasis WData (-1) C := by
  rcases C with ⟨n, α, f⟩
  have h1 : wightmanPCTBasis WData η ⟨n, (α, f)⟩ =
      (η ^ (n * (n - 1) / 2)) •
        ∑ μ : Fin n → ι,
          (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
            wightmanBasisPre WData ⟨n, (μ, compactSchwartzPTConj n f)⟩ := rfl
  rw [h1, map_smulₛₗ, ← Complex.star_def, map_sum]
  have hη_real : star (η ^ (n * (n - 1) / 2)) * (η ^ (n * (n - 1) / 2)) = 1 := by
    rcases hε.2 with rfl | rfl <;> simp [← mul_pow]
  have hstep : ∀ μ : Fin n → ι,
      wightmanPCTPreLM WData η
          ((∏ i : Fin n, pctMatrix S (α i) (μ i)) •
            wightmanBasisPre WData ⟨n, (μ, compactSchwartzPTConj n f)⟩) =
        (η ^ (n * (n - 1) / 2)) •
          ∑ ν : Fin n → ι,
            ((∏ i : Fin n, star (pctMatrix S (α i) (μ i))) *
              (∏ i : Fin n, pctMatrix S (μ i) (ν i))) •
              wightmanBasisPre WData ⟨n, (ν, f)⟩ := by
    intro μ
    rw [map_smulₛₗ, ← Complex.star_def, wightmanPCTPreLM_wightmanBasisPre]
    change star (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
        ((η ^ (n * (n - 1) / 2)) •
          ∑ ν : Fin n → ι,
            (∏ i : Fin n, pctMatrix S (μ i) (ν i)) •
              wightmanBasisPre WData
                ⟨n, (ν, compactSchwartzPTConj n (compactSchwartzPTConj n f))⟩) = _
    rw [star_prod, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, compactSchwartzPTConj_involutive]
  simp_rw [hstep, ← Finset.smul_sum, smul_smul]
  rw [hη_real, one_smul, Finset.sum_comm]
  change _ = ∑ ν : Fin n → ι,
      (∏ i : Fin n, R.rep (-1 : SL2C)⁻¹ (α i) (ν i)) •
        wightmanBasisPre WData ⟨n, (ν, compactSchwartzLorentz n (-1) f)⟩
  have hinv_m1 : (-1 : SL2C)⁻¹ = -1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hfl : compactSchwartzLorentz n (-1) f = f := by
    ext x
    change f.val (fun i => (lorentzOfSL2C (-1 : SL2C)⁻¹).mulVec (x i)) = f.val x
    rw [hinv_m1, lorentzOfSL2C_neg_one]
    simp
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_smul, hfl, hinv_m1, rep_neg_one_of_hasSpinParity hε]
  congr 1
  have hmat := pctMatrix_conj_mul_self S hε
  have hprod := sum_prod_matrix_mul ((pctMatrix S).map star) (pctMatrix S) α ν
  simp only [Matrix.map_apply] at hprod
  rw [hprod, hmat]

theorem wightmanPCTPreLM_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {η : ℂ} (hε : R.HasSpinParity η)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanPCTPreLM WData η (wightmanPCTPreLM WData η Ψ) =
      wightmanSpinorLorentzLM WData (-1) Ψ := by
  conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  conv_rhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  unfold Finsupp.sum
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smulₛₗ, map_smulₛₗ, map_smul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      wightmanPCTPreLM_wightmanBasisPre, wightmanSpinorLorentzLM_wightmanBasisPre,
      wightmanPCTPreLM_basis_sq WData hε C]

lemma wightmanPCTPreLM_translateLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) (a : Fin 4 → ℝ)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanPCTPreLM WData η (wightmanTranslateLM WData a Ψ) =
      wightmanTranslateLM WData (-a) (wightmanPCTPreLM WData η Ψ) := by
  conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  conv_rhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  unfold Finsupp.sum
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
  congr 1
  rcases C with ⟨n, α, f⟩
  rw [wightmanTranslateLM_wightmanBasisPre, wightmanPCTPreLM_wightmanBasisPre,
      wightmanPCTPreLM_wightmanBasisPre]
  dsimp only [wightmanConfigTranslate]
  change (η ^ (n * (n - 1) / 2)) •
      (∑ μ : Fin n → ι,
        (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
          wightmanBasisPre WData
            ⟨n, (μ, compactSchwartzPTConj n (compactSchwartzTranslate n a f))⟩) =
    wightmanTranslateLM WData (-a)
      ((η ^ (n * (n - 1) / 2)) •
        ∑ μ : Fin n → ι,
          (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
            wightmanBasisPre WData ⟨n, (μ, compactSchwartzPTConj n f)⟩)
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, wightmanTranslateLM_wightmanBasisPre, compactSchwartzPTConj_translate]
  rfl

private lemma wightmanPCTPreLM_spinorLorentzLM_basis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) (A : SL2C)
    (n : ℕ) (α : Fin n → ι) (f : CompactSchwartz n) :
    wightmanPCTPreLM WData η
        (wightmanSpinorLorentzLM WData A (wightmanBasisPre WData ⟨n, (α, f)⟩)) =
      wightmanSpinorLorentzLM WData A
        (wightmanPCTPreLM WData η (wightmanBasisPre WData ⟨n, (α, f)⟩)) := by
  rw [wightmanSpinorLorentzLM_wightmanBasisPre, wightmanPCTPreLM_wightmanBasisPre]
  change wightmanPCTPreLM WData η
      (∑ γ : Fin n → ι,
        (∏ i : Fin n, R.rep A⁻¹ (α i) (γ i)) •
          wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n A f)⟩) =
    wightmanSpinorLorentzLM WData A
      ((η ^ (n * (n - 1) / 2)) •
        ∑ μ : Fin n → ι,
          (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
            wightmanBasisPre WData ⟨n, (μ, compactSchwartzPTConj n f)⟩)
  rw [map_sum, map_smul, map_sum]
  have hL : ∀ γ : Fin n → ι,
      wightmanPCTPreLM WData η
          ((∏ i : Fin n, R.rep A⁻¹ (α i) (γ i)) •
            wightmanBasisPre WData ⟨n, (γ, compactSchwartzLorentz n A f)⟩) =
        (η ^ (n * (n - 1) / 2)) •
          ∑ ν : Fin n → ι,
            ((∏ i : Fin n, star (R.rep A⁻¹ (α i) (γ i))) *
              (∏ i : Fin n, pctMatrix S (γ i) (ν i))) •
              wightmanBasisPre WData
                ⟨n, (ν, compactSchwartzLorentz n A (compactSchwartzPTConj n f))⟩ := by
    intro γ
    rw [map_smulₛₗ, ← Complex.star_def, wightmanPCTPreLM_wightmanBasisPre]
    change star (∏ i : Fin n, R.rep A⁻¹ (α i) (γ i)) •
        ((η ^ (n * (n - 1) / 2)) •
          ∑ ν : Fin n → ι,
            (∏ i : Fin n, pctMatrix S (γ i) (ν i)) •
              wightmanBasisPre WData
                ⟨n, (ν, compactSchwartzPTConj n (compactSchwartzLorentz n A f))⟩) = _
    rw [star_prod, smul_comm, Finset.smul_sum]
    refine congrArg ((η ^ (n * (n - 1) / 2)) • ·) ?_
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, compactSchwartzPTConj_lorentz]
  have hR : ∀ μ : Fin n → ι,
      wightmanSpinorLorentzLM WData A
          ((∏ i : Fin n, pctMatrix S (α i) (μ i)) •
            wightmanBasisPre WData ⟨n, (μ, compactSchwartzPTConj n f)⟩) =
        ∑ ν : Fin n → ι,
          ((∏ i : Fin n, pctMatrix S (α i) (μ i)) *
            (∏ i : Fin n, R.rep A⁻¹ (μ i) (ν i))) •
            wightmanBasisPre WData
              ⟨n, (ν, compactSchwartzLorentz n A (compactSchwartzPTConj n f))⟩ := by
    intro μ
    rw [map_smul, wightmanSpinorLorentzLM_wightmanBasisPre]
    change (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
        (∑ ν : Fin n → ι,
          (∏ i : Fin n, R.rep A⁻¹ (μ i) (ν i)) •
            wightmanBasisPre WData
              ⟨n, (ν, compactSchwartzLorentz n A (compactSchwartzPTConj n f))⟩) = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => smul_smul _ _ _
  simp_rw [hL, ← Finset.smul_sum, hR]
  refine congrArg ((η ^ (n * (n - 1) / 2)) • ·) ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  refine congrArg
    (· • wightmanBasisPre WData
      ⟨n, (ν, compactSchwartzLorentz n A (compactSchwartzPTConj n f))⟩) ?_
  have h1 := sum_prod_matrix_mul ((R.rep A⁻¹).map star) (pctMatrix S) α ν
  have h2 := sum_prod_matrix_mul (pctMatrix S) (R.rep A⁻¹) α ν
  simp only [Matrix.map_apply] at h1
  rw [h1, h2, pctMatrix_comm_rep S A⁻¹]

lemma wightmanPCTPreLM_spinorLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ) (A : SL2C)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanPCTPreLM WData η (wightmanSpinorLorentzLM WData A Ψ) =
      wightmanSpinorLorentzLM WData A (wightmanPCTPreLM WData η Ψ) := by
  conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  conv_rhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
  unfold Finsupp.sum
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
  rcases C with ⟨n, α, f⟩
  rw [wightmanPCTPreLM_spinorLorentzLM_basis]

private lemma wightmanPCTBasis_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (η : ℂ)
    (n : ℕ) (α : Fin n → ι) (f : CompactSchwartz n) :
    wightmanPCTBasis WData η ⟨n, (α, f)⟩ =
      (η ^ (n * (n - 1) / 2)) •
        ∑ μ : Fin n → ι,
          (∏ i : Fin n, pctMatrix S (α i) (μ i)) •
            wightmanBasisPre WData ⟨n, (μ, compactSchwartzPTConj n f)⟩ := rfl

lemma inner_wightmanPCTBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (C₁ C₂ : WightmanConfig ι) :
    ⟪wightmanPCTBasis WData η C₁, wightmanPCTBasis WData η C₂⟫_ℂ =
      star (wightmanKernel S WData.W C₁ C₂) := by
  rw [WData.hermiticity C₂ C₁]
  rcases C₁ with ⟨j, α, f⟩
  rcases C₂ with ⟨k, α', g⟩
  let W_jk : (Fin j → ι) → (Fin k → ι) → ℂ := fun δ₂ δ₁ =>
    WData.W (j + k) (osConcatIdx j k δ₂ δ₁)
      (wightmanConcatSchwartz j k (compactSchwartzPTConj j f) (compactSchwartzPTConj k g))
  have h_pct_W : ∀ β' : Fin k → ι,
      WData.W (k + j) (osConcatIdx k j β' α) (wightmanConcatSchwartz k j g f) =
        η ^ ((k + j) * (k + j - 1) / 2) *
          ∑ δ₁ : Fin k → ι, ∑ δ₂ : Fin j → ι,
            (∏ i : Fin k, R.σ (-1, 1) (β' i) (δ₁ i)) *
              (∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) * W_jk δ₂ δ₁ := by
    intro β'
    let f_ptrev := schwartzIndexCast (k + j) (j + k) (Nat.add_comm k j)
      (wightmanConcatSchwartz j k (compactSchwartzPTConj j f) (compactSchwartzPTConj k g))
    have hrel : ∀ x : Fin (k + j) → Fin 4 → ℝ,
        f_ptrev (fun t => -x (Fin.rev t)) = wightmanConcatSchwartz k j g f x :=
      wightmanConcatSchwartz_pt_rev_rel k j g f
    rw [hpct (k + j) (osConcatIdx k j β' α) (wightmanConcatSchwartz k j g f) f_ptrev hrel,
        ← (osConcatIdxEquiv k j).sum_comp, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun δ₁ _ => Finset.sum_congr rfl fun δ₂ _ => ?_
    dsimp only [osConcatIdxEquiv, Equiv.coe_fn_mk]
    have hprod : (∏ i : Fin (k + j),
        R.σ (-1, 1) (osConcatIdx k j β' α i) (osConcatIdx k j δ₁ δ₂ i)) =
        (∏ i : Fin k, R.σ (-1, 1) (β' i) (δ₁ i)) *
          (∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · rw [← Equiv.prod_comp (finRevPerm k)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [osConcatIdx, finRevPerm]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [osConcatIdx]
    have hcongr : WData.W (k + j) (osConcatIdx k j δ₁ δ₂ ∘ Fin.rev) f_ptrev = W_jk δ₂ δ₁ := by
      refine wightman_congr_eq (Nat.add_comm k j) WData.W _ _ _ _ (fun s => ?_) (fun y => ?_)
      · dsimp only [Function.comp_apply, osConcatIdx]
        by_cases hs : s.val < j
        · let v : Fin j := ⟨s.val, hs⟩
          have hcs : Fin.cast (Nat.add_comm k j) s = Fin.castAdd k v := by ext; rfl
          have hrs : Fin.rev s = Fin.natAdd k (Fin.rev v) := by
            ext
            simp only [Fin.val_rev, Fin.val_natAdd, v]
            omega
          rw [hrs, hcs, Fin.append_right, Fin.append_left]
          rfl
        · let u : Fin k := ⟨s.val - j, by omega⟩
          have hcs : Fin.cast (Nat.add_comm k j) s = Fin.natAdd j u := by
            ext
            simp only [Fin.val_cast, Fin.val_natAdd, u]
            omega
          have hrs : Fin.rev s = Fin.castAdd j (Fin.rev u) := by
            ext
            simp only [Fin.val_rev, Fin.val_castAdd, u]
            omega
          rw [hrs, hcs, Fin.append_left, Fin.append_right]
          simp [Function.comp_apply, Fin.rev_rev]
      · simp only [f_ptrev, schwartzIndexCast_apply]
        congr 1
    rw [hprod, hcongr]
  have h_rhs : wightmanKernel S WData.W ⟨k, (α', g)⟩ ⟨j, (α, f)⟩ =
      η ^ ((k + j) * (k + j - 1) / 2) *
        ∑ δ₂ : Fin j → ι, ∑ δ₁ : Fin k → ι,
          (∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) *
            (∏ i : Fin k, pctMatrix S (α' i) (δ₁ i)) * W_jk δ₂ δ₁ := by
    rw [wightmanKernel_pair]
    simp_rw [h_pct_W, ← mul_assoc]
    have hpull : ∀ β' : Fin k → ι,
        (∏ i : Fin k, S.C (α' i) (β' i)) * η ^ ((k + j) * (k + j - 1) / 2) *
          (∑ δ₁ : Fin k → ι, ∑ δ₂ : Fin j → ι,
            (∏ i : Fin k, R.σ (-1, 1) (β' i) (δ₁ i)) *
              (∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) * W_jk δ₂ δ₁) =
        η ^ ((k + j) * (k + j - 1) / 2) *
          ∑ δ₂ : Fin j → ι, ∑ δ₁ : Fin k → ι,
            ((∏ i : Fin k, S.C (α' i) (β' i)) * (∏ i : Fin k, R.σ (-1, 1) (β' i) (δ₁ i))) *
              ((∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) * W_jk δ₂ δ₁) := by
      intro β'
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ₂ _ => Finset.sum_congr rfl fun δ₁ _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ₁ _ => ?_
    rw [← Finset.sum_mul, sum_prod_matrix_mul]
    have hpct_def : S.C * R.σ (-1, 1) = pctMatrix S := rfl
    rw [hpct_def]
    ring
  have h_lhs : ⟪wightmanPCTBasis WData η ⟨j, (α, f)⟩,
      wightmanPCTBasis WData η ⟨k, (α', g)⟩⟫_ℂ =
      (star (η ^ (j * (j - 1) / 2)) * η ^ (k * (k - 1) / 2) * η ^ j) *
        ∑ δ₂ : Fin j → ι, ∑ δ₁ : Fin k → ι,
          (∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) *
            (∏ i : Fin k, pctMatrix S (α' i) (δ₁ i)) * W_jk δ₂ δ₁ := by
    rw [wightmanPCTBasis_eq, wightmanPCTBasis_eq, inner_smul_left, inner_smul_right, sum_inner]
    simp_rw [inner_smul_left, ← Complex.star_def, inner_sum, inner_smul_right,
      inner_wightmanBasisPre, wightmanKernel_pair]
    have h_inner_sum :
        (∑ μ : Fin j → ι, star (∏ i : Fin j, pctMatrix S (α i) (μ i)) *
          ∑ δ₁ : Fin k → ι, (∏ i : Fin k, pctMatrix S (α' i) (δ₁ i)) *
            ∑ δ₂ : Fin j → ι, (∏ i : Fin j, S.C (μ i) (δ₂ i)) * W_jk δ₂ δ₁) =
        η ^ j * ∑ δ₂ : Fin j → ι, ∑ δ₁ : Fin k → ι,
          (∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i)) *
            (∏ i : Fin k, pctMatrix S (α' i) (δ₁ i)) * W_jk δ₂ δ₁ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun δ₁ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ₂ _ => ?_
      refine Finset.sum_congr rfl fun δ₁ _ => ?_
      have h_factor : ∀ μ : Fin j → ι,
          star (∏ i : Fin j, pctMatrix S (α i) (μ i)) *
            ((∏ i : Fin k, pctMatrix S (α' i) (δ₁ i)) *
              ((∏ i : Fin j, S.C (μ i) (δ₂ i)) * W_jk δ₂ δ₁)) =
          ((∏ i : Fin j, ((pctMatrix S).map star) (α i) (μ i)) *
            (∏ i : Fin j, S.C (μ i) (δ₂ i))) *
            ((∏ i : Fin k, pctMatrix S (α' i) (δ₁ i)) * W_jk δ₂ δ₁) := by
        intro μ
        rw [star_prod]
        simp only [Matrix.map_apply]
        ring
      simp_rw [h_factor, ← Finset.sum_mul, sum_prod_matrix_mul, pctMatrix_conj_mul_C S hε]
      have h_smul_prod : (∏ i : Fin j, (η • R.σ (-1, 1)) (α i) (δ₂ i)) =
          η ^ j * ∏ i : Fin j, R.σ (-1, 1) (α i) (δ₂ i) := by
        rw [Finset.prod_congr rfl fun i _ => Matrix.smul_apply _ _ _ _,
            Finset.prod_congr rfl fun i _ => smul_eq_mul _ _,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [h_smul_prod]
      ring
    dsimp only [W_jk] at h_inner_sum
    rw [h_inner_sum]
    ring
  rw [h_lhs, h_rhs]
  rcases hε.2 with rfl | rfl
  · simp
  · rcases Nat.even_or_odd (j + k) with heven | hodd
    · have hsign : star ((-1 : ℂ) ^ (j * (j - 1) / 2)) * (-1 : ℂ) ^ (k * (k - 1) / 2) *
          (-1 : ℂ) ^ j = (-1 : ℂ) ^ ((k + j) * (k + j - 1) / 2) := by
        have hst : star ((-1 : ℂ) ^ (j * (j - 1) / 2)) = (-1 : ℂ) ^ (j * (j - 1) / 2) := by
          simp
        rw [hst]
        exact neg_one_pow_chooseTwo_even (j := k) (k := j) (Nat.add_comm j k ▸ heven)
      rw [hsign]
    · have hW0 : ∀ (δ₂ : Fin j → ι) (δ₁ : Fin k → ι), W_jk δ₂ δ₁ = 0 := fun δ₂ δ₁ =>
        wightman_eq_zero_of_odd_of_spinParity_neg_one hP hε hodd _ _
      simp [hW0]

theorem inner_wightmanPCTPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪wightmanPCTPreLM WData η Ψ, wightmanPCTPreLM WData η Φ⟫_ℂ = star ⟪Ψ, Φ⟫_ℂ := by
  conv_lhs =>
    rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ,
        wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Φ]
  unfold Finsupp.sum
  rw [map_sum, map_sum, sum_inner]
  simp_rw [map_smulₛₗ, inner_smul_left, inner_sum, inner_smul_right,
    RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.star_def,
    wightmanPCTPreLM_wightmanBasisPre,
    inner_wightmanPCTBasis WData hP hpct hε, Finset.mul_sum]
  rw [WightmanPreHilbertSpace.inner_def]
  unfold wightmanPreInner Finsupp.sum
  rw [star_sum]
  refine Finset.sum_congr rfl fun C₁ _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun C₂ _ => ?_
  simp only [star_mul', star_star]
  ring

theorem norm_wightmanPCTPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (Ψ : WightmanPreHilbertSpace WData) :
    ‖wightmanPCTPreLM WData η Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanPCTPreLM WData hP hpct hε Ψ Ψ, Complex.star_def, RCLike.conj_re]

def wightmanPCTPreCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η) :
    WightmanPreHilbertSpace WData →SL[starRingEnd ℂ] WightmanPreHilbertSpace WData :=
  (wightmanPCTPreLM WData η).mkContinuous 1 fun Ψ => by
    rw [one_mul, norm_wightmanPCTPreLM WData hP hpct hε Ψ]

def wightmanPCTCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η) :
    WightmanHilbert WData →SL[starRingEnd ℂ] WightmanHilbert WData :=
  (wightmanPCTPreCLM WData hP hpct hε).completion

@[simp]
lemma wightmanPCTCLM_toWightmanHilbert
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanPCTCLM WData hP hpct hε (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData (wightmanPCTPreLM WData η Ψ) :=
  ContinuousLinearMap.completion_apply_coe (wightmanPCTPreCLM WData hP hpct hε) Ψ

theorem inner_wightmanPCTCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (x y : WightmanHilbert WData) :
    ⟪wightmanPCTCLM WData hP hpct hε x, wightmanPCTCLM WData hP hpct hε y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪wightmanPCTCLM WData hP hpct hε (toWightmanHilbert WData Ψ),
        wightmanPCTCLM WData hP hpct hε (toWightmanHilbert WData Φ)⟫_ℂ =
      star ⟪toWightmanHilbert WData Ψ, toWightmanHilbert WData Φ⟫_ℂ
    rw [wightmanPCTCLM_toWightmanHilbert, wightmanPCTCLM_toWightmanHilbert,
        inner_toWightmanHilbert, inner_toWightmanHilbert,
        inner_wightmanPCTPreLM WData hP hpct hε Ψ Φ]

@[simp]
theorem norm_wightmanPCTCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (x : WightmanHilbert WData) :
    ‖wightmanPCTCLM WData hP hpct hε x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanPCTCLM WData hP hpct hε x x, Complex.star_def, RCLike.conj_re]

theorem wightmanPCTCLM_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (x : WightmanHilbert WData) :
    wightmanPCTCLM WData hP hpct hε (wightmanPCTCLM WData hP hpct hε x) =
      wightmanSpinorLorentz WData hP (-1) x := by
  revert x
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanPCTCLM WData hP hpct hε
        (wightmanPCTCLM WData hP hpct hε (toWightmanHilbert WData Ψ)) =
      wightmanSpinorLorentz WData hP (-1) (toWightmanHilbert WData Ψ)
    rw [wightmanPCTCLM_toWightmanHilbert, wightmanPCTCLM_toWightmanHilbert,
        wightmanSpinorLorentz_toWightmanHilbert, wightmanPCTPreLM_sq WData hε Ψ]

@[simp]
theorem wightmanPCTCLM_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η) :
    wightmanPCTCLM WData hP hpct hε (wightmanVacuum WData) = wightmanVacuum WData := by
  dsimp [wightmanVacuum]
  rw [wightmanPCTCLM_toWightmanHilbert, wightmanPCTPreLM_vacuumPre]

theorem wightmanPCTCLM_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (a : Fin 4 → ℝ) (x : WightmanHilbert WData) :
    wightmanPCTCLM WData hP hpct hε
        (wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) a x) =
      wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) (-a)
        (wightmanPCTCLM WData hP hpct hε x) := by
  revert x
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanPCTCLM WData hP hpct hε
        (wightmanTranslate WData _ a (toWightmanHilbert WData Ψ)) =
      wightmanTranslate WData _ (-a)
        (wightmanPCTCLM WData hP hpct hε (toWightmanHilbert WData Ψ))
    rw [wightmanTranslate_toWightmanHilbert, wightmanPCTCLM_toWightmanHilbert,
        wightmanPCTCLM_toWightmanHilbert, wightmanTranslate_toWightmanHilbert,
        wightmanPCTPreLM_translateLM]

theorem wightmanPCTCLM_spinorLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (A : SL2C) (x : WightmanHilbert WData) :
    wightmanPCTCLM WData hP hpct hε (wightmanSpinorLorentz WData hP A x) =
      wightmanSpinorLorentz WData hP A (wightmanPCTCLM WData hP hpct hε x) := by
  revert x
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanPCTCLM WData hP hpct hε
        (wightmanSpinorLorentz WData hP A (toWightmanHilbert WData Ψ)) =
      wightmanSpinorLorentz WData hP A
        (wightmanPCTCLM WData hP hpct hε (toWightmanHilbert WData Ψ))
    rw [wightmanSpinorLorentz_toWightmanHilbert, wightmanPCTCLM_toWightmanHilbert,
        wightmanPCTCLM_toWightmanHilbert, wightmanSpinorLorentz_toWightmanHilbert,
        wightmanPCTPreLM_spinorLorentzLM]

def wightmanPCTEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η) :
    WightmanHilbert WData ≃ₗᵢ⋆[ℂ] WightmanHilbert WData where
  toFun := wightmanPCTCLM WData hP hpct hε
  invFun x := wightmanSpinorLorentz WData hP (-1) (wightmanPCTCLM WData hP hpct hε x)
  left_inv x := by
    dsimp only
    rw [wightmanPCTCLM_sq, ← ContinuousLinearMap.comp_apply, ← wightmanSpinorLorentz_mul]
    have hsq : (-1 : SL2C) * (-1 : SL2C) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsq, wightmanSpinorLorentz_one, ContinuousLinearMap.id_apply]
  right_inv x := by
    dsimp only
    rw [wightmanPCTCLM_spinorLorentz, wightmanPCTCLM_sq, ← ContinuousLinearMap.comp_apply,
        ← wightmanSpinorLorentz_mul]
    have hsq : (-1 : SL2C) * (-1 : SL2C) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsq, wightmanSpinorLorentz_one, ContinuousLinearMap.id_apply]
  map_add' := map_add (wightmanPCTCLM WData hP hpct hε)
  map_smul' := map_smulₛₗ (wightmanPCTCLM WData hP hpct hε)
  norm_map' := norm_wightmanPCTCLM WData hP hpct hε

@[simp]
lemma wightmanPCTEquiv_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (x : WightmanHilbert WData) :
    wightmanPCTEquiv WData hP hpct hε x = wightmanPCTCLM WData hP hpct hε x := rfl

theorem inner_wightmanPCTEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (x y : WightmanHilbert WData) :
    ⟪wightmanPCTEquiv WData hP hpct hε x, wightmanPCTEquiv WData hP hpct hε y⟫_ℂ =
      star ⟪x, y⟫_ℂ :=
  inner_wightmanPCTCLM WData hP hpct hε x y

@[simp]
theorem wightmanPCTEquiv_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η) :
    wightmanPCTEquiv WData hP hpct hε (wightmanVacuum WData) = wightmanVacuum WData :=
  wightmanPCTCLM_vacuum WData hP hpct hε

theorem wightmanPCTEquiv_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (x : WightmanHilbert WData) :
    wightmanPCTEquiv WData hP hpct hε (wightmanPCTEquiv WData hP hpct hε x) =
      wightmanSpinorLorentzEquiv WData hP (-1) x :=
  wightmanPCTCLM_sq WData hP hpct hε x

theorem wightmanPCTEquiv_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (a : Fin 4 → ℝ) (x : WightmanHilbert WData) :
    wightmanPCTEquiv WData hP hpct hε
        (wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) a x) =
      wightmanTranslate WData (wightmanTranslationInvariant_of_poincare R hP) (-a)
        (wightmanPCTEquiv WData hP hpct hε x) :=
  wightmanPCTCLM_translate WData hP hpct hε a x

theorem wightmanPCTEquiv_lorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (A : SL2C) (x : WightmanHilbert WData) :
    wightmanPCTEquiv WData hP hpct hε (wightmanSpinorLorentzEquiv WData hP A x) =
      wightmanSpinorLorentzEquiv WData hP A (wightmanPCTEquiv WData hP hpct hε x) :=
  wightmanPCTCLM_spinorLorentz WData hP hpct hε A x

theorem wightmanPCTEquiv_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (a : Fin 4 → ℝ) (A : SL2C) (x : WightmanHilbert WData) :
    wightmanPCTEquiv WData hP hpct hε (wightmanPoincareEquiv WData hP a A x) =
      wightmanPoincareEquiv WData hP (-a) A (wightmanPCTEquiv WData hP hpct hε x) := by
  simp only [wightmanPoincareEquiv_apply]
  rw [wightmanPCTEquiv_translate, wightmanPCTEquiv_lorentz]

theorem wightmanPCTCLM_wightmanBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (C : WightmanConfig ι) :
    wightmanPCTCLM WData hP hpct hε (wightmanBasis WData C) =
      (η ^ (C.1 * (C.1 - 1) / 2)) •
        ∑ μ : Fin C.1 → ι,
          (∏ i : Fin C.1, pctMatrix S (C.2.1 i) (μ i)) •
            wightmanBasis WData ⟨C.1, (μ, compactSchwartzPTConj C.1 C.2.2)⟩ := by
  dsimp [wightmanBasis]
  rw [wightmanPCTCLM_toWightmanHilbert, wightmanPCTPreLM_wightmanBasisPre]
  unfold wightmanPCTBasis
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => map_smul _ _ _

theorem wightmanPCTEquiv_wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (j : ℕ) (α : Fin j → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    wightmanPCTEquiv WData hP hpct hε (wightmanSchwartzVec WData j α f) =
      (η ^ (j * (j - 1) / 2)) •
        ∑ μ : Fin j → ι,
          (∏ i : Fin j, pctMatrix S (α i) (μ i)) •
            wightmanSchwartzVec WData j μ (schwartzPTConj j f) := by
  have h_lhs : Tendsto
      (fun m : ℕ => wightmanPCTCLM WData hP hpct hε
        (wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩))
      atTop (𝓝 (wightmanPCTCLM WData hP hpct hε (wightmanSchwartzVec WData j α f))) :=
    ((wightmanPCTCLM WData hP hpct hε).continuous.tendsto _).comp
      (tendsto_wightmanBasis_compactCutoff WData j α f)
  have h_rhs : Tendsto
      (fun m : ℕ => (η ^ (j * (j - 1) / 2)) •
        ∑ μ : Fin j → ι,
          (∏ i : Fin j, pctMatrix S (α i) (μ i)) •
            wightmanSchwartzVec WData j μ (schwartzPTConj j (schwartzCutoffSeq j f m)))
      atTop (𝓝 ((η ^ (j * (j - 1) / 2)) •
        ∑ μ : Fin j → ι,
          (∏ i : Fin j, pctMatrix S (α i) (μ i)) •
            wightmanSchwartzVec WData j μ (schwartzPTConj j f))) := by
    refine (tendsto_finsetSum Finset.univ fun μ _ => ?_).const_smul _
    exact (((wightmanSchwartzVec WData j μ).continuous.tendsto _).comp
      (((schwartzPTConj j).continuous.tendsto _).comp
        (schwartzCutoffSeq_tendsto j f))).const_smul _
  have h_eq : (fun m : ℕ => wightmanPCTCLM WData hP hpct hε
        (wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩)) =
      fun m : ℕ => (η ^ (j * (j - 1) / 2)) •
        ∑ μ : Fin j → ι,
          (∏ i : Fin j, pctMatrix S (α i) (μ i)) •
            wightmanSchwartzVec WData j μ (schwartzPTConj j (schwartzCutoffSeq j f m)) := by
    ext m
    rw [wightmanPCTCLM_wightmanBasis]
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    rw [← wightmanSchwartzVec_compact WData j μ
      (compactSchwartzPTConj j (compactCutoff j f m))]
    rfl
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

def pctIndexedSchwartz {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (η : ℂ) (k : ℕ) (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι k :=
  fun μ => (η ^ (k * (k - 1) / 2)) •
    ∑ α : Fin k → ι, (∏ i : Fin k, pctMatrix S (α i) (μ i)) • schwartzPTConj k (Φ α)

theorem wightmanPCTEquiv_wightmanIndexedVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (k : ℕ) (Φ : IndexedSchwartz ι k) :
    wightmanPCTEquiv WData hP hpct hε (wightmanIndexedVec WData k Φ) =
      wightmanIndexedVec WData k (pctIndexedSchwartz S η k Φ) := by
  change wightmanPCTEquiv WData hP hpct hε
      (∑ α : Fin k → ι, wightmanSchwartzVec WData k α (Φ α)) =
    ∑ μ : Fin k → ι, wightmanSchwartzVec WData k μ
      ((η ^ (k * (k - 1) / 2)) •
        ∑ α : Fin k → ι, (∏ i : Fin k, pctMatrix S (α i) (μ i)) • schwartzPTConj k (Φ α))
  rw [map_sum]
  simp_rw [wightmanPCTEquiv_wightmanSchwartzVec WData hP hpct hε k,
    map_smul, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

def WightmanAxioms.lorentzEquiv {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} (WAx : WightmanAxioms R S η) (A : SL2C) :
    WightmanHilbert WAx.WData ≃ₗᵢ[ℂ] WightmanHilbert WAx.WData :=
  wightmanSpinorLorentzEquiv WAx.WData WAx.poincare A

def WightmanAxioms.poincareEquiv {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} (WAx : WightmanAxioms R S η) (a : Fin 4 → ℝ) (A : SL2C) :
    WightmanHilbert WAx.WData ≃ₗᵢ[ℂ] WightmanHilbert WAx.WData :=
  wightmanPoincareEquiv WAx.WData WAx.poincare a A

theorem WightmanAxioms.wightmanPCT {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} (WAx : WightmanAxioms R S η) :
    WightmanPCT η R WAx.WData.W :=
  wightman_pct_of_spectrumCondition R WAx.WData.W WAx.spectrum WAx.poincare WAx.weakLocality

def WightmanAxioms.pctEquiv {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} (WAx : WightmanAxioms R S η) (hε : R.HasSpinParity η) :
    WightmanHilbert WAx.WData ≃ₗᵢ⋆[ℂ] WightmanHilbert WAx.WData :=
  wightmanPCTEquiv WAx.WData WAx.poincare WAx.wightmanPCT hε

end

end AntiunitaryPCTHilbert

section ModeMatrixAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma contDiff_massShellBoost {m : ℝ} (hm : 0 < m) (A : SL2C) :
    ContDiff ℝ (⊤ : ℕ∞) (massShellBoost m A) :=
  ((massShellSpatialProjCLM.comp (lorentzSingleCLM A)).contDiff).comp (contDiff_massShellVec hm)

lemma massShellBoost_neg_one (m : ℝ) (p : Fin 3 → ℝ) :
    massShellBoost m (-1) p = p := by
  ext j
  fin_cases j <;> simp [massShellBoost, lorentzOfSL2C_neg_one, massShellVec]

structure LorentzModeData
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (m : ℝ) (η : ℂ) (C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) where
  hm : 0 < m
  mode : MassShellModeData R S m η C_shell
  contDiff_w : ∀ (s : Fin mode.ν) (α : ι),
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => mode.w s p α)
  dual_w : Fin mode.ν → (Fin 3 → ℝ) → ι → ℂ
  contDiff_dual_w : ∀ (s : Fin mode.ν) (α : ι),
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => dual_w s p α)
  dual_orthonormal : ∀ (s₁ s₂ : Fin mode.ν) (p : Fin 3 → ℝ),
    ∑ α : ι, mode.w s₁ p α * dual_w s₂ p α = if s₁ = s₂ then 1 else 0
  hC_cov : ∀ (A : SL2C) (p : Fin 3 → ℝ) (α : Fin 2 → ι),
    C_shell α ((lorentzOfSL2C A).mulVec (massShellVec m p)) =
      ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C_shell β (massShellVec m p)

abbrev OnShellPCT
    (R : HolomorphicLorentzRep ι) (m : ℝ) (η : ℂ)
    (C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) : Prop :=
  ∀ (p : Fin 3 → ℝ) (α : Fin 2 → ι),
    C_shell α (massShellVec m p) =
      η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C_shell (β ∘ Fin.rev) (massShellVec m p)

def modeProj {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R S m η C_shell) (p : Fin 3 → ℝ) (ξ : ι → ℂ)
    (s' : Fin M_mode.ν) : ℂ :=
  ∑ γ : ι, M_mode.w s' p γ * ξ γ

omit [Fintype ι] [DecidableEq ι] in
lemma eq_zero_of_sum_star_mul_self_eq_zero {ν : ℕ} {u : Fin ν → ℂ}
    (h : ∑ s : Fin ν, star (u s) * u s = 0) (s : Fin ν) : u s = 0 := by
  have hre : ∑ s' : Fin ν, ‖u s'‖ ^ 2 = 0 := by
    have h0 := congrArg Complex.re h
    rw [Complex.zero_re] at h0
    have hsum : (∑ s' : Fin ν, star (u s') * u s').re = ∑ s' : Fin ν, ‖u s'‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rwa [hsum] at h0
  have hsq : ‖u s‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => sq_nonneg (‖u s'‖)).mp hre s
      (Finset.mem_univ s)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

lemma sum_star_mul_modeProj
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R S m η C_shell) (p : Fin 3 → ℝ) (ξ₁ ξ₂ : ι → ℂ) :
    (∑ s' : Fin M_mode.ν, star (modeProj M_mode p ξ₁ s') * modeProj M_mode p ξ₂ s') =
      ∑ γ₁ : ι, ∑ γ₂ : ι, star (ξ₁ γ₁) * ξ₂ γ₂ *
        (∑ δ : ι, S.C γ₁ δ * massShellWeight m C_shell ![δ, γ₂] p) := by
  have hexp : ∀ s' : Fin M_mode.ν,
      star (modeProj M_mode p ξ₁ s') * modeProj M_mode p ξ₂ s' =
        ∑ γ₁ : ι, ∑ γ₂ : ι,
          star (ξ₁ γ₁) * ξ₂ γ₂ * (star (M_mode.w s' p γ₁) * M_mode.w s' p γ₂) := by
    intro s'
    dsimp [modeProj]
    rw [← Complex.star_def, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    rw [star_mul']
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun γ₁ _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
  rw [← Finset.mul_sum, M_mode.factor_weight p γ₁ γ₂]

lemma finTwo_eq_cons {α : Type*} (β : Fin 2 → α) : ![β 0, β 1] = β := by
  ext i
  fin_cases i <;> rfl

lemma finTwo_cons_rev {α : Type*} (a b : α) : (![a, b] ∘ Fin.rev) = ![b, a] := by
  ext i
  fin_cases i <;> rfl

lemma sum_star_mul_modeProj_rep
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (p : Fin 3 → ℝ) (ξ₁ ξ₂ : ι → ℂ) :
    (∑ s' : Fin L.mode.ν,
        star (modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ₁ α) s') *
          modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ₂ α) s') =
      ((massShellEnergy m (massShellBoost m A⁻¹ p) / massShellEnergy m p : ℝ) : ℂ) *
        ∑ s' : Fin L.mode.ν,
          star (modeProj L.mode (massShellBoost m A⁻¹ p) ξ₁ s') *
            modeProj L.mode (massShellBoost m A⁻¹ p) ξ₂ s' := by
  let p' := massShellBoost m A⁻¹ p
  rw [sum_star_mul_modeProj, sum_star_mul_modeProj]
  have hp_eq : massShellVec m p = (lorentzOfSL2C A).mulVec (massShellVec m p') := by
    rw [lorentzOfSL2C_mulVec_massShellVec L.hm A p']
    dsimp [p']
    rw [massShellBoost_comp_inv L.hm A p]
  have hwt : ∀ δ γ₂ : ι,
      massShellWeight m C_shell ![δ, γ₂] p =
        ((massShellEnergy m p' / massShellEnergy m p : ℝ) : ℂ) *
          ∑ β : Fin 2 → ι, (R.rep A δ (β 0) * R.rep A γ₂ (β 1)) *
            massShellWeight m C_shell β p' := by
    intro δ γ₂
    dsimp [massShellWeight]
    rw [hp_eq, L.hC_cov A p' ![δ, γ₂], Finset.mul_sum]
    have hω1 : (massShellEnergy m p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (massShellEnergy_pos L.hm p).ne'
    have hω2 : (massShellEnergy m p' : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (massShellEnergy_pos L.hm p').ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fin.prod_univ_two]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hω1, hω2]
  have hL :
      (∑ γ₁ : ι, ∑ γ₂ : ι,
        star (∑ α₁ : ι, R.rep A⁻¹ α₁ γ₁ * ξ₁ α₁) *
          (∑ α₂ : ι, R.rep A⁻¹ α₂ γ₂ * ξ₂ α₂) *
          (∑ δ : ι, S.C γ₁ δ * massShellWeight m C_shell ![δ, γ₂] p)) =
      ((massShellEnergy m p' / massShellEnergy m p : ℝ) : ℂ) *
        ∑ α₁ : ι, ∑ α₂ : ι, star (ξ₁ α₁) * ξ₂ α₂ *
          ∑ β : Fin 2 → ι,
            (∑ γ₁ : ι, ∑ δ : ι, star (R.rep A⁻¹ α₁ γ₁) * S.C γ₁ δ * R.rep A δ (β 0)) *
              (∑ γ₂ : ι, R.rep A⁻¹ α₂ γ₂ * R.rep A γ₂ (β 1)) *
                massShellWeight m C_shell β p' := by
    have h_mul1 :
        (∑ γ₁ : ι, ∑ γ₂ : ι,
          star (∑ α₁ : ι, R.rep A⁻¹ α₁ γ₁ * ξ₁ α₁) *
            (∑ α₂ : ι, R.rep A⁻¹ α₂ γ₂ * ξ₂ α₂) *
            (∑ δ : ι, S.C γ₁ δ * massShellWeight m C_shell ![δ, γ₂] p)) =
        ∑ α₁ : ι, ∑ α₂ : ι, star (ξ₁ α₁) * ξ₂ α₂ *
          ∑ γ₁ : ι, ∑ γ₂ : ι, ∑ δ : ι,
            star (R.rep A⁻¹ α₁ γ₁) * S.C γ₁ δ * R.rep A⁻¹ α₂ γ₂ *
              massShellWeight m C_shell ![δ, γ₂] p := by
      have hterm1 : ∀ γ₁ γ₂ : ι,
          star (∑ α₁ : ι, R.rep A⁻¹ α₁ γ₁ * ξ₁ α₁) *
              (∑ α₂ : ι, R.rep A⁻¹ α₂ γ₂ * ξ₂ α₂) *
              (∑ δ : ι, S.C γ₁ δ * massShellWeight m C_shell ![δ, γ₂] p) =
            ∑ α₁ : ι, ∑ α₂ : ι, ∑ δ : ι,
              star (ξ₁ α₁) * ξ₂ α₂ *
                (star (R.rep A⁻¹ α₁ γ₁) * S.C γ₁ δ * R.rep A⁻¹ α₂ γ₂ *
                  massShellWeight m C_shell ![δ, γ₂] p) := by
        intro γ₁ γ₂
        rw [star_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α₁ _ => ?_
        conv_lhs =>
          arg 1
          rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [star_mul']
        ring
      rw [Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => hterm1 γ₁ γ₂]
      rw [Finset.sum_congr rfl fun γ₁ _ => Finset.sum_comm, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun α₁ _ => Finset.sum_congr rfl fun γ₁ _ => Finset.sum_comm]
      rw [Finset.sum_congr rfl fun α₁ _ => Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₁ _ => Finset.sum_congr rfl fun α₂ _ => ?_
      simp_rw [Finset.mul_sum]
    rw [h_mul1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₂ _ => ?_
    rw [mul_left_comm ((massShellEnergy m p' / massShellEnergy m p : ℝ) : ℂ) _ _]
    congr 1
    have hterm2 : ∀ γ₁ γ₂ δ : ι,
        star (R.rep A⁻¹ α₁ γ₁) * S.C γ₁ δ * R.rep A⁻¹ α₂ γ₂ *
            massShellWeight m C_shell ![δ, γ₂] p =
          ((massShellEnergy m p' / massShellEnergy m p : ℝ) : ℂ) *
            ∑ β : Fin 2 → ι,
              (star (R.rep A⁻¹ α₁ γ₁) * S.C γ₁ δ * R.rep A δ (β 0)) *
                (R.rep A⁻¹ α₂ γ₂ * R.rep A γ₂ (β 1)) * massShellWeight m C_shell β p' := by
      intro γ₁ γ₂ δ
      rw [hwt δ γ₂, mul_left_comm _ ((massShellEnergy m p' / massShellEnergy m p : ℝ) : ℂ) _]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [Finset.sum_congr rfl fun γ₁ _ =>
      Finset.sum_congr rfl fun γ₂ _ => Finset.sum_congr rfl fun δ _ => hterm2 γ₁ γ₂ δ]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => Finset.sum_comm]
    rw [Finset.sum_congr rfl fun γ₁ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL]
  congr 1
  refine Finset.sum_congr rfl fun α₁ _ => Finset.sum_congr rfl fun α₂ _ => ?_
  congr 1
  have hinv_mat : R.rep A⁻¹ * R.rep A = (1 : Matrix ι ι ℂ) := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h_bra : ∀ β₀ : ι,
      (∑ γ₁ : ι, ∑ δ : ι, star (R.rep A⁻¹ α₁ γ₁) * S.C γ₁ δ * R.rep A δ β₀) = S.C α₁ β₀ :=
    fun β₀ => starStructure_rep_inv_bra_ket S A α₁ β₀
  have h_ket : ∀ β₁ : ι,
      (∑ γ₂ : ι, R.rep A⁻¹ α₂ γ₂ * R.rep A γ₂ β₁) = if α₂ = β₁ then 1 else 0 := fun β₁ => by
    have hmul : (∑ γ₂ : ι, R.rep A⁻¹ α₂ γ₂ * R.rep A γ₂ β₁) = (R.rep A⁻¹ * R.rep A) α₂ β₁ := by
      rfl
    rw [hmul, hinv_mat, Matrix.one_apply]
  let e : (ι × ι) ≃ (Fin 2 → ι) :=
    { toFun := fun q => ![q.1, q.2]
      invFun := fun β => (β 0, β 1)
      left_inv := fun _ => rfl
      right_inv := fun β => finTwo_eq_cons β }
  have he_val : ∀ a b : ι, e (a, b) = ![a, b] := fun _ _ => rfl
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_eq_single α₂]
  · simp only [he_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h_bra δ, h_ket α₂, ite_eq_left rfl, mul_one]
  · intro β₁ _ hne
    simp only [he_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h_ket β₁, ite_eq_right hne.symm, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ α₂))

lemma sum_star_mul_modeProj_pct
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (p : Fin 3 → ℝ) (ξ₁ ξ₂ : ι → ℂ) :
    (∑ s' : Fin L.mode.ν,
        star (modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ₁ α)) s') *
          modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ₂ α)) s') =
      ∑ s' : Fin L.mode.ν, star (modeProj L.mode p ξ₂ s') * modeProj L.mode p ξ₁ s' := by
  rw [sum_star_mul_modeProj, sum_star_mul_modeProj]
  have h_mulC : ∀ α₁ δ : ι,
      (∑ μ₁ : ι, star (pctMatrix S α₁ μ₁) * S.C μ₁ δ) = η * R.σ (-1, 1) α₁ δ := by
    intro α₁ δ
    have hmat := pctMatrix_conj_mul_C S hε
    have hent := congrArg (fun M : Matrix ι ι ℂ => M α₁ δ) hmat
    dsimp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hent
    exact hent
  have h_pct_w : ∀ α₁ β₂ : ι,
      (∑ δ : ι, ∑ μ₂ : ι,
        R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ * massShellWeight m C_shell ![δ, μ₂] p) =
      η * massShellWeight m C_shell ![β₂, α₁] p := by
    intro α₁ β₂
    have hp := hC_pct p ![β₂, α₁]
    have hη_sq : η * η = 1 := by
      rcases hε.2 with rfl | rfl <;> simp
    dsimp [massShellWeight]
    have hω_pull :
        (∑ δ : ι, ∑ μ₂ : ι,
          R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ *
            (((2 * massShellEnergy m p)⁻¹ : ℂ) * C_shell ![δ, μ₂] (massShellVec m p))) =
        ((2 * massShellEnergy m p)⁻¹ : ℂ) *
          ∑ μ₂ : ι, ∑ δ : ι,
            (R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ) * C_shell ![δ, μ₂] (massShellVec m p) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => by ring
    let e : (ι × ι) ≃ (Fin 2 → ι) :=
      { toFun := fun q => ![q.1, q.2]
        invFun := fun ρ => (ρ 0, ρ 1)
        left_inv := fun _ => rfl
        right_inv := fun ρ => finTwo_eq_cons ρ }
    have hsum_eq :
        (∑ μ₂ : ι, ∑ δ : ι,
          (R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ) * C_shell ![δ, μ₂] (massShellVec m p)) =
        ∑ ρ : Fin 2 → ι,
          (∏ i : Fin 2, R.σ (-1, 1) (![β₂, α₁] i) (ρ i)) *
            C_shell (ρ ∘ Fin.rev) (massShellVec m p) := by
      have he_val : ∀ q : ι × ι, e q = ![q.1, q.2] := fun _ => rfl
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ₂ _ => Finset.sum_congr rfl fun δ _ => ?_
      rw [he_val (μ₂, δ), Fin.prod_univ_two, finTwo_cons_rev]
      simp
    rw [hω_pull, hsum_eq]
    have hC_rel : η * ∑ ρ : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (![β₂, α₁] i) (ρ i)) *
          C_shell (ρ ∘ Fin.rev) (massShellVec m p) =
        C_shell ![β₂, α₁] (massShellVec m p) := hp.symm
    calc ((2 * massShellEnergy m p)⁻¹ : ℂ) *
          ∑ ρ : Fin 2 → ι,
            (∏ i : Fin 2, R.σ (-1, 1) (![β₂, α₁] i) (ρ i)) *
              C_shell (ρ ∘ Fin.rev) (massShellVec m p)
        = η * (((2 * massShellEnergy m p)⁻¹ : ℂ) *
            (η * ∑ ρ : Fin 2 → ι,
              (∏ i : Fin 2, R.σ (-1, 1) (![β₂, α₁] i) (ρ i)) *
                C_shell (ρ ∘ Fin.rev) (massShellVec m p))) := by
          calc _ = (η * η) * (((2 * massShellEnergy m p)⁻¹ : ℂ) *
              ∑ ρ : Fin 2 → ι,
                (∏ i : Fin 2, R.σ (-1, 1) (![β₂, α₁] i) (ρ i)) *
                  C_shell (ρ ∘ Fin.rev) (massShellVec m p)) := by rw [hη_sq, one_mul]
            _ = _ := by ring
      _ = η * (((2 * massShellEnergy m p)⁻¹ : ℂ) * C_shell ![β₂, α₁] (massShellVec m p)) := by
          rw [hC_rel]
  have hη_sq : η * η = 1 := by
    rcases hε.2 with rfl | rfl <;> simp
  have hpct_entry : ∀ α₂ μ₂ : ι,
      pctMatrix S α₂ μ₂ = ∑ β₂ : ι, S.C α₂ β₂ * R.σ (-1, 1) β₂ μ₂ := fun α₂ μ₂ => rfl
  have h_lhs :
      (∑ μ₁ : ι, ∑ μ₂ : ι,
        star (∑ α₁ : ι, pctMatrix S α₁ μ₁ * star (ξ₁ α₁)) *
          (∑ α₂ : ι, pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) *
            (∑ δ : ι, S.C μ₁ δ * massShellWeight m C_shell ![δ, μ₂] p)) =
      ∑ α₂ : ι, ∑ α₁ : ι, star (ξ₂ α₂) * ξ₁ α₁ *
        (η * ∑ β₂ : ι, S.C α₂ β₂ *
          ∑ δ : ι, ∑ μ₂ : ι,
            R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ * massShellWeight m C_shell ![δ, μ₂] p) := by
    have h_split :
        (∑ μ₁ : ι, ∑ μ₂ : ι,
          star (∑ α₁ : ι, pctMatrix S α₁ μ₁ * star (ξ₁ α₁)) *
            (∑ α₂ : ι, pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) *
              (∑ δ : ι, S.C μ₁ δ * massShellWeight m C_shell ![δ, μ₂] p)) =
        ∑ α₂ : ι, ∑ α₁ : ι,
          ∑ μ₂ : ι, ∑ μ₁ : ι, ∑ δ : ι,
            star (pctMatrix S α₁ μ₁) * ξ₁ α₁ * (pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) *
              (S.C μ₁ δ * massShellWeight m C_shell ![δ, μ₂] p) := by
      have hterm' : ∀ μ₁ μ₂ : ι,
          star (∑ α₁ : ι, pctMatrix S α₁ μ₁ * star (ξ₁ α₁)) *
              (∑ α₂ : ι, pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) *
              (∑ δ : ι, S.C μ₁ δ * massShellWeight m C_shell ![δ, μ₂] p) =
            ∑ α₂ : ι, ∑ α₁ : ι, ∑ δ : ι,
              star (pctMatrix S α₁ μ₁) * ξ₁ α₁ * (pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) *
                (S.C μ₁ δ * massShellWeight m C_shell ![δ, μ₂] p) := by
        intro μ₁ μ₂
        rw [star_sum]
        have h1 :
            (∑ α₁ : ι, star (pctMatrix S α₁ μ₁ * star (ξ₁ α₁))) *
              (∑ α₂ : ι, pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) =
            ∑ α₂ : ι, ∑ α₁ : ι,
              star (pctMatrix S α₁ μ₁) * ξ₁ α₁ * (pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α₁ _ => ?_
          rw [star_mul', star_star]
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α₁ _ => ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun μ₁ _ => Finset.sum_congr rfl fun μ₂ _ => hterm' μ₁ μ₂]
      rw [Finset.sum_congr rfl fun μ₁ _ => Finset.sum_comm, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun μ₁ _ => Finset.sum_comm]
      rw [Finset.sum_congr rfl fun α₂ _ => Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun α₁ _ => Finset.sum_comm
    rw [h_split]
    refine Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun α₁ _ => ?_
    have h_inner :
        (∑ μ₂ : ι, ∑ μ₁ : ι, ∑ δ : ι,
          star (pctMatrix S α₁ μ₁) * ξ₁ α₁ * (pctMatrix S α₂ μ₂ * star (ξ₂ α₂)) *
            (S.C μ₁ δ * massShellWeight m C_shell ![δ, μ₂] p)) =
        star (ξ₂ α₂) * ξ₁ α₁ *
          (∑ μ₂ : ι, ∑ δ : ι,
            (∑ μ₁ : ι, star (pctMatrix S α₁ μ₁) * S.C μ₁ δ) *
              (pctMatrix S α₂ μ₂ * massShellWeight m C_shell ![δ, μ₂] p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ₂ _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ₁ _ => by ring
    rw [h_inner]
    refine congrArg (star (ξ₂ α₂) * ξ₁ α₁ * ·) ?_
    have h_step : ∀ μ₂ δ : ι,
        (∑ μ₁ : ι, star (pctMatrix S α₁ μ₁) * S.C μ₁ δ) *
            (pctMatrix S α₂ μ₂ * massShellWeight m C_shell ![δ, μ₂] p) =
          η * ∑ β₂ : ι,
            S.C α₂ β₂ *
              (R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ * massShellWeight m C_shell ![δ, μ₂] p) := by
      intro μ₂ δ
      rw [h_mulC α₁ δ, hpct_entry α₂ μ₂, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β₂ _ => by ring
    rw [Finset.sum_congr rfl fun μ₂ _ => Finset.sum_congr rfl fun δ _ => h_step μ₂ δ]
    simp_rw [← Finset.mul_sum]
    refine congrArg (η * ·) ?_
    rw [Finset.sum_congr rfl fun μ₂ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₂ _ => ?_
    simp_rw [← Finset.mul_sum]
    refine congrArg (S.C α₂ β₂ * ·) ?_
    exact Finset.sum_comm
  rw [h_lhs]
  refine Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun α₁ _ => ?_
  refine congrArg (star (ξ₂ α₂) * ξ₁ α₁ * ·) ?_
  have h_re_w :
      (η * ∑ β₂ : ι, S.C α₂ β₂ *
        ∑ δ : ι, ∑ μ₂ : ι,
          R.σ (-1, 1) β₂ μ₂ * R.σ (-1, 1) α₁ δ * massShellWeight m C_shell ![δ, μ₂] p) =
      ∑ δ : ι, S.C α₂ δ * massShellWeight m C_shell ![δ, α₁] p := by
    rw [Finset.sum_congr rfl fun β₂ _ => congrArg (S.C α₂ β₂ * ·) (h_pct_w α₁ β₂),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β₂ _ => ?_
    calc
      η * (S.C α₂ β₂ * (η * massShellWeight m C_shell ![β₂, α₁] p))
        = (η * η) * (S.C α₂ β₂ * massShellWeight m C_shell ![β₂, α₁] p) := by ring
      _ = S.C α₂ β₂ * massShellWeight m C_shell ![β₂, α₁] p := by rw [hη_sq, one_mul]
  exact h_re_w

def wignerModeMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (p : Fin 3 → ℝ)
    (s' s : Fin L.mode.ν) : ℂ :=
  ∑ α : ι, ∑ γ : ι, L.mode.w s' p γ * R.rep A⁻¹ α γ * L.dual_w s (massShellBoost m A⁻¹ p) α

lemma wignerModeMatrix_eq_modeProj
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (p : Fin 3 → ℝ)
    (s' s : Fin L.mode.ν) :
    wignerModeMatrix L A p s' s =
      modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * L.dual_w s (massShellBoost m A⁻¹ p) α)
        s' := by
  dsimp [wignerModeMatrix, modeProj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma contDiff_wignerModeMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (s' s : Fin L.mode.ν) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => wignerModeMatrix L A p s' s) := by
  unfold wignerModeMatrix
  refine ContDiff.sum fun α _ => ContDiff.sum fun γ _ => ?_
  exact ((L.contDiff_w s' γ).mul contDiff_const).mul
    ((L.contDiff_dual_w s α).comp (contDiff_massShellBoost L.hm A⁻¹))

lemma wignerModeMatrix_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (p : Fin 3 → ℝ) (s' s : Fin L.mode.ν) :
    wignerModeMatrix L 1 p s' s = if s' = s then 1 else 0 := by
  unfold wignerModeMatrix
  have h1 : R.rep (1 : SL2C)⁻¹ = (1 : Matrix ι ι ℂ) := by rw [inv_one, map_one]
  have hb : massShellBoost m (1 : SL2C)⁻¹ p = p := by rw [inv_one, massShellBoost_one]
  simp_rw [h1, hb]
  rw [Finset.sum_comm]
  have h_eq :
      (∑ γ : ι, ∑ α : ι, L.mode.w s' p γ * (1 : Matrix ι ι ℂ) α γ * L.dual_w s p α) =
      ∑ α : ι, L.mode.w s' p α * L.dual_w s p α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α]
    · simp
    · intro γ _ hne
      simp [Matrix.one_apply_ne hne.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α))
  rw [h_eq, L.dual_orthonormal s' s p]

lemma wignerModeMatrix_neg_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (p : Fin 3 → ℝ) (s' s : Fin L.mode.ν) :
    wignerModeMatrix L (-1) p s' s = if s' = s then η else 0 := by
  unfold wignerModeMatrix
  have hinv : (-1 : SL2C)⁻¹ = -1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hinv, massShellBoost_neg_one, rep_neg_one_of_hasSpinParity hε, Finset.sum_comm]
  have h_eq :
      (∑ γ : ι, ∑ α : ι, L.mode.w s' p γ * (η • (1 : Matrix ι ι ℂ)) α γ * L.dual_w s p α) =
      η * ∑ α : ι, L.mode.w s' p α * L.dual_w s p α := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α]
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      ring
    · intro γ _ hne
      simp [Matrix.one_apply_ne hne.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α))
  rw [h_eq, L.dual_orthonormal s' s p]
  split_ifs <;> simp


end ModeMatrixAlgebra

end

end QFT
