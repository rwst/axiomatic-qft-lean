import QFT.OS.Bridge
import QFT.FreeField.Fock
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Extend
import QFT.Scattering.HaagRuelle.RapidDecay

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace FourierTransform
open scoped ContDiff
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

abbrev IndexedSchwartz (ι : Type*) (k : ℕ) : Type _ :=
  (Fin k → ι) → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ

def vacuumIndexedSchwartz (ι : Type*) : IndexedSchwartz ι 0 :=
  fun _ => momentumWavepacketSchwartz 0 0

def translateIndexedSchwartz {ι : Type*} (k : ℕ) (a : Fin 4 → ℝ)
    (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι k :=
  fun α => schwartzDiagTranslateN k a (Φ α)

def indexedPrepend {ι : Type*} (k : ℕ) (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι (k + 1) :=
  fun γ => schwartzPrepend k (Ψ (γ 0)) (Φ (Fin.tail γ))

lemma wightman_congr_eq {ι : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (W : WightmanFamily ι)
    (α₁ : Fin n₁ → ι) (f₁ : SchwartzMap (Fin n₁ → Fin 4 → ℝ) ℂ)
    (α₂ : Fin n₂ → ι) (f₂ : SchwartzMap (Fin n₂ → Fin 4 → ℝ) ℂ)
    (hα : ∀ i : Fin n₁, α₁ i = α₂ (Fin.cast h i))
    (hf : ∀ x : Fin n₂ → Fin 4 → ℝ, f₁ (fun i => x (Fin.cast h i)) = f₂ x) :
    W n₁ α₁ f₁ = W n₂ α₂ f₂ := by
  subst h
  have hα' : α₁ = α₂ := funext hα
  have hf' : f₁ = f₂ := by
    ext x
    exact hf x
  subst hα' hf'
  rfl

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wightmanIndexedVec {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (k : ℕ) (Φ : IndexedSchwartz ι k) :
    WightmanHilbert WData :=
  ∑ α : Fin k → ι, wightmanSchwartzVec WData k α (Φ α)

@[simp]
lemma wightmanIndexedVec_vacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    wightmanIndexedVec WData 0 (vacuumIndexedSchwartz ι) = wightmanVacuum WData := by
  unfold wightmanIndexedVec vacuumIndexedSchwartz
  rw [Fintype.sum_eq_single Fin.elim0 fun α hne => False.elim (hne (Subsingleton.elim _ _))]
  exact wightmanSchwartzVec_compact WData 0 Fin.elim0 (momentumWavepacketCompactSchwartz 0 0)

theorem wightmanTranslate_wightmanIndexedVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (htrans : WightmanTranslationInvariant WData.W)
    (a : Fin 4 → ℝ) (k : ℕ) (Φ : IndexedSchwartz ι k) :
    wightmanTranslate WData htrans a (wightmanIndexedVec WData k Φ) =
      wightmanIndexedVec WData k (translateIndexedSchwartz k a Φ) := by
  unfold wightmanIndexedVec translateIndexedSchwartz
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact wightmanTranslate_wightmanSchwartzVec WData htrans a k α (Φ α)

def starIndexedTest {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun β₀ => ∑ α₀ : ι, S.C α₀ β₀ • schwartzConj (Ψ α₀)

lemma starIndexedTest_involutive {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    starIndexedTest S (starIndexedTest S Ψ) = Ψ := by
  ext β₀ x
  unfold starIndexedTest
  rw [schwartzMap_sum_apply]
  have h_sum_star :
      (∑ α₀ : ι, (S.C α₀ β₀ • schwartzConj (∑ γ : ι, S.C γ α₀ • schwartzConj (Ψ γ))) x) =
        ∑ α₀ : ι, ∑ γ : ι, S.C α₀ β₀ * (star (S.C γ α₀) * Ψ γ x) := by
    refine Finset.sum_congr rfl fun α₀ _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, schwartzConj_apply, schwartzMap_sum_apply,
      Complex.star_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, schwartzConj_apply, Complex.star_def,
      map_mul, starRingEnd_self_apply, ← Complex.star_def]
  rw [h_sum_star, Finset.sum_comm]
  have h_orth :
      (∑ γ : ι, ∑ α₀ : ι, S.C α₀ β₀ * (star (S.C γ α₀) * Ψ γ x)) =
        ∑ γ : ι, ((S.C.map star * S.C) γ β₀) * Ψ γ x := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₀ _ => ?_
    simp only [Matrix.map_apply]
    ring
  rw [h_orth]
  have h_id : S.C.map star * S.C = 1 := mul_eq_one_comm.mp S.involutive
  rw [h_id]
  simp [Matrix.one_apply]

theorem inner_wightmanIndexedVec_indexedPrepend
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j k : ℕ)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Φ₁ : IndexedSchwartz ι j) (Φ₂ : IndexedSchwartz ι k) :
    ⟪wightmanIndexedVec WData (j + 1) (indexedPrepend j Ψ Φ₁),
      wightmanIndexedVec WData k Φ₂⟫_ℂ =
    ⟪wightmanIndexedVec WData j Φ₁,
      wightmanIndexedVec WData (k + 1)
        (indexedPrepend k (starIndexedTest S Ψ) Φ₂)⟫_ℂ := by
  unfold wightmanIndexedVec
  rw [sum_inner, ← (Fin.consEquiv (fun _ : Fin (j + 1) => ι)).sum_comp, Fintype.sum_prod_type]
  have h_ce : ∀ (a : ι) (b : Fin j → ι),
      Fin.consEquiv (fun _ : Fin (j + 1) => ι) (a, b) = Fin.cons a b := fun _ _ => rfl
  simp_rw [h_ce]
  have h_lhs :
      (∑ γ₀ : ι, ∑ γ' : Fin j → ι,
        ⟪wightmanSchwartzVec WData (j + 1) (Fin.cons γ₀ γ')
            (indexedPrepend j Ψ Φ₁ (Fin.cons γ₀ γ')),
          ∑ α' : Fin k → ι, wightmanSchwartzVec WData k α' (Φ₂ α')⟫_ℂ) =
      ∑ γ₀ : ι, ∑ γ' : Fin j → ι, ∑ α' : Fin k → ι, ∑ β₀ : ι, ∑ β' : Fin j → ι,
        (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
          WData.W ((j + 1) + k) (Fin.append ((Fin.cons β₀ β') ∘ Fin.rev) α')
            (borchersConcatSchwartz (j + 1) k (schwartzPrepend j (Ψ γ₀) (Φ₁ γ')) (Φ₂ α')) := by
    refine Finset.sum_congr rfl fun γ₀ _ => Finset.sum_congr rfl fun γ' _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [inner_wightmanSchwartzVec,
      ← (Fin.consEquiv (fun _ : Fin (j + 1) => ι)).sum_comp, Fintype.sum_prod_type]
    simp_rw [h_ce]
    refine Finset.sum_congr rfl fun β₀ _ => Finset.sum_congr rfl fun β' _ => ?_
    have h_prod : (∏ i : Fin (j + 1),
        S.C ((Fin.cons γ₀ γ' : Fin (j + 1) → ι) i) ((Fin.cons β₀ β' : Fin (j + 1) → ι) i)) =
        S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s) := by
      rw [Fin.prod_univ_succ]
      simp
    have h_ind : indexedPrepend j Ψ Φ₁ (Fin.cons γ₀ γ') = schwartzPrepend j (Ψ γ₀) (Φ₁ γ') := by
      dsimp [indexedPrepend]
      rfl
    rw [h_prod, h_ind]
  rw [h_lhs]
  symm
  rw [sum_inner]
  have h_rhs :
      (∑ γ' : Fin j → ι,
        ⟪wightmanSchwartzVec WData j γ' (Φ₁ γ'),
          ∑ δ : Fin (k + 1) → ι, wightmanSchwartzVec WData (k + 1) δ
            (indexedPrepend k (starIndexedTest S Ψ) Φ₂ δ)⟫_ℂ) =
      ∑ γ₀ : ι, ∑ γ' : Fin j → ι, ∑ α' : Fin k → ι, ∑ β₀ : ι, ∑ β' : Fin j → ι,
        (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
          WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
            (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
              (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α'))) := by
    have h_step1 :
        (∑ γ' : Fin j → ι,
          ⟪wightmanSchwartzVec WData j γ' (Φ₁ γ'),
            ∑ δ : Fin (k + 1) → ι, wightmanSchwartzVec WData (k + 1) δ
              (indexedPrepend k (starIndexedTest S Ψ) Φ₂ δ)⟫_ℂ) =
        ∑ γ' : Fin j → ι, ∑ β₀ : ι, ∑ α' : Fin k → ι, ∑ β' : Fin j → ι, ∑ γ₀ : ι,
          (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
            WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
              (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α'))) := by
      refine Finset.sum_congr rfl fun γ' _ => ?_
      rw [inner_sum, ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).sum_comp, Fintype.sum_prod_type]
      have h_cek : ∀ (a : ι) (b : Fin k → ι),
          Fin.consEquiv (fun _ : Fin (k + 1) => ι) (a, b) = Fin.cons a b := fun _ _ => rfl
      simp_rw [h_cek]
      refine Finset.sum_congr rfl fun β₀ _ => Finset.sum_congr rfl fun α' _ => ?_
      rw [inner_wightmanSchwartzVec]
      refine Finset.sum_congr rfl fun β' _ => ?_
      have h_prep : indexedPrepend k (starIndexedTest S Ψ) Φ₂ (Fin.cons β₀ α') =
          ∑ γ₀ : ι, S.C γ₀ β₀ • schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α') := by
        unfold indexedPrepend starIndexedTest
        ext y
        simp [Finset.sum_mul, mul_assoc]
      rw [h_prep, borchersConcatSchwartz_sum_right, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₀ _ => ?_
      rw [borchersConcatSchwartz_smul_right, map_smul, smul_eq_mul]
      ring
    rw [h_step1]
    have h_s1 :
        (∑ γ' : Fin j → ι, ∑ β₀ : ι, ∑ α' : Fin k → ι, ∑ β' : Fin j → ι, ∑ γ₀ : ι,
          (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
            WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
              (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α')))) =
        ∑ γ' : Fin j → ι, ∑ γ₀ : ι, ∑ α' : Fin k → ι, ∑ β₀ : ι, ∑ β' : Fin j → ι,
          (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
            WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
              (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α'))) := by
      refine Finset.sum_congr rfl fun γ' _ => ?_
      rw [Finset.sum_comm]
      have h_inner : ∀ α' : Fin k → ι,
          (∑ β₀ : ι, ∑ β' : Fin j → ι, ∑ γ₀ : ι,
            (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
              WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
                (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                  (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α')))) =
          ∑ γ₀ : ι, ∑ β₀ : ι, ∑ β' : Fin j → ι,
            (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
              WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
                (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                  (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α'))) := by
        intro α'
        have h_b : ∀ β₀ : ι,
            (∑ β' : Fin j → ι, ∑ γ₀ : ι,
              (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
                WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
                  (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                    (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α')))) =
            ∑ γ₀ : ι, ∑ β' : Fin j → ι,
              (S.C γ₀ β₀ * ∏ s : Fin j, S.C (γ' s) (β' s)) *
                WData.W (j + (k + 1)) (Fin.append (β' ∘ Fin.rev) (Fin.cons β₀ α'))
                  (borchersConcatSchwartz j (k + 1) (Φ₁ γ')
                    (schwartzPrepend k (schwartzConj (Ψ γ₀)) (Φ₂ α'))) :=
          fun _ => Finset.sum_comm
        simp_rw [h_b]
        exact Finset.sum_comm
      simp_rw [h_inner]
      exact Finset.sum_comm
    rw [h_s1, Finset.sum_comm]
  rw [h_rhs]
  refine Finset.sum_congr rfl fun γ₀ _ => Finset.sum_congr rfl fun γ' _ =>
    Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β₀ _ =>
      Finset.sum_congr rfl fun β' _ => ?_
  congr 1
  have h_len : j + (k + 1) = (j + 1) + k := by omega
  refine wightman_congr_eq h_len WData.W _ _ _ _ (fun i => ?_) (fun x => ?_)
  · refine Fin.addCases (fun s => ?_) (fun u => ?_) i
    · have h_cast : Fin.cast h_len (Fin.castAdd (k + 1) s) =
          Fin.castAdd k (Fin.castAdd 1 s) := by
        ext; rfl
      rw [h_cast, Fin.append_left, Fin.append_left]
      have h_rev : Fin.rev (Fin.castAdd 1 s) = Fin.succ (Fin.rev s) := by
        ext
        simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_succ]
        omega
      change β' (Fin.rev s) =
        (Fin.cons β₀ β' : Fin (j + 1) → ι) (Fin.rev (Fin.castAdd 1 s))
      rw [h_rev]
      rfl
    · refine Fin.cases ?_ ?_ u
      · have h_cast : Fin.cast h_len (Fin.natAdd j 0) = Fin.castAdd k (Fin.last j) := by
          ext; simp
        rw [h_cast, Fin.append_right, Fin.append_left]
        have h_rev : Fin.rev (Fin.last j) = 0 := by
          ext; simp
        change (Fin.cons β₀ α' : Fin (k + 1) → ι) 0 =
          (Fin.cons β₀ β' : Fin (j + 1) → ι) (Fin.rev (Fin.last j))
        rw [h_rev]
        rfl
      · intro v
        have h_cast : Fin.cast h_len (Fin.natAdd j (Fin.succ v)) = Fin.natAdd (j + 1) v := by
          ext; simp; omega
        rw [h_cast, Fin.append_right, Fin.append_right]
        rfl
  · rw [borchersConcatSchwartz_apply, borchersConcatSchwartz_apply,
      schwartzPrepend_apply, schwartzPrepend_apply, schwartzConj_apply]
    have h_L : (fun s : Fin j => x (Fin.cast h_len (Fin.castAdd (k + 1) (Fin.rev s)))) =
        fun s : Fin j => x (Fin.castAdd k (Fin.rev (Fin.succ s))) := by
      ext s μ
      have h_eq_idx : Fin.cast h_len (Fin.castAdd (k + 1) (Fin.rev s)) =
          Fin.castAdd k (Fin.rev (Fin.succ s)) := by
        ext
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_rev, Fin.val_succ]
        omega
      rw [h_eq_idx]
    have h_M : (fun _ : Fin 1 => x (Fin.cast h_len (Fin.natAdd j 0))) =
        fun _ : Fin 1 => x (Fin.castAdd k (Fin.rev 0)) := by
      ext i μ
      have h_eq_idx : Fin.cast h_len (Fin.natAdd j 0) = Fin.castAdd k (Fin.rev 0) := by
        ext
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_zero, add_zero, Fin.val_castAdd,
          Fin.val_rev]
        omega
      rw [h_eq_idx]
    have h_R : (fun u : Fin k => x (Fin.cast h_len (Fin.natAdd j (Fin.succ u)))) =
        fun u : Fin k => x (Fin.natAdd (j + 1) u) := by
      ext u μ
      have h_eq_idx : Fin.cast h_len (Fin.natAdd j (Fin.succ u)) = Fin.natAdd (j + 1) u := by
        ext
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
        omega
      rw [h_eq_idx]
    rw [h_L, h_M, h_R]
    change star (Φ₁ γ' _) * (star (Ψ γ₀ _) * Φ₂ α' _) =
      star (Ψ γ₀ _ * Φ₁ γ' _) * Φ₂ α' _
    rw [star_mul']
    ring

theorem wightmanIndexedVec_indexedPrepend_swap_of_spacelike
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {η : ℂ} (hloc : LocalCommutativity η WData.W)
    (Ψ₁ Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hsp : ∀ (α₁ α₂ : ι) (x₁ : Fin 1 → Fin 4 → ℝ) (x₂ : Fin 1 → Fin 4 → ℝ),
      x₁ ∈ tsupport (Ψ₁ α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      x₂ ∈ tsupport (Ψ₂ α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      is_spacelike (x₁ 0 - x₂ 0))
    (k : ℕ) (Φ : IndexedSchwartz ι k) :
    wightmanIndexedVec WData (k + 2) (indexedPrepend (k + 1) Ψ₁ (indexedPrepend k Ψ₂ Φ)) =
      η • wightmanIndexedVec WData (k + 2)
        (indexedPrepend (k + 1) Ψ₂ (indexedPrepend k Ψ₁ Φ)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_wightmanBasis_eq_zero WData fun cfg => ?_
  rcases cfg with ⟨j, α, f_c⟩
  rw [inner_sub_right, sub_eq_zero, ← wightmanSchwartzVec_compact]
  let g := f_c.val
  have h_one : ∀ (Ψ_a Ψ_b : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (γ₀ γ₁ : ι)
      (γ_tail : Fin k → ι),
      indexedPrepend (k + 1) Ψ_a (indexedPrepend k Ψ_b Φ)
          (Fin.cons γ₀ (Fin.cons γ₁ γ_tail)) =
        schwartzPrepend (k + 1) (Ψ_a γ₀) (schwartzPrepend k (Ψ_b γ₁) (Φ γ_tail)) := by
    intro _ _ _ _ _
    rfl
  unfold wightmanIndexedVec
  rw [inner_sum, inner_smul_right, inner_sum, Finset.mul_sum,
    ← (Fin.consEquiv (fun _ : Fin (k + 2) => ι)).sum_comp, Fintype.sum_prod_type]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => ι)).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).sum_comp, Fintype.sum_prod_type]
  have h_ce2 : ∀ (a : ι) (b : Fin (k + 1) → ι),
      Fin.consEquiv (fun _ : Fin (k + 2) => ι) (a, b) = Fin.cons a b := fun _ _ => rfl
  have h_ce1 : ∀ (a : ι) (b : Fin k → ι),
      Fin.consEquiv (fun _ : Fin (k + 1) => ι) (a, b) = Fin.cons a b := fun _ _ => rfl
  simp_rw [h_ce2, h_ce1]
  have h_swap_sum :
      (∑ γ₀ : ι, ∑ γ₁ : ι, ∑ γ_tail : Fin k → ι,
        ⟪wightmanSchwartzVec WData j α g,
          wightmanSchwartzVec WData (k + 2) (Fin.cons γ₀ (Fin.cons γ₁ γ_tail))
            (indexedPrepend (k + 1) Ψ₁ (indexedPrepend k Ψ₂ Φ)
              (Fin.cons γ₀ (Fin.cons γ₁ γ_tail)))⟫_ℂ) =
      ∑ γ₀ : ι, ∑ γ₁ : ι, ∑ γ_tail : Fin k → ι,
        η * ⟪wightmanSchwartzVec WData j α g,
          wightmanSchwartzVec WData (k + 2) (Fin.cons γ₁ (Fin.cons γ₀ γ_tail))
            (indexedPrepend (k + 1) Ψ₂ (indexedPrepend k Ψ₁ Φ)
              (Fin.cons γ₁ (Fin.cons γ₀ γ_tail)))⟫_ℂ := by
    refine Finset.sum_congr rfl fun γ₀ _ => Finset.sum_congr rfl fun γ₁ _ =>
      Finset.sum_congr rfl fun γ_tail _ => ?_
    rw [inner_wightmanSchwartzVec, inner_wightmanSchwartzVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h_mul_swap : η * ((∏ i : Fin j, S.C (α i) (β i)) *
        WData.W (j + (k + 2)) (Fin.append (β ∘ Fin.rev) (Fin.cons γ₁ (Fin.cons γ₀ γ_tail)))
          (borchersConcatSchwartz j (k + 2) g
            (indexedPrepend (k + 1) Ψ₂ (indexedPrepend k Ψ₁ Φ)
              (Fin.cons γ₁ (Fin.cons γ₀ γ_tail))))) =
        (∏ i : Fin j, S.C (α i) (β i)) *
          (η * WData.W (j + (k + 2))
            (Fin.append (β ∘ Fin.rev) (Fin.cons γ₁ (Fin.cons γ₀ γ_tail)))
            (borchersConcatSchwartz j (k + 2) g
              (indexedPrepend (k + 1) Ψ₂ (indexedPrepend k Ψ₁ Φ)
                (Fin.cons γ₁ (Fin.cons γ₀ γ_tail))))) := by ring
    rw [h_mul_swap]
    congr 1
    let i₀ : Fin (j + (k + 2)) := ⟨j, by omega⟩
    have hi₀ : i₀.val + 1 < j + (k + 2) := by dsimp [i₀]; omega
    let i₁ : Fin (j + (k + 2)) := ⟨i₀.val + 1, hi₀⟩
    let σ := Equiv.swap i₀ i₁
    have h_i0_eq : i₀ = Fin.natAdd j 0 := Fin.ext (by simp [i₀])
    have h_i1_eq : i₁ = Fin.natAdd j 1 := Fin.ext (by simp [i₀, i₁])
    have h_supp : tsupport (borchersConcatSchwartz j (k + 2) g
          (indexedPrepend (k + 1) Ψ₁ (indexedPrepend k Ψ₂ Φ)
            (Fin.cons γ₀ (Fin.cons γ₁ γ_tail))) : (Fin (j + (k + 2)) → Fin 4 → ℝ) → ℂ) ⊆
        { x | is_spacelike (x i₀ - x i₁) } := by
      intro x hx
      let p₀ : (Fin (j + (k + 2)) → Fin 4 → ℝ) → (Fin 1 → Fin 4 → ℝ) :=
        fun y _ => y i₀
      let p₁ : (Fin (j + (k + 2)) → Fin 4 → ℝ) → (Fin 1 → Fin 4 → ℝ) :=
        fun y _ => y i₁
      have hp₀_cont : Continuous p₀ :=
        continuous_pi fun _ => continuous_apply i₀
      have hp₁_cont : Continuous p₁ :=
        continuous_pi fun _ => continuous_apply i₁
      have h_fn_eq : (borchersConcatSchwartz j (k + 2) g
          (indexedPrepend (k + 1) Ψ₁ (indexedPrepend k Ψ₂ Φ)
            (Fin.cons γ₀ (Fin.cons γ₁ γ_tail))) :
          (Fin (j + (k + 2)) → Fin 4 → ℝ) → ℂ) =
          fun y => (Ψ₁ γ₀ (p₀ y)) * ((Ψ₂ γ₁ (p₁ y)) *
            (star (g (fun s => y (Fin.castAdd (k + 2) (Fin.rev s)))) *
              Φ γ_tail (fun u => y (Fin.natAdd j (Fin.succ (Fin.succ u)))))) := by
        ext y
        rw [borchersConcatSchwartz_apply, h_one Ψ₁ Ψ₂ γ₀ γ₁ γ_tail,
          schwartzPrepend_apply, schwartzPrepend_apply]
        have hy0 : (fun _ : Fin 1 => y (Fin.natAdd j 0)) = p₀ y := by
          ext a μ; rw [← h_i0_eq]
        have hy1 : (fun _ : Fin 1 => y (Fin.natAdd j (Fin.succ 0))) = p₁ y := by
          ext a μ
          change y (Fin.natAdd j 1) μ = y i₁ μ
          rw [h_i1_eq]
        rw [hy0, hy1]
        simp only [Complex.star_def]
        ring
      have h_ts0 : p₀ x ∈ tsupport (Ψ₁ γ₀ : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
        rw [h_fn_eq] at hx
        exact tsupport_comp_subset_preimage (Ψ₁ γ₀ : (Fin 1 → Fin 4 → ℝ) → ℂ)
          hp₀_cont (tsupport_mul_subset_left hx)
      have h_ts1 : p₁ x ∈ tsupport (Ψ₂ γ₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
        rw [h_fn_eq] at hx
        exact tsupport_comp_subset_preimage (Ψ₂ γ₁ : (Fin 1 → Fin 4 → ℝ) → ℂ)
          hp₁_cont (tsupport_mul_subset_left (tsupport_mul_subset_right hx))
      exact hsp γ₀ γ₁ (p₀ x) (p₁ x) h_ts0 h_ts1
    have h_α_eq : (Fin.append (β ∘ Fin.rev) (Fin.cons γ₀ (Fin.cons γ₁ γ_tail))) ∘ σ =
        Fin.append (β ∘ Fin.rev) (Fin.cons γ₁ (Fin.cons γ₀ γ_tail)) := by
      ext r
      refine Fin.addCases (fun s => ?_) (fun u => ?_) r
      · have h_ne0 : Fin.castAdd (k + 2) s ≠ i₀ := fun h => by
          have := congrArg Fin.val h; simp [i₀] at this; omega
        have h_ne1 : Fin.castAdd (k + 2) s ≠ i₁ := fun h => by
          have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
        simp only [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne h_ne0 h_ne1,
          Fin.append_left]
      · refine Fin.cases ?_ (fun u' => Fin.cases ?_ (fun v => ?_) u') u
        · have h_eq0 : Fin.natAdd j 0 = i₀ := h_i0_eq.symm
          rw [Function.comp_apply, h_eq0, Equiv.swap_apply_left, h_i1_eq, h_i0_eq,
            Fin.append_right, Fin.append_right]
          rfl
        · have h_eq1 : Fin.natAdd j (Fin.succ 0) = i₁ := by rw [h_i1_eq]; rfl
          rw [Function.comp_apply, h_eq1, Equiv.swap_apply_right, h_i0_eq, h_i1_eq,
            Fin.append_right, Fin.append_right]
          rfl
        · have h_ne0 : Fin.natAdd j (Fin.succ (Fin.succ v)) ≠ i₀ := fun h => by
            have := congrArg Fin.val h; simp [i₀] at this
          have h_ne1 : Fin.natAdd j (Fin.succ (Fin.succ v)) ≠ i₁ := fun h => by
            have := congrArg Fin.val h; simp [i₀, i₁] at this
          simp only [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne h_ne0 h_ne1,
            Fin.append_right]
          rfl
    have h_f_eq : ∀ x : Fin (j + (k + 2)) → Fin 4 → ℝ,
        (borchersConcatSchwartz j (k + 2) g
          (indexedPrepend (k + 1) Ψ₂ (indexedPrepend k Ψ₁ Φ)
            (Fin.cons γ₁ (Fin.cons γ₀ γ_tail)))) (x ∘ σ) =
        (borchersConcatSchwartz j (k + 2) g
          (indexedPrepend (k + 1) Ψ₁ (indexedPrepend k Ψ₂ Φ)
            (Fin.cons γ₀ (Fin.cons γ₁ γ_tail)))) x := by
      intro x
      rw [borchersConcatSchwartz_apply, borchersConcatSchwartz_apply,
        h_one Ψ₂ Ψ₁ γ₁ γ₀ γ_tail, h_one Ψ₁ Ψ₂ γ₀ γ₁ γ_tail,
        schwartzPrepend_apply, schwartzPrepend_apply,
        schwartzPrepend_apply, schwartzPrepend_apply]
      have hL : (fun s : Fin j => (x ∘ σ) (Fin.castAdd (k + 2) (Fin.rev s))) =
          fun s : Fin j => x (Fin.castAdd (k + 2) (Fin.rev s)) := by
        ext s μ
        have h_ne0 : Fin.castAdd (k + 2) (Fin.rev s) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; simp [i₀] at this; omega
        have h_ne1 : Fin.castAdd (k + 2) (Fin.rev s) ≠ i₁ := fun h => by
          have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
        simp [σ, Equiv.swap_apply_of_ne_of_ne h_ne0 h_ne1]
      have h0 : (fun _ : Fin 1 => (x ∘ σ) (Fin.natAdd j 0)) =
          fun _ : Fin 1 => x (Fin.natAdd j (Fin.succ 0)) := by
        ext a μ
        change x (σ (Fin.natAdd j 0)) μ = x (Fin.natAdd j 1) μ
        rw [← h_i0_eq, Equiv.swap_apply_left, h_i1_eq]
      have h1 : (fun _ : Fin 1 => (x ∘ σ) (Fin.natAdd j (Fin.succ 0))) =
          fun _ : Fin 1 => x (Fin.natAdd j 0) := by
        ext a μ
        have h_arg : Fin.natAdd j (Fin.succ (0 : Fin (k + 1))) = i₁ := by rw [h_i1_eq]; rfl
        rw [Function.comp_apply, h_arg, Equiv.swap_apply_right, h_i0_eq]
      have hT : (fun u : Fin k => (x ∘ σ) (Fin.natAdd j (Fin.succ (Fin.succ u)))) =
          fun u : Fin k => x (Fin.natAdd j (Fin.succ (Fin.succ u))) := by
        ext u μ
        have h_ne0 : Fin.natAdd j (Fin.succ (Fin.succ u)) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; simp [i₀] at this
        have h_ne1 : Fin.natAdd j (Fin.succ (Fin.succ u)) ≠ i₁ := fun h => by
          have := congrArg Fin.val h; simp [i₀, i₁] at this
        simp [σ, Equiv.swap_apply_of_ne_of_ne h_ne0 h_ne1]
      rw [hL, h0, h1]
      change star (g _) * (Ψ₂ γ₁ _ * (Ψ₁ γ₀ _ * Φ γ_tail (fun u => (x ∘ σ) _))) =
        star (g _) * (Ψ₁ γ₀ _ * (Ψ₂ γ₁ _ * Φ γ_tail _))
      rw [hT]
      ring
    have h_loc_eq := hloc (j + (k + 2)) i₀ hi₀
      (Fin.append (β ∘ Fin.rev) (Fin.cons γ₀ (Fin.cons γ₁ γ_tail)))
      (borchersConcatSchwartz j (k + 2) g
        (indexedPrepend (k + 1) Ψ₁ (indexedPrepend k Ψ₂ Φ) (Fin.cons γ₀ (Fin.cons γ₁ γ_tail))))
      (borchersConcatSchwartz j (k + 2) g
        (indexedPrepend (k + 1) Ψ₂ (indexedPrepend k Ψ₁ Φ) (Fin.cons γ₁ (Fin.cons γ₀ γ_tail))))
      h_supp h_f_eq
    rw [h_α_eq] at h_loc_eq
    exact h_loc_eq
  rw [h_swap_sum]
  rw [Finset.sum_comm]

def dualModeWavepacket {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) (f : SmoothWavepacket) : SmoothWavepacket where
  amp p := D.dual_w s p α * f.amp p
  smooth := (D.contDiff_dual_w s α).mul f.smooth
  compactSupport := f.compactSupport.mul_left

lemma dualModeWavepacket_apply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) (f : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (dualModeWavepacket D s α f).amp p = D.dual_w s p α * f.amp p := rfl

lemma tsupport_dualModeWavepacket_subset {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) (f : SmoothWavepacket) :
    tsupport (dualModeWavepacket D s α f).amp ⊆ tsupport f.amp :=
  tsupport_mul_subset_right

lemma velocitySupport_dualModeWavepacket_subset {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) (f : SmoothWavepacket) :
    velocitySupport m (dualModeWavepacket D s α f) ⊆ velocitySupport m f := by
  rintro v ⟨p, hp, rfl⟩
  exact ⟨p, tsupport_dualModeWavepacket_subset D s α f hp, rfl⟩

def haagRuelleIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun α => haagRuelleTestFn m M D.hm D.hM (dualModeWavepacket D s α f) t

def haagRuelleDerivIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun α => haagRuelleDerivTestFn m M D.hm D.hM (dualModeWavepacket D s α f) t

def haagRuelleCoreIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun α => haagRuelleCoreTestFn m M D.hm D.hM (dualModeWavepacket D s α f) r hr t

def haagRuelleTailIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun α => haagRuelleTailTestFn m M D.hm D.hM (dualModeWavepacket D s α f) r hr t

def haagRuelleAdjIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  starIndexedTest S (haagRuelleIndexedTest D s f t)

def haagRuelleApply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) (k : ℕ)
    (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι (k + 1) :=
  indexedPrepend k (haagRuelleIndexedTest D s f t) Φ

def haagRuelleDerivApply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) (k : ℕ)
    (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι (k + 1) :=
  indexedPrepend k (haagRuelleDerivIndexedTest D s f t) Φ

def haagRuelleCoreApply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ)
    (k : ℕ) (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι (k + 1) :=
  indexedPrepend k (haagRuelleCoreIndexedTest D s f r hr t) Φ

def haagRuelleTailApply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ)
    (k : ℕ) (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι (k + 1) :=
  indexedPrepend k (haagRuelleTailIndexedTest D s f r hr t) Φ

def haagRuelleAdjApply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) (k : ℕ)
    (Φ : IndexedSchwartz ι k) : IndexedSchwartz ι (k + 1) :=
  indexedPrepend k (haagRuelleAdjIndexedTest D s f t) Φ

lemma haagRuelleApply_eq_core_add_tail {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ)
    (k : ℕ) (Φ : IndexedSchwartz ι k) (γ : Fin (k + 1) → ι) :
    haagRuelleApply D s f t k Φ γ =
      haagRuelleCoreApply D s f r hr t k Φ γ + haagRuelleTailApply D s f r hr t k Φ γ := by
  dsimp [haagRuelleApply, haagRuelleCoreApply, haagRuelleTailApply, indexedPrepend,
    haagRuelleIndexedTest, haagRuelleCoreIndexedTest, haagRuelleTailIndexedTest]
  rw [haagRuelleTestFn_eq_core_add_tail m M D.hm D.hM (dualModeWavepacket D s (γ 0) f) r hr t,
    schwartzPrepend_add_left]

lemma wightmanIndexedVec_haagRuelleApply_eq_core_add_tail
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ)
    (k : ℕ) (Φ : IndexedSchwartz ι k) :
    wightmanIndexedVec D.wightman.WData (k + 1) (haagRuelleApply D s f t k Φ) =
      wightmanIndexedVec D.wightman.WData (k + 1) (haagRuelleCoreApply D s f r hr t k Φ) +
        wightmanIndexedVec D.wightman.WData (k + 1) (haagRuelleTailApply D s f r hr t k Φ) := by
  unfold wightmanIndexedVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [haagRuelleApply_eq_core_add_tail, map_add]

theorem inner_haagRuelleApply_eq_adj {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) (j k : ℕ)
    (Φ₁ : IndexedSchwartz ι j) (Φ₂ : IndexedSchwartz ι k) :
    ⟪wightmanIndexedVec D.wightman.WData (j + 1) (haagRuelleApply D s f t j Φ₁),
      wightmanIndexedVec D.wightman.WData k Φ₂⟫_ℂ =
    ⟪wightmanIndexedVec D.wightman.WData j Φ₁,
      wightmanIndexedVec D.wightman.WData (k + 1) (haagRuelleAdjApply D s f t k Φ₂)⟫_ℂ :=
  inner_wightmanIndexedVec_indexedPrepend D.wightman.WData j k
    (haagRuelleIndexedTest D s f t) Φ₁ Φ₂

theorem tendsto_schwartzPrepend_haagRuelle_deriv {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (k : ℕ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (t : ℝ) :
    Tendsto
      (fun h : ℝ =>
        h⁻¹ • (schwartzPrepend k (haagRuelleTestFn m M hm hM f (t + h)) F -
          schwartzPrepend k (haagRuelleTestFn m M hm hM f t) F))
      (𝓝[≠] 0) (𝓝 (schwartzPrepend k (haagRuelleDerivTestFn m M hm hM f t) F)) := by
  have h_eq :
      (fun h : ℝ =>
        h⁻¹ • (schwartzPrepend k (haagRuelleTestFn m M hm hM f (t + h)) F -
          schwartzPrepend k (haagRuelleTestFn m M hm hM f t) F)) =
      fun h : ℝ => schwartzPrepend k
        (h⁻¹ • (haagRuelleTestFn m M hm hM f (t + h) - haagRuelleTestFn m M hm hM f t)) F := by
    funext h
    ext x
    simp only [_root_.smul_apply, _root_.sub_apply, schwartzPrepend_apply, Complex.real_smul]
    ring
  rw [h_eq]
  let L_lin : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →ₗ[ℂ]
      SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ :=
    { toFun := fun ψ => schwartzPrepend k ψ F
      map_add' := fun ψ₁ ψ₂ => schwartzPrepend_add_left k ψ₁ ψ₂ F
      map_smul' := fun c ψ => schwartzPrepend_smul_left k c ψ F }
  have h_cont : Continuous L_lin := by
    have h_with1 := schwartz_withSeminorms ℝ (Fin 1 → Fin 4 → ℝ) ℂ
    have h_with2 := schwartz_withSeminorms ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ
    refine WithSeminorms.continuous_of_isBounded h_with1 h_with2
      (L_lin.restrictScalars ℝ) fun ⟨l, d⟩ => ?_
    let C_F : ℝ :=
      (∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
        (SchwartzMap.seminorm ℝ 0 (d - q) F + SchwartzMap.seminorm ℝ l (d - q) F)) + 1
    have hCF_pos : 0 < C_F := by
      dsimp [C_F]
      have h_nn : 0 ≤ ∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
          (SchwartzMap.seminorm ℝ 0 (d - q) F + SchwartzMap.seminorm ℝ l (d - q) F) :=
        Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      linarith
    let s : Finset (ℕ × ℕ) := Finset.Iic (l, d)
    let fam := schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ
    refine ⟨s, ⟨C_F, hCF_pos.le⟩, fun ψ => ?_⟩
    simp only [SchwartzMap.schwartzSeminormFamily_apply, Seminorm.comp_apply,
      LinearMap.coe_restrictScalars]
    change SchwartzMap.seminorm ℝ l d (schwartzPrepend k ψ F) ≤ C_F * (s.sup fam) ψ
    refine (seminorm_schwartzPrepend_le k l d ψ F).trans ?_
    have hs_nn : 0 ≤ (s.sup fam) ψ := apply_nonneg _ _
    have h_sum_le :
        (∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
          (SchwartzMap.seminorm ℝ l q ψ * SchwartzMap.seminorm ℝ 0 (d - q) F +
            SchwartzMap.seminorm ℝ 0 q ψ * SchwartzMap.seminorm ℝ l (d - q) F)) ≤
        (∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
          (SchwartzMap.seminorm ℝ 0 (d - q) F + SchwartzMap.seminorm ℝ l (d - q) F)) *
          (s.sup fam) ψ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have h_in1 : (l, q) ∈ s := Finset.mem_Iic.mpr ⟨le_rfl, hqd⟩
      have h_in2 : (0, q) ∈ s := Finset.mem_Iic.mpr ⟨Nat.zero_le l, hqd⟩
      have hle1 : fam (l, q) ψ ≤ (s.sup fam) ψ :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) h_in1) ψ
      have hle2 : fam (0, q) ψ ≤ (s.sup fam) ψ :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) h_in2) ψ
      change SchwartzMap.seminorm ℝ l q ψ ≤ (s.sup fam) ψ at hle1
      change SchwartzMap.seminorm ℝ 0 q ψ ≤ (s.sup fam) ψ at hle2
      have h_term :
          SchwartzMap.seminorm ℝ l q ψ * SchwartzMap.seminorm ℝ 0 (d - q) F +
            SchwartzMap.seminorm ℝ 0 q ψ * SchwartzMap.seminorm ℝ l (d - q) F ≤
          (SchwartzMap.seminorm ℝ 0 (d - q) F + SchwartzMap.seminorm ℝ l (d - q) F) *
            (s.sup fam) ψ := by
        have hF0 := apply_nonneg (SchwartzMap.seminorm ℝ 0 (d - q)) F
        have hFl := apply_nonneg (SchwartzMap.seminorm ℝ l (d - q)) F
        nlinarith
      calc (d.choose q : ℝ) *
            (SchwartzMap.seminorm ℝ l q ψ * SchwartzMap.seminorm ℝ 0 (d - q) F +
              SchwartzMap.seminorm ℝ 0 q ψ * SchwartzMap.seminorm ℝ l (d - q) F)
          ≤ (d.choose q : ℝ) *
              ((SchwartzMap.seminorm ℝ 0 (d - q) F + SchwartzMap.seminorm ℝ l (d - q) F) *
                (s.sup fam) ψ) :=
            mul_le_mul_of_nonneg_left h_term (Nat.cast_nonneg _)
        _ = _ := by ring
    refine h_sum_le.trans (mul_le_mul_of_nonneg_right ?_ hs_nn)
    dsimp [C_F]
    linarith
  let L : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ :=
    { L_lin with cont := h_cont }
  exact (L.continuous.tendsto _).comp (tendsto_haagRuelleTestFn_timeDeriv m M hm hM f t)

theorem hasDerivAt_wightmanIndexedVec_haagRuelleApply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (k : ℕ)
    (Φ : IndexedSchwartz ι k) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => wightmanIndexedVec D.wightman.WData (k + 1)
        (haagRuelleApply D s f τ k Φ))
      (wightmanIndexedVec D.wightman.WData (k + 1) (haagRuelleDerivApply D s f t k Φ)) t := by
  unfold wightmanIndexedVec haagRuelleApply haagRuelleDerivApply
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h_each : ∀ γ : Fin (k + 1) → ι,
      Tendsto
        (fun h : ℝ =>
          h⁻¹ • (wightmanSchwartzVec D.wightman.WData (k + 1) γ
              (schwartzPrepend k (haagRuelleIndexedTest D s f (t + h) (γ 0)) (Φ (Fin.tail γ))) -
            wightmanSchwartzVec D.wightman.WData (k + 1) γ
              (schwartzPrepend k (haagRuelleIndexedTest D s f t (γ 0)) (Φ (Fin.tail γ)))))
        (𝓝[≠] 0)
        (𝓝 (wightmanSchwartzVec D.wightman.WData (k + 1) γ
          (schwartzPrepend k (haagRuelleDerivIndexedTest D s f t (γ 0)) (Φ (Fin.tail γ))))) := by
    intro γ
    let Wvec := wightmanSchwartzVec D.wightman.WData (k + 1) γ
    have h_sm : (fun h : ℝ =>
        h⁻¹ • (Wvec (schwartzPrepend k (haagRuelleIndexedTest D s f (t + h) (γ 0))
            (Φ (Fin.tail γ))) -
          Wvec (schwartzPrepend k (haagRuelleIndexedTest D s f t (γ 0)) (Φ (Fin.tail γ))))) =
        fun h : ℝ => Wvec (h⁻¹ • (schwartzPrepend k (haagRuelleIndexedTest D s f (t + h) (γ 0))
            (Φ (Fin.tail γ)) -
          schwartzPrepend k (haagRuelleIndexedTest D s f t (γ 0)) (Φ (Fin.tail γ)))) := by
      ext h
      rw [← map_sub, ← ContinuousLinearMap.map_smul_of_tower]
    rw [h_sm]
    exact (Wvec.continuous.tendsto _).comp
      (tendsto_schwartzPrepend_haagRuelle_deriv D.hm D.hM
        (dualModeWavepacket D s (γ 0) f) k (Φ (Fin.tail γ)) t)
  have h_sum := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1) → ι)) fun γ _ => h_each γ
  refine h_sum.congr fun h => ?_
  dsimp [indexedPrepend]
  rw [← Finset.sum_sub_distrib, ← Finset.smul_sum]

theorem exists_haagRuelleCoreApply_comm_of_velocityDisjoint
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {f₁ f₂ : SmoothWavepacket} (hdisj : VelocityDisjoint m f₁ f₂) :
    ∃ (r : ℝ) (hr : 0 < r) (T₀ : ℝ), 0 < T₀ ∧
      ∀ (s₁ s₂ : Fin D.mode.ν) (t : ℝ), T₀ ≤ |t| →
        ∀ (k : ℕ) (Φ : IndexedSchwartz ι k),
          wightmanIndexedVec D.wightman.WData (k + 2)
            (haagRuelleCoreApply D s₁ f₁ r hr t (k + 1)
              (haagRuelleCoreApply D s₂ f₂ r hr t k Φ)) =
          η • wightmanIndexedVec D.wightman.WData (k + 2)
            (haagRuelleCoreApply D s₂ f₂ r hr t (k + 1)
              (haagRuelleCoreApply D s₁ f₁ r hr t k Φ)) := by
  obtain ⟨d_sep, hd_pos, h_sep⟩ := exists_pos_sep_of_velocityDisjoint D.hm hdisj
  let r : ℝ := d_sep / 6
  have hr : 0 < r := by positivity
  refine ⟨r, hr, 1, zero_lt_one, fun s₁ s₂ t ht k Φ => ?_⟩
  refine wightmanIndexedVec_indexedPrepend_swap_of_spacelike D.wightman.WData D.locality
    (haagRuelleCoreIndexedTest D s₁ f₁ r hr t)
    (haagRuelleCoreIndexedTest D s₂ f₂ r hr t) ?_ k Φ
  intro α₁ α₂ x₁ x₂ hx₁ hx₂
  have hx₁' : x₁ ∈ tsupport (velocityConeCutoff m D.hm
      (dualModeWavepacket D s₁ α₁ f₁) r hr t) :=
    tsupport_timeModCoreTestFn_subset D.hm (dualModeWavepacket D s₁ α₁ f₁) _ _ _ r hr t hx₁
  have hx₂' : x₂ ∈ tsupport (velocityConeCutoff m D.hm
      (dualModeWavepacket D s₂ α₂ f₂) r hr t) :=
    tsupport_timeModCoreTestFn_subset D.hm (dualModeWavepacket D s₂ α₂ f₂) _ _ _ r hr t hx₂
  have h_sep_modes : ∀ v₁ ∈ velocitySupport m (dualModeWavepacket D s₁ α₁ f₁),
      ∀ v₂ ∈ velocitySupport m (dualModeWavepacket D s₂ α₂ f₂), d_sep ≤ ‖v₁ - v₂‖ :=
    fun v₁ hv₁ v₂ hv₂ => h_sep v₁
      (velocitySupport_dualModeWavepacket_subset D s₁ α₁ f₁ hv₁) v₂
      (velocitySupport_dualModeWavepacket_subset D s₂ α₂ f₂ hv₂)
  exact spacelike_velocityConeCutoffs_of_radius D.hm hr (by dsimp [r]; linarith)
    h_sep_modes ht hx₁' hx₂'

def haagRuelleVacCreate {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) : D.Hilbert :=
  wightmanIndexedVec D.wightman.WData 1 (haagRuelleApply D s f t 0 (vacuumIndexedSchwartz ι))

def haagRuelleDerivVacCreate {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) : D.Hilbert :=
  wightmanIndexedVec D.wightman.WData 1
    (haagRuelleDerivApply D s f t 0 (vacuumIndexedSchwartz ι))

def haagRuelleAdjVacCreate {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) : D.Hilbert :=
  wightmanIndexedVec D.wightman.WData 1
    (haagRuelleAdjApply D s f t 0 (vacuumIndexedSchwartz ι))

lemma haagRuelleVacCreate_eq_sum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleVacCreate D s f t =
      ∑ α : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α)
        (haagRuelleIndexedTest D s f t α) := by
  unfold haagRuelleVacCreate wightmanIndexedVec haagRuelleApply indexedPrepend
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_eq : (fun _ : Fin 1 => α) = (Equiv.funUnique (Fin 1) ι).symm α := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h_eq]
  have h_vac : (vacuumIndexedSchwartz ι (Fin.tail ((Equiv.funUnique (Fin 1) ι).symm α))) =
      momentumWavepacketSchwartz 0 0 := rfl
  rw [h_vac, schwartzPrepend_zero_vac]
  rfl

lemma haagRuelleDerivVacCreate_eq_sum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleDerivVacCreate D s f t =
      ∑ α : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α)
        (haagRuelleDerivIndexedTest D s f t α) := by
  unfold haagRuelleDerivVacCreate wightmanIndexedVec haagRuelleDerivApply indexedPrepend
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_eq : (fun _ : Fin 1 => α) = (Equiv.funUnique (Fin 1) ι).symm α := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h_eq]
  have h_vac : (vacuumIndexedSchwartz ι (Fin.tail ((Equiv.funUnique (Fin 1) ι).symm α))) =
      momentumWavepacketSchwartz 0 0 := rfl
  rw [h_vac, schwartzPrepend_zero_vac]
  rfl

lemma haagRuelleAdjVacCreate_eq_sum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleAdjVacCreate D s f t =
      ∑ α : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α)
        (haagRuelleAdjIndexedTest D s f t α) := by
  unfold haagRuelleAdjVacCreate wightmanIndexedVec haagRuelleAdjApply indexedPrepend
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_eq : (fun _ : Fin 1 => α) = (Equiv.funUnique (Fin 1) ι).symm α := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h_eq]
  have h_vac : (vacuumIndexedSchwartz ι (Fin.tail ((Equiv.funUnique (Fin 1) ι).symm α))) =
      momentumWavepacketSchwartz 0 0 := rfl
  rw [h_vac, schwartzPrepend_zero_vac]
  rfl

lemma tsupport_massShellCutoff_bounds {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {q : Fin 4 → ℝ} (hq : q ∈ tsupport (massShellCutoff m M hm hM)) :
    m / 4 ≤ q 0 ∧
      |minkowskiInner q q - m ^ 2| ≤ 2 * massShellGapDelta m M ∧
      minkowskiInner q q < M ^ 2 := by
  let S_closed : Set (Fin 4 → ℝ) :=
    { x | m / 4 ≤ x 0 ∧ |minkowskiInner x x - m ^ 2| ≤ 2 * massShellGapDelta m M }
  have h_closed : IsClosed S_closed := by
    have hc1 : IsClosed { x : Fin 4 → ℝ | m / 4 ≤ x 0 } :=
      isClosed_le continuous_const (continuous_apply 0)
    have hc2 : IsClosed
        { x : Fin 4 → ℝ | |minkowskiInner x x - m ^ 2| ≤ 2 * massShellGapDelta m M } :=
      isClosed_le
        (((contDiff_minkowskiInner_self.continuous).sub continuous_const).abs)
        continuous_const
    exact hc1.inter hc2
  have h_sub : Function.support (massShellCutoff m M hm hM) ⊆ S_closed := by
    intro x hx
    rw [Function.mem_support] at hx
    have hb := massShellCutoff_support_bounds hm hM hx
    exact ⟨hb.1.le, hb.2.1⟩
  have hqS : q ∈ S_closed := closure_minimal h_sub h_closed hq
  have h_sub_delta := massShellGapDelta_four_le_sub (m := m) (M := M)
  have h_pos_delta := massShellGapDelta_pos hm hM
  have h_lt_M : minkowskiInner q q < M ^ 2 := by
    have := abs_le.mp hqS.2
    linarith
  exact ⟨hqS.1, hqS.2, h_lt_M⟩

lemma minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem
    {m M : ℝ} (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket) (t : ℝ)
    {q : Fin 4 → ℝ} (hq : q ∉ tsupport (massShellCutoff m M hm hM)) :
    minkowskiFourier (haagRuelleTestFn m M hm hM f t) (fun _ => -q) = 0 := by
  rw [minkowskiFourier_haagRuelleTestFn]
  have hc0 : massShellCutoff m M hm hM q = 0 := image_eq_zero_of_notMem_tsupport hq
  unfold timeModMomAmp haagRuelleBaseAmp
  rw [hc0]
  simp

lemma minkowskiFourier_haagRuelleDerivTestFn_eq_zero_of_notMem
    {m M : ℝ} (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket) (t : ℝ)
    {q : Fin 4 → ℝ} (hq : q ∉ tsupport (massShellCutoff m M hm hM)) :
    minkowskiFourier (haagRuelleDerivTestFn m M hm hM f t) (fun _ => -q) = 0 := by
  unfold haagRuelleDerivTestFn
  rw [minkowskiFourier_timeModTestFn]
  have hc0 : massShellCutoff m M hm hM q = 0 := image_eq_zero_of_notMem_tsupport hq
  unfold timeModMomAmp haagRuelleDerivBaseAmp haagRuelleBaseAmp
  rw [hc0]
  simp

lemma twoPoint_borchersConcat_eq_massShell_of_right_cutoff
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (β : Fin 2 → ι) (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hψ₂ : ∀ q : Fin 4 → ℝ, q ∉ tsupport (massShellCutoff m M D.hm D.hM) →
      minkowskiFourier ψ₂ (fun _ => -q) = 0) :
    D.wightman.WData.W 2 β (borchersConcatSchwartz 1 1 ψ₁ ψ₂) =
      massShellTwoPointW m D.C_shell D.hC 2 β (borchersConcatSchwartz 1 1 ψ₁ ψ₂) := by
  refine D.twoPoint_shell β (borchersConcatSchwartz 1 1 ψ₁ ψ₂) ?_
  let U : Set (Fin 2 → Fin 4 → ℝ) :=
    { p | -p 1 ∉ tsupport (massShellCutoff m M D.hm D.hM) }
  have hU_open : IsOpen U :=
    (isClosed_tsupport (massShellCutoff m M D.hm D.hM)).isOpen_compl.preimage
      (by fun_prop : Continuous fun p : Fin 2 → Fin 4 → ℝ => -p 1)
  have hU_sub : { p : Fin 2 → Fin 4 → ℝ |
      p 0 + p 1 = 0 ∧ (p 0 = 0 ∨ p 0 ∈ continuumCone M) } ⊆ U := by
    intro p ⟨h_sum, h_cases⟩
    have hp0_eq : -p 1 = p 0 := by
      ext μ
      have hμ := congr_fun h_sum μ
      simp only [Pi.add_apply, Pi.zero_apply] at hμ
      simp only [Pi.neg_apply]
      linarith
    dsimp [U]
    rw [hp0_eq]
    intro hp_ts
    have hb := tsupport_massShellCutoff_bounds D.hm D.hM hp_ts
    rcases h_cases with hp0 | hpM
    · rw [hp0] at hb
      simp at hb
      linarith [D.hm]
    · linarith [hpM.2, hb.2.2]
  refine ⟨U, hU_open, hU_sub, fun p hp => ?_⟩
  rw [minkowskiFourier_borchersProduct_eq 1 1 ψ₁ ψ₂ _
    (borchersConcatSchwartz_apply 1 1 ψ₁ ψ₂) p]
  have h_right : minkowskiFourier ψ₂ (fun i => p (Fin.natAdd 1 i)) = 0 := by
    have h_arg : (fun i : Fin 1 => p (Fin.natAdd 1 i)) = fun _ => -(-p 1) := by
      ext i μ
      rw [Subsingleton.elim i 0]
      simp [Fin.natAdd]
    rw [h_arg]
    exact hψ₂ (-p 1) hp
  rw [h_right, mul_zero]

lemma continuous_smoothWavepacket_normSq (f : SmoothWavepacket) :
    Continuous (fun p : Fin 3 → ℝ => ‖f.amp p‖ ^ 2) :=
  (continuous_pow 2).comp f.smooth.continuous.norm

lemma smoothWavepacket_normSq_integrable (f : SmoothWavepacket) :
    Integrable (fun p : Fin 3 → ℝ => ‖f.amp p‖ ^ 2) volume :=
  (continuous_smoothWavepacket_normSq f).integrable_of_hasCompactSupport
    (HasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) f.compactSupport (by simp))

def fockOneParticleFun (ν : ℕ) (s : Fin ν) (f : SmoothWavepacket) :
    FockSectorDom ν 1 → ℂ :=
  fun x => if x.2 0 = s then f.amp (x.1 0) else 0

lemma measurable_fockOneParticleFun (ν : ℕ) (s : Fin ν) (f : SmoothWavepacket) :
    Measurable (fockOneParticleFun ν s f) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_singleton s).preimage ((measurable_pi_apply 0).comp measurable_snd)
  · exact f.smooth.continuous.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)

lemma memLp_fockOneParticleFun (ν : ℕ) (s : Fin ν) (f : SmoothWavepacket) :
    MemLp (fockOneParticleFun ν s f) 2 (fockSectorMeasure ν 1) := by
  have hm := measurable_fockOneParticleFun ν s f
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  let eu := (MeasurableEquiv.funUnique (Fin 1) (Fin 3 → ℝ)).symm
  let mp_u := (volume_preserving_funUnique (Fin 1) (Fin 3 → ℝ)).symm
  have h_amp_int : Integrable (fun p : Fin 3 → ℝ => ‖f.amp p‖ ^ 2) volume :=
    smoothWavepacket_normSq_integrable f
  have h_k_int : Integrable (fun k : Fin 1 → Fin 3 → ℝ => ‖f.amp (k 0)‖ ^ 2) volume :=
    (mp_u.integrable_comp_emb eu.measurableEmbedding).mp h_amp_int
  let h_dom : FockSectorDom ν 1 → ℝ := fun x => ‖f.amp (x.1 0)‖ ^ 2 * (1 : ℝ)
  have h_dom_int : Integrable h_dom (fockSectorMeasure ν 1) :=
    h_k_int.mul_prod (integrable_const (1 : ℝ))
  refine h_dom_int.mono' ((hm.norm).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  dsimp [h_dom, fockOneParticleFun]
  rw [abs_of_nonneg (sq_nonneg _), mul_one]
  split_ifs
  · exact le_rfl
  · simp

def fockOneParticleVec (ν : ℕ) (s : Fin ν) (f : SmoothWavepacket) : FockHilbert ν :=
  liftSectorToFock ν 1 (fockOneParticleFun ν s f)
    (measurable_fockOneParticleFun ν s f) (memLp_fockOneParticleFun ν s f)

lemma integral_fockSectorMeasure_complex {ν r : ℕ}
    {h : FockSectorDom ν r → ℂ} (hh : Integrable h (fockSectorMeasure ν r)) :
    (∫ x : FockSectorDom ν r, h x ∂(fockSectorMeasure ν r)) =
      ∑ s : Fin r → Fin ν, ∫ k : Fin r → Fin 3 → ℝ, h (k, s) ∂volume := by
  unfold fockSectorMeasure at hh ⊢
  rw [integral_prod_symm _ hh, integral_fintype_count]

theorem inner_fockOneParticleVec_eq (ν : ℕ) (s₁ s₂ : Fin ν)
    (f₁ f₂ : SmoothWavepacket) :
    ⟪fockOneParticleVec ν s₁ f₁, fockOneParticleVec ν s₂ f₂⟫_ℂ =
      if s₁ = s₂ then ∫ p : Fin 3 → ℝ, star (f₁.amp p) * f₂.amp p else 0 := by
  unfold fockOneParticleVec
  rw [inner_liftSectorToFock_eq]
  have h1 := memLp_fockOneParticleFun ν s₁ f₁
  have h2 := memLp_fockOneParticleFun ν s₂ f₂
  have h_prod_int : Integrable
      (fun x : FockSectorDom ν 1 =>
        star (fockOneParticleFun ν s₁ f₁ x) * fockOneParticleFun ν s₂ f₂ x)
      (fockSectorMeasure ν 1) := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (h2.toLp _)
    refine hi.congr ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2]
    simp [mul_comm]
  rw [integral_fockSectorMeasure_complex h_prod_int,
    ← (Equiv.funUnique (Fin 1) (Fin ν)).symm.sum_comp]
  let eu := (MeasurableEquiv.funUnique (Fin 1) (Fin 3 → ℝ)).symm
  let mp_u := (volume_preserving_funUnique (Fin 1) (Fin 3 → ℝ)).symm
  by_cases h12 : s₁ = s₂
  · subst h12
    rw [ite_eq_left rfl, Finset.sum_eq_single s₁]
    · refine Eq.trans (mp_u.integral_comp eu.measurableEmbedding
        (fun k : Fin 1 → Fin 3 → ℝ =>
          star (fockOneParticleFun ν s₁ f₁ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm s₁)) *
            fockOneParticleFun ν s₁ f₂
              (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm s₁))).symm ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have h_u : (Equiv.funUnique (Fin 1) (Fin ν)).symm s₁ 0 = s₁ := rfl
      simp [fockOneParticleFun, h_u]
    · intro σ _ hne
      have h_zero : (fun k : Fin 1 → Fin 3 → ℝ =>
          star (fockOneParticleFun ν s₁ f₁ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) *
            fockOneParticleFun ν s₁ f₂ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) =
          fun _ => 0 := by
        ext k
        simp [fockOneParticleFun, hne]
      rw [h_zero, integral_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s₁))
  · rw [ite_eq_right h12]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h_zero : (fun k : Fin 1 → Fin 3 → ℝ =>
        star (fockOneParticleFun ν s₁ f₁ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) *
          fockOneParticleFun ν s₂ f₂ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) =
        fun _ => 0 := by
      ext k
      dsimp [fockOneParticleFun]
      by_cases hσ1 : σ = s₁
      · subst hσ1
        have hσ2 : σ ≠ s₂ := h12
        simp [hσ2]
      · simp [hσ1]
    rw [h_zero, integral_zero]

lemma fockMinkowskiTranslate_fockOneParticleVec_inner (m : ℝ)
    (ν : ℕ) (s₁ s₂ : Fin ν) (a : Fin 4 → ℝ) (f₁ f₂ : SmoothWavepacket) :
    ⟪fockMinkowskiTranslate m a (fockOneParticleVec ν s₁ f₁),
      fockOneParticleVec ν s₂ f₂⟫_ℂ =
      if s₁ = s₂ then
        ∫ p : Fin 3 → ℝ,
          star (fockMinkowskiPhase a (massShellVec m p) * f₁.amp p) * f₂.amp p
      else 0 := by
  let v₁ := fockOneParticleVec ν s₁ f₁
  let v₂ := fockOneParticleVec ν s₂ f₂
  let Uv₁ := fockMinkowskiTranslate m a v₁
  have h_ae1 : (Uv₁ : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      fun z => fockMinkowskiPhase a (fockTotalMomentum m z) *
        sectorToOmega ν 1 (fockOneParticleFun ν s₁ f₁) z := by
    have h_m := fockMultCLM_coeFn (fun z : FockOmega ν =>
        fockMinkowskiPhase a (fockTotalMomentum m z))
      ((continuous_fockMinkowskiPhase a).measurable.comp (measurable_fockTotalMomentum ν m))
      zero_le_one (fun z => (norm_fockMinkowskiPhase a (fockTotalMomentum m z)).le) v₁
    have h_v1 : (v₁ : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
        sectorToOmega ν 1 (fockOneParticleFun ν s₁ f₁) :=
      (memLp_sectorToOmega (measurable_fockOneParticleFun ν s₁ f₁)
        (memLp_fockOneParticleFun ν s₁ f₁)).coeFn_toLp
    filter_upwards [h_m, h_v1] with z hmz hv1z
    dsimp [Uv₁, fockMinkowskiTranslate]
    rw [hmz, hv1z]
  have h_ae2 : (v₂ : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      sectorToOmega ν 1 (fockOneParticleFun ν s₂ f₂) :=
    (memLp_sectorToOmega (measurable_fockOneParticleFun ν s₂ f₂)
      (memLp_fockOneParticleFun ν s₂ f₂)).coeFn_toLp
  rw [L2.inner_def]
  have h_congr :
      (∫ z : FockOmega ν, ⟪(Uv₁ : FockOmega ν → ℂ) z, (v₂ : FockOmega ν → ℂ) z⟫_ℂ
        ∂(fockMeasure ν)) =
      ∫ z : FockOmega ν,
        star (fockMinkowskiPhase a (fockTotalMomentum m z) *
            sectorToOmega ν 1 (fockOneParticleFun ν s₁ f₁) z) *
          sectorToOmega ν 1 (fockOneParticleFun ν s₂ f₂) z ∂(fockMeasure ν) := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae1, h_ae2] with z hz1 hz2
    rw [hz1, hz2]
    simp [RCLike.inner_apply, mul_comm]
  rw [h_congr]
  let g₁ : FockSectorDom ν 1 → ℂ := fun x =>
    fockMinkowskiPhase a (massShellVec m (x.1 0)) * fockOneParticleFun ν s₁ f₁ x
  have hg₁_meas : Measurable g₁ :=
    ((continuous_fockMinkowskiPhase a).measurable.comp
      ((continuous_massShellVec m).measurable.comp
        ((measurable_pi_apply 0).comp measurable_fst))).mul
      (measurable_fockOneParticleFun ν s₁ f₁)
  have hg₁_lp : MemLp g₁ 2 (fockSectorMeasure ν 1) := by
    refine (memLp_fockOneParticleFun ν s₁ f₁).norm.mono' hg₁_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp [g₁]
    rw [norm_mul, norm_fockMinkowskiPhase, one_mul]
  have h_sec_eq :
      (fun z : FockOmega ν =>
        star (fockMinkowskiPhase a (fockTotalMomentum m z) *
            sectorToOmega ν 1 (fockOneParticleFun ν s₁ f₁) z) *
          sectorToOmega ν 1 (fockOneParticleFun ν s₂ f₂) z) =
      fun z : FockOmega ν =>
        star (sectorToOmega ν 1 g₁ z) * sectorToOmega ν 1 (fockOneParticleFun ν s₂ f₂) z := by
    ext ⟨r, x⟩
    by_cases hr : r = 1
    · subst hr
      have h_tot : fockTotalMomentum m ⟨1, x⟩ = massShellVec m (x.1 0) := by
        unfold fockTotalMomentum
        simp
      simp [sectorToOmega, g₁, h_tot]
    · simp [sectorToOmega, hr]
  rw [h_sec_eq, integral_fockMeasure_mul_sectorToOmega_eq hg₁_meas hg₁_lp
    (measurable_fockOneParticleFun ν s₂ f₂) (memLp_fockOneParticleFun ν s₂ f₂)]
  have h_prod_int : Integrable
      (fun x : FockSectorDom ν 1 => star (g₁ x) * fockOneParticleFun ν s₂ f₂ x)
      (fockSectorMeasure ν 1) := by
    have h1 := memLp_sectorToOmega hg₁_meas hg₁_lp
    have h2 := memLp_sectorToOmega (measurable_fockOneParticleFun ν s₂ f₂)
      (memLp_fockOneParticleFun ν s₂ f₂)
    have hi := L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (h2.toLp _)
    have h_fint : Integrable (fun z : FockOmega ν =>
        star (sectorToOmega ν 1 g₁ z) * sectorToOmega ν 1 (fockOneParticleFun ν s₂ f₂) z)
        (fockMeasure ν) := by
      refine hi.congr ?_
      filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with z hz1 hz2
      rw [RCLike.inner_apply, hz1, hz2]
      simp [mul_comm]
    unfold fockMeasure at h_fint
    have hm_map : Integrable (fun z : FockOmega ν =>
        star (sectorToOmega ν 1 g₁ z) * sectorToOmega ν 1 (fockOneParticleFun ν s₂ f₂) z)
        ((fockSectorMeasure ν 1).map (Sigma.mk 1)) :=
      h_fint.mono_measure
        (Measure.le_sum (fun r => (fockSectorMeasure ν r).map (Sigma.mk r)) 1)
    have h_comp := (integrable_map_measure hm_map.aestronglyMeasurable
      (measurable_fockSigmaMk ν 1).aemeasurable).mp hm_map
    exact h_comp.congr (Filter.Eventually.of_forall fun x => by simp [sectorToOmega])
  rw [integral_fockSectorMeasure_complex h_prod_int,
    ← (Equiv.funUnique (Fin 1) (Fin ν)).symm.sum_comp]
  let eu := (MeasurableEquiv.funUnique (Fin 1) (Fin 3 → ℝ)).symm
  let mp_u := (volume_preserving_funUnique (Fin 1) (Fin 3 → ℝ)).symm
  by_cases h12 : s₁ = s₂
  · subst h12
    rw [ite_eq_left rfl, Finset.sum_eq_single s₁]
    · refine Eq.trans (mp_u.integral_comp eu.measurableEmbedding
        (fun k : Fin 1 → Fin 3 → ℝ =>
          star (g₁ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm s₁)) *
            fockOneParticleFun ν s₁ f₂
              (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm s₁))).symm ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have h_u : (Equiv.funUnique (Fin 1) (Fin ν)).symm s₁ 0 = s₁ := rfl
      simp [g₁, fockOneParticleFun, h_u]
    · intro σ _ hne
      have h_zero : (fun k : Fin 1 → Fin 3 → ℝ =>
          star (g₁ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) *
            fockOneParticleFun ν s₁ f₂ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) =
          fun _ => 0 := by
        ext k
        simp [g₁, fockOneParticleFun, hne]
      rw [h_zero, integral_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s₁))
  · rw [ite_eq_right h12]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h_zero : (fun k : Fin 1 → Fin 3 → ℝ =>
        star (g₁ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) *
          fockOneParticleFun ν s₂ f₂ (k, (Equiv.funUnique (Fin 1) (Fin ν)).symm σ)) =
        fun _ => 0 := by
      ext k
      dsimp [g₁, fockOneParticleFun]
      by_cases hσ1 : σ = s₁
      · subst hσ1
        have hσ2 : σ ≠ s₂ := h12
        simp [hσ2]
      · simp [hσ1]
    rw [h_zero, integral_zero]

theorem inner_vacuum_haagRuelleVacCreate_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    ⟪D.vacuum, haagRuelleVacCreate D s f t⟫_ℂ = 0 := by
  have h_vac_eq : D.vacuum = wightmanSchwartzVec D.wightman.WData 0 Fin.elim0
      (momentumWavepacketCompactSchwartz 0 0).val :=
    (wightmanSchwartzVec_compact D.wightman.WData 0 Fin.elim0
      (momentumWavepacketCompactSchwartz 0 0)).symm
  rw [h_vac_eq, haagRuelleVacCreate_eq_sum, inner_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [inner_wightmanSchwartzVec, Finset.univ_unique, Finset.sum_singleton]
  have h_id : (Fin.append ((default : Fin 0 → ι) ∘ Fin.rev) (fun _ : Fin 1 => α)) =
      fun _ : Fin 1 => α := by
    ext i
    fin_cases i
    rfl
  rw [Fin.prod_univ_zero, one_mul, h_id]
  have h_cat_test : borchersConcatSchwartz 0 1 (momentumWavepacketCompactSchwartz 0 0).val
      (haagRuelleIndexedTest D s f t α) = haagRuelleIndexedTest D s f t α := by
    ext x
    rw [borchersConcatSchwartz_apply, momentumWavepacketCompactSchwartz_val,
      momentumWavepacketSchwartz_zero_zero_apply, map_one, one_mul]
    have hx : (fun i : Fin 1 => x (Fin.natAdd 0 i)) = x := by
      ext i μ; rw [Subsingleton.elim i 0]; rfl
    rw [hx]
  rw [h_cat_test]
  refine D.massGap 1 (fun _ => α) (haagRuelleIndexedTest D s f t α) ?_
  let U : Set (Fin 1 → Fin 4 → ℝ) :=
    { p | -p 0 ∉ tsupport (massShellCutoff m M D.hm D.hM) }
  have hU_open : IsOpen U :=
    (isClosed_tsupport (massShellCutoff m M D.hm D.hM)).isOpen_compl.preimage
      (by fun_prop : Continuous fun p : Fin 1 → Fin 4 → ℝ => -p 0)
  have hU_sub : massGapSpectralRegion m M 1 ⊆ U := by
    intro p hp
    have hp0 : p 0 = 0 := by simpa [Fin.sum_univ_one] using hp.1
    dsimp [U]
    rw [hp0, neg_zero]
    intro h_ts
    have hb := tsupport_massShellCutoff_bounds D.hm D.hM h_ts
    have hb1 : m / 4 ≤ 0 := by simpa using hb.1
    linarith [D.hm, hb1]
  refine ⟨U, hU_open, hU_sub, fun p hp => ?_⟩
  have h_eq : p = fun _ => -(-p 0) := by
    ext i μ
    rw [Subsingleton.elim i 0]
    simp
  rw [h_eq]
  exact minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
    (dualModeWavepacket D s α f) t hp

lemma inner_oneParticle_pair_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s₁ s₂ : Fin D.mode.ν) (f₁ f₂ : SmoothWavepacket)
    (ψ₁ ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (φ₁ φ₂ : (Fin 3 → ℝ) → ℂ)
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (hψ₂_supp : ∀ α₂ : ι, ∀ q : Fin 4 → ℝ,
      q ∉ tsupport (massShellCutoff m M D.hm D.hM) →
      minkowskiFourier (ψ₂ α₂) (fun _ => -q) = 0)
    (hψ₁_shell : ∀ α₁ : ι, ∀ p : Fin 3 → ℝ,
      minkowskiFourier (ψ₁ α₁) (fun _ => -massShellVec m p) =
        φ₁ p * (D.dual_w s₁ p α₁ * f₁.amp p))
    (hψ₂_shell : ∀ α₂ : ι, ∀ p : Fin 3 → ℝ,
      minkowskiFourier (ψ₂ α₂) (fun _ => -massShellVec m p) =
        φ₂ p * (D.dual_w s₂ p α₂ * f₂.amp p)) :
    ⟪∑ α₁ : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₁) (ψ₁ α₁),
      ∑ α₂ : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₂) (ψ₂ α₂)⟫_ℂ =
      if s₁ = s₂ then ∫ p : Fin 3 → ℝ, star (φ₁ p * f₁.amp p) * (φ₂ p * f₂.amp p) else 0 := by
  rw [sum_inner]
  simp_rw [inner_sum]
  let g₁ : ι → (Fin 3 → ℝ) → ℂ := fun α₁ p => φ₁ p * (D.dual_w s₁ p α₁ * f₁.amp p)
  let g₂ : ι → (Fin 3 → ℝ) → ℂ := fun α₂ p => φ₂ p * (D.dual_w s₂ p α₂ * f₂.amp p)
  have hg₁_cont : ∀ α₁ : ι, Continuous (g₁ α₁) := fun α₁ =>
    hφ₁_cont.mul ((D.contDiff_dual_w s₁ α₁).continuous.mul f₁.smooth.continuous)
  have hg₂_cont : ∀ α₂ : ι, Continuous (g₂ α₂) := fun α₂ =>
    hφ₂_cont.mul ((D.contDiff_dual_w s₂ α₂).continuous.mul f₂.smooth.continuous)
  have hg₁_supp : ∀ α₁ : ι, HasCompactSupport (g₁ α₁) := fun α₁ =>
    (f₁.compactSupport.mul_left).mul_left
  have hg₂_supp : ∀ α₂ : ι, HasCompactSupport (g₂ α₂) := fun α₂ =>
    (f₂.compactSupport.mul_left).mul_left
  have h_term : ∀ α₁ α₂ : ι,
      ⟪wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₁) (ψ₁ α₁),
        wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₂) (ψ₂ α₂)⟫_ℂ =
      ∫ p : Fin 3 → ℝ, (star (g₁ α₁ p) * g₂ α₂ p) *
        (∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) := by
    intro α₁ α₂
    rw [inner_wightmanSchwartzVec, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    have h_shell : ∀ γ : ι,
        D.wightman.WData.W (1 + 1)
          (Fin.append ((fun _ : Fin 1 => γ) ∘ Fin.rev) (fun _ : Fin 1 => α₂))
          (borchersConcatSchwartz 1 1 (ψ₁ α₁) (ψ₂ α₂)) =
        ∫ p : Fin 3 → ℝ,
          massShellWeight m D.C_shell ![γ, α₂] p * (star (g₁ α₁ p) * g₂ α₂ p) := by
      intro γ
      have h_app : (Fin.append ((fun _ : Fin 1 => γ) ∘ Fin.rev) (fun _ : Fin 1 => α₂)) =
          ![γ, α₂] := by
        ext i; fin_cases i <;> rfl
      rw [h_app]
      have h_two := twoPoint_borchersConcat_eq_massShell_of_right_cutoff D ![γ, α₂]
        (ψ₁ α₁) (ψ₂ α₂) (hψ₂_supp α₂)
      rw [h_two, massShellTwoPointW_two_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [minkowskiFourier_split_one_one_twoPointMomentum (massShellVec m p)
        (ψ₁ α₁) (ψ₂ α₂) _ (borchersConcatSchwartz_apply 1 1 _ _),
        hψ₁_shell α₁ p, hψ₂_shell α₂ p]
      rfl
    have h_sum_step :
        (∑ γ : ι,
          (∏ i : Fin 1, S.C α₁ ((Equiv.funUnique (Fin 1) ι).symm γ i)) *
            D.wightman.WData.W (1 + 1)
              (Fin.append ((Equiv.funUnique (Fin 1) ι).symm γ ∘ Fin.rev) (fun _ => α₂))
              (borchersConcatSchwartz 1 1 (ψ₁ α₁) (ψ₂ α₂))) =
        ∑ γ : ι, ∫ p : Fin 3 → ℝ, S.C α₁ γ *
          (massShellWeight m D.C_shell ![γ, α₂] p * (star (g₁ α₁ p) * g₂ α₂ p)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Fin.prod_univ_one]
      have h_sym : (Equiv.funUnique (Fin 1) ι).symm γ 0 = γ := rfl
      have h_fun_sym : (Equiv.funUnique (Fin 1) ι).symm γ = fun _ : Fin 1 => γ := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      rw [h_sym, h_fun_sym, h_shell γ, integral_const_mul]
    rw [h_sum_step]
    have h_int_each : ∀ γ : ι, Integrable
        (fun p : Fin 3 → ℝ =>
          S.C α₁ γ * (massShellWeight m D.C_shell ![γ, α₂] p * (star (g₁ α₁ p) * g₂ α₂ p)))
        volume := by
      intro γ
      rcases D.hC.2 ![γ, α₂] with ⟨B_w, hBw_nn, hBw⟩
      let K_int : (Fin 3 → ℝ) → ℝ := fun p =>
        ‖S.C α₁ γ‖ * B_w * ‖star (g₁ α₁ p) * g₂ α₂ p‖
      have h_prod_cont : Continuous (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
        (hg₁_cont α₁).star.mul (hg₂_cont α₂)
      have h_prod_supp : HasCompactSupport (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
        (hg₂_supp α₂).mul_left
      have hK_int : Integrable K_int volume :=
        ((h_prod_cont.norm).integrable_of_hasCompactSupport h_prod_supp.norm).const_mul
          (‖S.C α₁ γ‖ * B_w)
      have h_meas : Measurable (fun p : Fin 3 → ℝ =>
          S.C α₁ γ * (massShellWeight m D.C_shell ![γ, α₂] p * (star (g₁ α₁ p) * g₂ α₂ p))) :=
        measurable_const.mul ((measurable_massShellWeight D.hC ![γ, α₂]).mul h_prod_cont.measurable)
      refine hK_int.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul]
      have h1 : ‖massShellWeight m D.C_shell ![γ, α₂] p‖ ≤ B_w := hBw p
      calc ‖S.C α₁ γ‖ * (‖massShellWeight m D.C_shell ![γ, α₂] p‖ *
            ‖star (g₁ α₁ p) * g₂ α₂ p‖)
          ≤ ‖S.C α₁ γ‖ * (B_w * ‖star (g₁ α₁ p) * g₂ α₂ p‖) := by gcongr
        _ = K_int p := by dsimp [K_int]; ring
    rw [← integral_finsetSum Finset.univ fun γ _ => h_int_each γ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have h_swap_w :
        (∑ γ : ι, S.C α₁ γ * (massShellWeight m D.C_shell ![γ, α₂] p *
          (star (g₁ α₁ p) * g₂ α₂ p))) =
        (star (g₁ α₁ p) * g₂ α₂ p) *
          (∑ γ : ι, S.C α₁ γ * massShellWeight m D.C_shell ![γ, α₂] p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      ring
    rw [h_swap_w, D.mode.factor_weight]
  simp_rw [h_term]
  have h_prod_int : ∀ α₁ α₂ : ι, Integrable
      (fun p : Fin 3 → ℝ => (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) volume := by
    intro α₁ α₂
    have h_prod_cont : Continuous (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
      (hg₁_cont α₁).star.mul (hg₂_cont α₂)
    have h_prod_supp : HasCompactSupport (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
      (hg₂_supp α₂).mul_left
    have h_meas_w : Measurable (fun p : Fin 3 → ℝ =>
        ∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) :=
      Finset.measurable_sum Finset.univ fun r_s _ =>
        (continuous_star.measurable.comp (D.mode.measurable_w r_s α₁)).mul
          (D.mode.measurable_w r_s α₂)
    let C_bd : ℝ := (D.mode.ν : ℝ) * D.mode.M ^ 2
    have h_dom_int : Integrable (fun p : Fin 3 → ℝ =>
        C_bd * ‖star (g₁ α₁ p) * g₂ α₂ p‖) volume :=
      ((h_prod_cont.norm).integrable_of_hasCompactSupport h_prod_supp.norm).const_mul C_bd
    refine h_dom_int.mono' (h_prod_cont.measurable.mul h_meas_w).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    have h_sum_le : ‖∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂‖ ≤
        C_bd := by
      calc ‖∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂‖
          ≤ ∑ r_s : Fin D.mode.ν, ‖star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r_s : Fin D.mode.ν, D.mode.M ^ 2 := by
            refine Finset.sum_le_sum fun r_s _ => ?_
            rw [norm_mul, norm_star, sq]
            exact mul_le_mul (D.mode.norm_w_le r_s p α₁) (D.mode.norm_w_le r_s p α₂)
              (norm_nonneg _) D.mode.hM
        _ = C_bd := by simp [C_bd]
    exact (mul_le_mul_of_nonneg_left h_sum_le (norm_nonneg _)).trans (le_of_eq (mul_comm _ _))
  have h_sum_int :
      (∑ α₁ : ι, ∑ α₂ : ι, ∫ p : Fin 3 → ℝ, (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) =
      ∫ p : Fin 3 → ℝ, ∑ α₁ : ι, ∑ α₂ : ι, (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂ := by
    symm
    rw [integral_finsetSum Finset.univ fun α₁ _ =>
      integrable_finsetSum Finset.univ fun α₂ _ => h_prod_int α₁ α₂]
    refine Finset.sum_congr rfl fun α₁ _ => ?_
    exact integral_finsetSum Finset.univ fun α₂ _ => h_prod_int α₁ α₂
  rw [h_sum_int]
  have h_pt : ∀ p : Fin 3 → ℝ,
      (∑ α₁ : ι, ∑ α₂ : ι, (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) =
      if s₁ = s₂ then star (φ₁ p * f₁.amp p) * (φ₂ p * f₂.amp p) else 0 := by
    intro p
    have h_alg :
        (∑ α₁ : ι, ∑ α₂ : ι, (star (g₁ α₁ p) * g₂ α₂ p) *
          ∑ r_s : Fin D.mode.ν, star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) =
        ∑ r_s : Fin D.mode.ν,
          star ((∑ α₁ : ι, D.mode.w r_s p α₁ * D.dual_w s₁ p α₁) * (φ₁ p * f₁.amp p)) *
            ((∑ α₂ : ι, D.mode.w r_s p α₂ * D.dual_w s₂ p α₂) * (φ₂ p * f₂.amp p)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
      have h_pull : ∀ α₁ : ι,
          (∑ α₂ : ι, ∑ r_s : Fin D.mode.ν,
            (star (g₁ α₁ p) * g₂ α₂ p) * (star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂)) =
          ∑ r_s : Fin D.mode.ν, ∑ α₂ : ι,
            (star (g₁ α₁ p) * g₂ α₂ p) * (star (D.mode.w r_s p α₁) * D.mode.w r_s p α₂) :=
        fun _ => Finset.sum_comm
      simp_rw [h_pull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun α₁ _ => ?_
      dsimp [g₁, g₂]
      simp only [map_mul]
      ring
    rw [h_alg]
    simp_rw [D.dual_orthonormal]
    by_cases h12 : s₁ = s₂
    · subst h12
      rw [ite_eq_left rfl, Finset.sum_eq_single s₁]
      · simp
      · intro r_s _ hne
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ s₁))
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun r_s _ => ?_
      by_cases hr1 : r_s = s₁
      · subst hr1
        have hr2 : r_s ≠ s₂ := h12
        simp [hr2]
      · simp [hr1]
  simp_rw [h_pt]
  split_ifs with h12
  · rfl
  · simp

theorem inner_haagRuelleVacCreate_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s₁ s₂ : Fin D.mode.ν) (f₁ f₂ : SmoothWavepacket) (t₁ t₂ : ℝ) :
    ⟪haagRuelleVacCreate D s₁ f₁ t₁, haagRuelleVacCreate D s₂ f₂ t₂⟫_ℂ =
      ⟪fockOneParticleVec D.mode.ν s₁ f₁, fockOneParticleVec D.mode.ν s₂ f₂⟫_ℂ := by
  rw [haagRuelleVacCreate_eq_sum, haagRuelleVacCreate_eq_sum, inner_fockOneParticleVec_eq]
  refine (inner_oneParticle_pair_eq D s₁ s₂ f₁ f₂
    (haagRuelleIndexedTest D s₁ f₁ t₁) (haagRuelleIndexedTest D s₂ f₂ t₂)
    (fun _ => 1) (fun _ => 1) continuous_const continuous_const
    (fun α₂ q hq => minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
      (dualModeWavepacket D s₂ α₂ f₂) t₂ hq)
    (fun α₁ p => by
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply, one_mul])
    (fun α₂ p => by
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply, one_mul])).trans
      ?_
  simp

theorem haagRuelleVacCreate_time_indep
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleVacCreate D s f t = haagRuelleVacCreate D s f 0 := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ),
    inner_sub_left, inner_sub_right, inner_sub_right,
    inner_haagRuelleVacCreate_eq, inner_haagRuelleVacCreate_eq,
    inner_haagRuelleVacCreate_eq, inner_haagRuelleVacCreate_eq]
  ring

theorem haagRuelleDerivVacCreate_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleDerivVacCreate D s f t = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), haagRuelleDerivVacCreate_eq_sum]
  refine (inner_oneParticle_pair_eq D s s f f
    (haagRuelleDerivIndexedTest D s f t) (haagRuelleDerivIndexedTest D s f t)
    (fun _ => 0) (fun _ => 0) continuous_const continuous_const
    (fun α₂ q hq => minkowskiFourier_haagRuelleDerivTestFn_eq_zero_of_notMem D.hm D.hM
      (dualModeWavepacket D s α₂ f) t hq)
    (fun α₁ p => by
      dsimp [haagRuelleDerivIndexedTest]
      rw [minkowskiFourier_haagRuelleDerivTestFn_massShell, zero_mul])
    (fun α₂ p => by
      dsimp [haagRuelleDerivIndexedTest]
      rw [minkowskiFourier_haagRuelleDerivTestFn_massShell, zero_mul])).trans ?_
  simp

theorem inner_translate_haagRuelleVacCreate_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (s₁ s₂ : Fin D.mode.ν) (f₁ f₂ : SmoothWavepacket) (t₁ t₂ : ℝ) :
    ⟪D.translate a (haagRuelleVacCreate D s₁ f₁ t₁), haagRuelleVacCreate D s₂ f₂ t₂⟫_ℂ =
      ⟪fockMinkowskiTranslate m a (fockOneParticleVec D.mode.ν s₁ f₁),
        fockOneParticleVec D.mode.ν s₂ f₂⟫_ℂ := by
  rw [haagRuelleVacCreate_eq_sum, haagRuelleVacCreate_eq_sum]
  change ⟪D.translate a (∑ α₁ : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₁)
      (haagRuelleIndexedTest D s₁ f₁ t₁ α₁)),
    ∑ α₂ : ι, wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₂)
      (haagRuelleIndexedTest D s₂ f₂ t₂ α₂)⟫_ℂ = _
  rw [IsolatedMassShellData.translate, map_sum]
  simp_rw [wightmanTranslate_wightmanSchwartzVec]
  rw [inner_oneParticle_pair_eq D s₁ s₂ f₁ f₂
    (fun α₁ => schwartzDiagTranslateN 1 a (haagRuelleIndexedTest D s₁ f₁ t₁ α₁))
    (haagRuelleIndexedTest D s₂ f₂ t₂)
    (fun p => fockMinkowskiPhase a (massShellVec m p)) (fun _ => 1)
    ((continuous_fockMinkowskiPhase a).comp (continuous_massShellVec m)) continuous_const
    (fun α₂ q hq => minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
      (dualModeWavepacket D s₂ α₂ f₂) t₂ hq)
    (fun α₁ p => by
      rw [minkowskiFourier_schwartzDiagTranslateN]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply]
      congr 1
      rw [Fin.sum_univ_one]
      unfold fockMinkowskiPhase
      congr 1
      have h_neg : minkowskiInner (-massShellVec m p) a =
          -minkowskiInner (massShellVec m p) a := by
        simp [minkowskiInner_explicit]
        ring
      rw [h_neg, Complex.ofReal_neg, mul_neg, neg_neg])
    (fun α₂ p => by
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply, one_mul])]
  rw [fockMinkowskiTranslate_fockOneParticleVec_inner]
  split_ifs with h12
  · simp_rw [one_mul]
  · rfl

theorem haagRuelleVacCreate_bump_ne_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (t : ℝ) :
    haagRuelleVacCreate D s (bumpWavepacket 0 (m / 4) (by positivity [D.hm])) t ≠ 0 := by
  let f := bumpWavepacket 0 (m / 4) (by positivity [D.hm])
  intro h0
  have h_inner0 : ⟪haagRuelleVacCreate D s f t, haagRuelleVacCreate D s f t⟫_ℂ = 0 := by
    rw [h0, inner_zero_left]
  rw [inner_haagRuelleVacCreate_eq, inner_fockOneParticleVec_eq, ite_eq_left rfl] at h_inner0
  have h_re : (∫ p : Fin 3 → ℝ, (star (f.amp p) * f.amp p)) =
      ((∫ p : Fin 3 → ℝ, ‖f.amp p‖ ^ 2 : ℝ) : ℂ) := by
    have h_fn : (fun p : Fin 3 → ℝ => star (f.amp p) * f.amp p) =
        fun p => ((‖f.amp p‖ ^ 2 : ℝ) : ℂ) := by
      ext p
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [h_fn, integral_complex_ofReal]
  rw [h_re, Complex.ofReal_eq_zero] at h_inner0
  have h_int : Integrable (fun p : Fin 3 → ℝ => ‖f.amp p‖ ^ 2) volume :=
    smoothWavepacket_normSq_integrable f
  have h_ae : (fun p : Fin 3 → ℝ => ‖f.amp p‖ ^ 2) =ᶠ[ae volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) h_int).mp h_inner0
  have h_ev : ∀ p : Fin 3 → ℝ, ‖f.amp p‖ ^ 2 = 0 :=
    fun p => congr_fun
      ((Continuous.ae_eq_iff_eq volume
        (continuous_smoothWavepacket_normSq f) continuous_const).mp
        h_ae) p
  have h_at0 := h_ev 0
  have h_val0 : f.amp 0 = 1 := bumpWavepacket_apply_center 0 (m / 4) (by positivity [D.hm])
  rw [h_val0, norm_one, one_pow] at h_at0
  exact one_ne_zero h_at0

theorem haagRuelleAdjVacCreate_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleAdjVacCreate D s f t = 0 := by
  rw [haagRuelleAdjVacCreate_eq_sum]
  refine Finset.sum_eq_zero fun β₀ _ => ?_
  refine wightmanSchwartzVec_eq_zero_of_fourier_zero_near_massGapSpectrum D.wightman.WData
    D.massGap 1 (fun _ => β₀) (haagRuelleAdjIndexedTest D s f t β₀) ?_
  let V : Set (Fin 1 → Fin 4 → ℝ) := { q | -(q 0) 0 > -m / 8 }
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun q : Fin 1 → Fin 4 → ℝ => -(q 0) 0)
  have hV_sub : { q : Fin 1 → Fin 4 → ℝ | -(∑ i : Fin 1, q i) ∈ massGapSpectrum m M } ⊆ V := by
    intro q hq
    rw [Set.mem_ofPred_eq, Fin.sum_univ_one] at hq
    have h0_nn : 0 ≤ (-q 0) 0 := mem_massGapSpectrum_energy_nonneg D.hm D.hM hq
    simp only [Pi.neg_apply] at h0_nn
    dsimp [V]
    linarith [D.hm, h0_nn]
  refine ⟨V, hV_open, hV_sub, fun q hq => ?_⟩
  unfold haagRuelleAdjIndexedTest starIndexedTest
  rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply]
  refine Finset.sum_eq_zero fun α₀ _ => ?_
  rw [map_smul, _root_.smul_apply, minkowskiFourierCLM_apply,
    minkowskiFourier_schwartzConj_one, smul_eq_mul]
  have h_not : -( -q) 0 ∉ tsupport (massShellCutoff m M D.hm D.hM) := by
    have h_eq : -(-q) 0 = q 0 := by simp
    rw [h_eq]
    intro hts
    have hb := tsupport_massShellCutoff_bounds D.hm D.hM hts
    dsimp [V] at hq
    have hneg : -(q 0) 0 ≤ -m / 4 := by linarith [hb.1]
    linarith [D.hm]
  have h_eq_arg : -q = fun _ => -(q 0) := by
    ext i μ
    rw [Subsingleton.elim i 0]
    rfl
  rw [h_eq_arg]
  have h_not' : q 0 ∉ tsupport (massShellCutoff m M D.hm D.hM) := by
    simpa using h_not
  dsimp [haagRuelleIndexedTest]
  rw [minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
    (dualModeWavepacket D s α₀ f) t h_not', map_zero, mul_zero]

end

lemma fderiv_schwartzDiagTranslateN_apply (k : ℕ) (a : Fin 4 → ℝ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x d : Fin k → Fin 4 → ℝ) :
    fderiv ℝ (⇑(schwartzDiagTranslateN k a F)) x d =
      schwartzDiagTranslateN k a (schwartzDirDerivCLM k d F) x := by
  let v : Fin k → Fin 4 → ℝ := fun _ => a
  have h_sub_fn : (⇑(schwartzDiagTranslateN k a F)) = fun y => F (y - v) := rfl
  have h_diff_F : DifferentiableAt ℝ (⇑F) (x - v) :=
    (F.smooth 1).differentiable one_ne_zero (x - v)
  have h_fderiv : HasFDerivAt (fun y : Fin k → Fin 4 → ℝ => F (y - v))
      ((fderiv ℝ (⇑F) (x - v)).comp (ContinuousLinearMap.id ℝ (Fin k → Fin 4 → ℝ))) x :=
    h_diff_F.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)
  rw [h_sub_fn, h_fderiv.fderiv]
  rfl

lemma iteratedFDeriv_schwartzDiagTranslateN (k m : ℕ) (a : Fin 4 → ℝ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x : Fin k → Fin 4 → ℝ)
    (w : Fin m → (Fin k → Fin 4 → ℝ)) :
    iteratedFDeriv ℝ m (⇑(schwartzDiagTranslateN k a F)) x w =
      iteratedFDeriv ℝ m (⇑F) (x - fun _ => a) w := by
  induction m generalizing F with
  | zero =>
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    rfl
  | succ m ih =>
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
    let v : Fin k → Fin 4 → ℝ := w (Fin.last m)
    let L_v : ((Fin k → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ v
    have h_comm1 : (iteratedFDeriv ℝ m (fderiv ℝ (⇑(schwartzDiagTranslateN k a F))) x
          (Fin.init w)) v =
        iteratedFDeriv ℝ m (L_v ∘ fderiv ℝ (⇑(schwartzDiagTranslateN k a F))) x
          (Fin.init w) := by
      have h_fcd : ContDiff ℝ (m : ℕ) (fderiv ℝ (⇑(schwartzDiagTranslateN k a F))) :=
        ((schwartzDiagTranslateN k a F).smooth (m + 1)).fderiv_right (by simp)
      change L_v _ = _
      rw [L_v.iteratedFDeriv_comp_left h_fcd.contDiffAt le_rfl]
      rfl
    have h_comm2 : (iteratedFDeriv ℝ m (fderiv ℝ (⇑F)) (x - fun _ => a) (Fin.init w)) v =
        iteratedFDeriv ℝ m (L_v ∘ fderiv ℝ (⇑F)) (x - fun _ => a) (Fin.init w) := by
      have h_fcd : ContDiff ℝ (m : ℕ) (fderiv ℝ (⇑F)) :=
        (F.smooth (m + 1)).fderiv_right (by simp)
      change L_v _ = _
      rw [L_v.iteratedFDeriv_comp_left h_fcd.contDiffAt le_rfl]
      rfl
    have h_fn1 : (L_v ∘ fderiv ℝ (⇑(schwartzDiagTranslateN k a F))) =
        ⇑(schwartzDiagTranslateN k a (schwartzDirDerivCLM k v F)) := by
      ext y
      exact fderiv_schwartzDiagTranslateN_apply k a F y v
    have h_fn2 : (L_v ∘ fderiv ℝ (⇑F)) = ⇑(schwartzDirDerivCLM k v F) := rfl
    rw [h_comm1, h_comm2, h_fn1, h_fn2]
    exact ih (schwartzDirDerivCLM k v F) (Fin.init w)

lemma norm_iteratedFDeriv_schwartzDiagTranslateN_eq (k m : ℕ) (a : Fin 4 → ℝ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x : Fin k → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ m (⇑(schwartzDiagTranslateN k a F)) x‖ =
      ‖iteratedFDeriv ℝ m (⇑F) (x - fun _ => a)‖ := by
  congr 1
  ext w
  exact iteratedFDeriv_schwartzDiagTranslateN k m a F x w

def diagConvRaw (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x : Fin k → Fin 4 → ℝ) : ℂ :=
  ∫ z : Fin 1 → Fin 4 → ℝ, ψ z * F (x - fun _ => z 0)

lemma hasFDerivAt_diagConvRaw (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x : Fin k → Fin 4 → ℝ) :
    HasFDerivAt (diagConvRaw k ψ F)
      (∫ z : Fin 1 → Fin 4 → ℝ, ψ z • fderiv ℝ (⇑F) (x - fun _ => z 0)) x := by
  let G : (Fin k → Fin 4 → ℝ) → (Fin 1 → Fin 4 → ℝ) → ℂ :=
    fun y z => ψ z * F (y - fun _ => z 0)
  let G' : (Fin k → Fin 4 → ℝ) → (Fin 1 → Fin 4 → ℝ) → (Fin k → Fin 4 → ℝ) →L[ℝ] ℂ :=
    fun y z => ψ z • fderiv ℝ (⇑F) (y - fun _ => z 0)
  let bound : (Fin 1 → Fin 4 → ℝ) → ℝ :=
    fun z => ‖ψ z‖ * SchwartzMap.seminorm ℝ 0 1 F
  have hG_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (G y) volume := by
    refine Filter.Eventually.of_forall fun y => ?_
    have h_cont : Continuous (G y) :=
      ψ.continuous.mul (F.continuous.comp
        (continuous_const.sub (continuous_pi fun _ => continuous_apply 0)))
    exact h_cont.aestronglyMeasurable
  have hG_int : Integrable (G x) volume := by
    refine (ψ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 F)).mono' ?_ ?_
    · have h_cont : Continuous (G x) :=
        ψ.continuous.mul (F.continuous.comp
          (continuous_const.sub (continuous_pi fun _ => continuous_apply 0)))
      exact h_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      dsimp [G]
      rw [norm_mul]
      have hF_bd : ‖F (x - fun _ => z 0)‖ ≤ SchwartzMap.seminorm ℝ 0 0 F := by
        simpa [norm_iteratedFDeriv_zero, pow_zero, one_mul] using
          SchwartzMap.le_seminorm ℝ 0 0 F (x - fun _ => z 0)
      exact mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
  have hG'_meas : AEStronglyMeasurable (G' x) volume := by
    have h_fd : Continuous (fderiv ℝ (⇑F)) := (F.smooth 1).continuous_fderiv one_ne_zero
    have h_cont : Continuous (G' x) :=
      ψ.continuous.smul (h_fd.comp
        (continuous_const.sub (continuous_pi fun _ => continuous_apply 0)))
    exact h_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ y ∈ Metric.ball x 1, ‖G' y z‖ ≤ bound z := by
    refine Filter.Eventually.of_forall fun z y _ => ?_
    dsimp [G', bound]
    rw [norm_smul]
    have hF_bd : ‖fderiv ℝ (⇑F) (y - fun _ => z 0)‖ ≤ SchwartzMap.seminorm ℝ 0 1 F := by
      have h_s := SchwartzMap.le_seminorm ℝ 0 1 F (y - fun _ => z 0)
      simpa [norm_iteratedFDeriv_one, pow_zero, one_mul] using h_s
    exact mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
  have h_bound_int : Integrable bound volume :=
    ψ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 1 F)
  have h_diff : ∀ᵐ z ∂volume, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun w => G w z) (G' y z) y := by
    refine Filter.Eventually.of_forall fun z y _ => ?_
    have h_diff_F : DifferentiableAt ℝ (⇑F) (y - fun _ => z 0) :=
      (F.smooth 1).differentiable one_ne_zero (y - fun _ => z 0)
    have h_comp : HasFDerivAt (fun w : Fin k → Fin 4 → ℝ => F (w - fun _ => z 0))
        ((fderiv ℝ (⇑F) (y - fun _ => z 0)).comp (ContinuousLinearMap.id ℝ (Fin k → Fin 4 → ℝ)))
        y :=
      h_diff_F.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (fun _ => z 0))
    rw [ContinuousLinearMap.comp_id] at h_comp
    exact h_comp.const_mul (ψ z)
  have h_fn : diagConvRaw k ψ F = fun y => ∫ z, G y z := rfl
  rw [h_fn]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') (bound := bound)
    (Metric.ball_mem_nhds x one_pos) hG_meas hG_int hG'_meas h_bound h_bound_int h_diff

lemma fderiv_diagConvRaw_apply (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x d : Fin k → Fin 4 → ℝ) :
    fderiv ℝ (diagConvRaw k ψ F) x d =
      diagConvRaw k ψ (schwartzDirDerivCLM k d F) x := by
  have h_fd := hasFDerivAt_diagConvRaw k ψ F x
  rw [h_fd.fderiv]
  let G' : (Fin 1 → Fin 4 → ℝ) → (Fin k → Fin 4 → ℝ) →L[ℝ] ℂ :=
    fun z => ψ z • fderiv ℝ (⇑F) (x - fun _ => z 0)
  have hG'_int : Integrable G' volume := by
    have h_cont : Continuous G' :=
      ψ.continuous.smul (((F.smooth 1).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_pi fun _ => continuous_apply 0)))
    refine (ψ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 1 F)).mono'
      h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp [G']
    rw [norm_smul]
    have hF_bd : ‖fderiv ℝ (⇑F) (x - fun _ => z 0)‖ ≤ SchwartzMap.seminorm ℝ 0 1 F := by
      simpa [norm_iteratedFDeriv_one, pow_zero, one_mul] using
        SchwartzMap.le_seminorm ℝ 0 1 F (x - fun _ => z 0)
    exact mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
  let ev : ((Fin k → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ d
  change ev (∫ z, G' z) = _
  rw [← ev.integral_comp_comm hG'_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp [ev, G']
  rw [_root_.smul_apply, smul_eq_mul]

lemma contDiff_nat_diagConvRaw (k n : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    ∀ F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ, ContDiff ℝ (n : ℕ) (diagConvRaw k ψ F) := by
  induction n with
  | zero =>
    intro F
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_diagConvRaw k ψ F x).differentiableAt.continuousAt
  | succ n ih =>
    intro F
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hasFDerivAt_diagConvRaw k ψ F x).differentiableAt, fun h => by simp at h,
      fun d => ?_⟩
    have h_eq : (fun x => fderiv ℝ (diagConvRaw k ψ F) x d) =
        diagConvRaw k ψ (schwartzDirDerivCLM k d F) := by
      ext x
      exact fderiv_diagConvRaw_apply k ψ F x d
    rw [h_eq]
    exact ih (schwartzDirDerivCLM k d F)

lemma contDiff_diagConvRaw (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (diagConvRaw k ψ F) :=
  contDiff_infty.mpr fun n => contDiff_nat_diagConvRaw k n ψ F

lemma iteratedFDeriv_diagConvRaw_eq_integral (k m : ℕ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    ∀ (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (p : Fin k → Fin 4 → ℝ)
      (w : Fin m → (Fin k → Fin 4 → ℝ)),
      Integrable (fun z : Fin 1 → Fin 4 → ℝ =>
        ψ z * iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0) w) volume ∧
      iteratedFDeriv ℝ m (diagConvRaw k ψ F) p w =
        ∫ z : Fin 1 → Fin 4 → ℝ, ψ z * iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0) w := by
  induction m with
  | zero =>
    intro F p w
    have h_int : Integrable (fun z : Fin 1 → Fin 4 → ℝ =>
        ψ z * iteratedFDeriv ℝ 0 (⇑F) (p - fun _ => z 0) w) volume := by
      have h_eq : (fun z : Fin 1 → Fin 4 → ℝ =>
          ψ z * iteratedFDeriv ℝ 0 (⇑F) (p - fun _ => z 0) w) =
          fun z => ψ z * F (p - fun _ => z 0) := by
        ext z
        rw [iteratedFDeriv_zero_apply]
      rw [h_eq]
      refine (ψ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 F)).mono' ?_ ?_
      · exact (ψ.continuous.mul (F.continuous.comp
          (continuous_const.sub (continuous_pi fun _ => continuous_apply 0)))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun z => ?_
        rw [norm_mul]
        have hF_bd : ‖F (p - fun _ => z 0)‖ ≤ SchwartzMap.seminorm ℝ 0 0 F := by
          simpa [norm_iteratedFDeriv_zero, pow_zero, one_mul] using
            SchwartzMap.le_seminorm ℝ 0 0 F (p - fun _ => z 0)
        exact mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
    refine ⟨h_int, ?_⟩
    rw [iteratedFDeriv_zero_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro F p w
    let v : Fin k → Fin 4 → ℝ := w (Fin.last m)
    let L_v : ((Fin k → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ v
    have h_comm1 :
        (iteratedFDeriv ℝ m (fderiv ℝ (diagConvRaw k ψ F)) p (Fin.init w)) v =
          iteratedFDeriv ℝ m (L_v ∘ fderiv ℝ (diagConvRaw k ψ F)) p (Fin.init w) := by
      have h_fcd : ContDiff ℝ (m : ℕ) (fderiv ℝ (diagConvRaw k ψ F)) :=
        (contDiff_nat_diagConvRaw k (m + 1) ψ F).fderiv_right (by simp)
      change L_v _ = _
      rw [L_v.iteratedFDeriv_comp_left h_fcd.contDiffAt le_rfl]
      rfl
    have h_fn1 : (L_v ∘ fderiv ℝ (diagConvRaw k ψ F)) =
        diagConvRaw k ψ (schwartzDirDerivCLM k v F) := by
      ext y
      exact fderiv_diagConvRaw_apply k ψ F y v
    have h_comm2 : ∀ q : Fin k → Fin 4 → ℝ,
        iteratedFDeriv ℝ (m + 1) (⇑F) q w =
          iteratedFDeriv ℝ m (⇑(schwartzDirDerivCLM k v F)) q (Fin.init w) := by
      intro q
      rw [iteratedFDeriv_succ_apply_right]
      have h_fcd : ContDiff ℝ (m : ℕ) (fderiv ℝ (⇑F)) :=
        (F.smooth (m + 1)).fderiv_right (by simp)
      have h_eqL : (iteratedFDeriv ℝ m (fderiv ℝ (⇑F)) q (Fin.init w)) v =
          iteratedFDeriv ℝ m (L_v ∘ fderiv ℝ (⇑F)) q (Fin.init w) := by
        change L_v _ = _
        rw [L_v.iteratedFDeriv_comp_left h_fcd.contDiffAt le_rfl]
        rfl
      exact h_eqL
    have h_ih := ih (schwartzDirDerivCLM k v F) p (Fin.init w)
    refine ⟨?_, ?_⟩
    · simp_rw [h_comm2]
      exact h_ih.1
    · rw [iteratedFDeriv_succ_apply_right, h_comm1, h_fn1, h_ih.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [h_comm2]

lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℕ) :
    (a + b) ^ l ≤ 2 ^ l * (a ^ l + b ^ l) := by
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ l ≤ 2 ^ l * (max a b) ^ l := by
    calc (a + b) ^ l ≤ (2 * max a b) ^ l := pow_le_pow_left₀ (add_nonneg ha hb) h1 l
      _ = 2 ^ l * (max a b) ^ l := mul_pow 2 (max a b) l
  have h3 : (max a b) ^ l ≤ a ^ l + b ^ l := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (pow_nonneg ha l)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (pow_nonneg hb l)
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

lemma schwartzDiagTranslateN_poly_bound (k l m : ℕ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Fin 1 → Fin 4 → ℝ) (p : Fin k → Fin 4 → ℝ),
      ‖p‖ ^ l * ‖iteratedFDeriv ℝ m (⇑(schwartzDiagTranslateN k (z 0) F)) p‖ ≤
        C * (1 + ‖z‖ ^ l) := by
  let C : ℝ := 2 ^ l * (SchwartzMap.seminorm ℝ l m F + SchwartzMap.seminorm ℝ 0 m F)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  refine ⟨C, hC_nn, fun z p => ?_⟩
  let v : Fin k → Fin 4 → ℝ := fun _ => z 0
  have hv_norm : ‖v‖ ≤ ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun _ => ?_
    exact norm_le_pi_norm z 0
  have hp_tri : ‖p‖ ≤ ‖p - v‖ + ‖z‖ :=
    (norm_le_norm_sub_add p v).trans (add_le_add le_rfl hv_norm)
  have hp_pow : ‖p‖ ^ l ≤ 2 ^ l * (‖p - v‖ ^ l + ‖z‖ ^ l) :=
    (pow_le_pow_left₀ (norm_nonneg p) hp_tri l).trans
      (add_pow_le_two_pow_mul_add_pow (norm_nonneg (p - v)) (norm_nonneg z) l)
  rw [norm_iteratedFDeriv_schwartzDiagTranslateN_eq]
  have h_sl := SchwartzMap.le_seminorm ℝ l m F (p - v)
  have h_s0 : ‖iteratedFDeriv ℝ m (⇑F) (p - v)‖ ≤ SchwartzMap.seminorm ℝ 0 m F := by
    simpa [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 m F (p - v)
  calc ‖p‖ ^ l * ‖iteratedFDeriv ℝ m (⇑F) (p - v)‖
      ≤ 2 ^ l * (‖p - v‖ ^ l + ‖z‖ ^ l) * ‖iteratedFDeriv ℝ m (⇑F) (p - v)‖ :=
        mul_le_mul_of_nonneg_right hp_pow (norm_nonneg _)
    _ = 2 ^ l * ((‖p - v‖ ^ l * ‖iteratedFDeriv ℝ m (⇑F) (p - v)‖) +
          ‖z‖ ^ l * ‖iteratedFDeriv ℝ m (⇑F) (p - v)‖) := by ring
    _ ≤ 2 ^ l * (SchwartzMap.seminorm ℝ l m F + ‖z‖ ^ l * SchwartzMap.seminorm ℝ 0 m F) := by
        gcongr
    _ ≤ 2 ^ l * ((SchwartzMap.seminorm ℝ l m F + SchwartzMap.seminorm ℝ 0 m F) *
          (1 + ‖z‖ ^ l)) := by
        have hsl_nn := apply_nonneg (SchwartzMap.seminorm ℝ l m) F
        have hs0_nn := apply_nonneg (SchwartzMap.seminorm ℝ 0 m) F
        have hz_nn : 0 ≤ ‖z‖ ^ l := pow_nonneg (norm_nonneg z) l
        have h_prod_nn : 0 ≤ SchwartzMap.seminorm ℝ l m F * ‖z‖ ^ l := mul_nonneg hsl_nn hz_nn
        have h_inner_le : SchwartzMap.seminorm ℝ l m F +
              ‖z‖ ^ l * SchwartzMap.seminorm ℝ 0 m F ≤
            (SchwartzMap.seminorm ℝ l m F + SchwartzMap.seminorm ℝ 0 m F) * (1 + ‖z‖ ^ l) := by
          linarith only [hs0_nn, h_prod_nn]
        exact mul_le_mul_of_nonneg_left h_inner_le (by positivity)
    _ = C * (1 + ‖z‖ ^ l) := by dsimp [C]; ring

def diagConvSchwartz (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin k → Fin 4 → ℝ) ℂ where
  toFun := diagConvRaw k ψ F
  smooth' := contDiff_diagConvRaw k ψ F
  decay' l m := by
    obtain ⟨C_F, hCF_nn, h_bd⟩ := schwartzDiagTranslateN_poly_bound k l m F
    refine ⟨∫ z : Fin 1 → Fin 4 → ℝ, C_F * (1 + ‖z‖ ^ l) * ‖ψ z‖, fun p => ?_⟩
    have h_op : ‖iteratedFDeriv ℝ m (diagConvRaw k ψ F) p‖ ≤
        ∫ z : Fin 1 → Fin 4 → ℝ, ‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound
        (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
      rw [(iteratedFDeriv_diagConvRaw_eq_integral k m ψ F p w).2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_int_w : Integrable (fun z : Fin 1 → Fin 4 → ℝ =>
          ‖ψ z * iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0) w‖) volume :=
        (iteratedFDeriv_diagConvRaw_eq_integral k m ψ F p w).1.norm
      have h_int_dom : Integrable (fun z : Fin 1 → Fin 4 → ℝ =>
          ‖ψ z‖ * (‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ * ∏ i : Fin m, ‖w i‖))
          volume := by
        have h_cont : Continuous (fun z : Fin 1 → Fin 4 → ℝ =>
            ‖ψ z‖ * (‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ * ∏ i : Fin m, ‖w i‖)) :=
          ψ.continuous.norm.mul
            ((((F.smooth (m : ℕ∞)).continuous_iteratedFDeriv le_rfl).comp
              (continuous_const.sub (continuous_pi fun _ => continuous_apply 0))).norm.mul
              continuous_const)
        refine (ψ.integrable.norm.mul_const
          (SchwartzMap.seminorm ℝ 0 m F * ∏ i : Fin m, ‖w i‖)).mono'
          h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h_s0 : ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ ≤
            SchwartzMap.seminorm ℝ 0 m F := by
          simpa [pow_zero, one_mul] using
            SchwartzMap.le_seminorm ℝ 0 m F (p - fun _ => z 0)
        calc ‖ψ z‖ * (‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ * ∏ i : Fin m, ‖w i‖)
            ≤ ‖ψ z‖ * (SchwartzMap.seminorm ℝ 0 m F * ∏ i : Fin m, ‖w i‖) := by gcongr
          _ = ‖ψ z‖ * (SchwartzMap.seminorm ℝ 0 m F * ∏ i : Fin m, ‖w i‖) := rfl
      calc (∫ z : Fin 1 → Fin 4 → ℝ, ‖ψ z * iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0) w‖)
          ≤ ∫ z : Fin 1 → Fin 4 → ℝ,
              ‖ψ z‖ * (‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ * ∏ i : Fin m, ‖w i‖) := by
            refine integral_mono h_int_w h_int_dom fun z => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _)
              (norm_nonneg _)
        _ = (∫ z : Fin 1 → Fin 4 → ℝ, ‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖) *
              ∏ i : Fin m, ‖w i‖ := by
            simp_rw [← mul_assoc]
            rw [integral_mul_const]
    have h_int_mid : Integrable (fun z : Fin 1 → Fin 4 → ℝ =>
        ‖p‖ ^ l * (‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖)) volume := by
      have h_cont : Continuous (fun z : Fin 1 → Fin 4 → ℝ =>
          ‖p‖ ^ l * (‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖)) :=
        continuous_const.mul (ψ.continuous.norm.mul
          (((F.smooth (m : ℕ∞)).continuous_iteratedFDeriv le_rfl).comp
            (continuous_const.sub (continuous_pi fun _ => continuous_apply 0))).norm)
      refine ((ψ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 m F)).const_mul
        (‖p‖ ^ l)).mono' h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h_s0 : ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ ≤ SchwartzMap.seminorm ℝ 0 m F := by
        simpa [pow_zero, one_mul] using
          SchwartzMap.le_seminorm ℝ 0 m F (p - fun _ => z 0)
      gcongr
    have h_int_dom := integrable_polynomial_mul_schwartz 1 ψ C_F l
    calc ‖p‖ ^ l * ‖iteratedFDeriv ℝ m (diagConvRaw k ψ F) p‖
        ≤ ‖p‖ ^ l * ∫ z : Fin 1 → Fin 4 → ℝ,
            ‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖ :=
          mul_le_mul_of_nonneg_left h_op (pow_nonneg (norm_nonneg p) l)
      _ = ∫ z : Fin 1 → Fin 4 → ℝ,
            ‖p‖ ^ l * (‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ z : Fin 1 → Fin 4 → ℝ, C_F * (1 + ‖z‖ ^ l) * ‖ψ z‖ := by
          refine integral_mono h_int_mid h_int_dom fun z => ?_
          have h_bd_z := h_bd z p
          rw [norm_iteratedFDeriv_schwartzDiagTranslateN_eq] at h_bd_z
          calc ‖p‖ ^ l * (‖ψ z‖ * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖)
              = (‖p‖ ^ l * ‖iteratedFDeriv ℝ m (⇑F) (p - fun _ => z 0)‖) * ‖ψ z‖ := by ring
            _ ≤ C_F * (1 + ‖z‖ ^ l) * ‖ψ z‖ :=
                mul_le_mul_of_nonneg_right h_bd_z (norm_nonneg _)

@[simp]
lemma diagConvSchwartz_apply (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x : Fin k → Fin 4 → ℝ) :
    diagConvSchwartz k ψ F x = ∫ z : Fin 1 → Fin 4 → ℝ, ψ z * F (x - fun _ => z 0) := rfl

lemma diagConvSchwartz_sub_left (k : ℕ) (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    diagConvSchwartz k (ψ₁ - ψ₂) F = diagConvSchwartz k ψ₁ F - diagConvSchwartz k ψ₂ F := by
  ext x
  rw [diagConvSchwartz_apply, _root_.sub_apply, diagConvSchwartz_apply, diagConvSchwartz_apply]
  have h_sub : (fun z : Fin 1 → Fin 4 → ℝ => (ψ₁ - ψ₂) z * F (x - fun _ => z 0)) =
      fun z => ψ₁ z * F (x - fun _ => z 0) - ψ₂ z * F (x - fun _ => z 0) := by
    ext z
    simp [_root_.sub_apply, sub_mul]
  rw [h_sub]
  have h_int : ∀ χ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
      Integrable (fun z : Fin 1 → Fin 4 → ℝ => χ z * F (x - fun _ => z 0)) volume := fun χ => by
    have h_cont : Continuous (fun z : Fin 1 → Fin 4 → ℝ => χ z * F (x - fun _ => z 0)) :=
      χ.continuous.mul (F.continuous.comp
        (continuous_const.sub (continuous_pi fun _ => continuous_apply 0)))
    refine (χ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 F)).mono'
      h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    have hF_bd : ‖F (x - fun _ => z 0)‖ ≤ SchwartzMap.seminorm ℝ 0 0 F := by
      simpa [norm_iteratedFDeriv_zero, pow_zero, one_mul] using
        SchwartzMap.le_seminorm ℝ 0 0 F (x - fun _ => z 0)
    exact mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
  exact integral_sub (h_int ψ₁) (h_int ψ₂)

lemma schwartzDiagTranslateN_diagConvSchwartz (k : ℕ) (a : Fin 4 → ℝ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzDiagTranslateN k a (diagConvSchwartz k ψ F) =
      diagConvSchwartz k (schwartzDiagTranslateN 1 a ψ) F := by
  ext x
  rw [schwartzDiagTranslateN_apply, diagConvSchwartz_apply, diagConvSchwartz_apply]
  let va : Fin 1 → Fin 4 → ℝ := fun _ => a
  symm
  refine Eq.trans (MeasureTheory.integral_add_right_eq_self
    (fun z : Fin 1 → Fin 4 → ℝ =>
      schwartzDiagTranslateN 1 a ψ z * F (x - fun _ => z 0)) va).symm ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have h1 : schwartzDiagTranslateN 1 a ψ (z + va) = ψ z := by
    rw [schwartzDiagTranslateN_apply]
    congr 1
    ext i μ
    simp [va]
  have h2 : (x - fun _ => (z + va) 0) = (fun i => x i - a) - fun _ => z 0 := by
    ext i μ
    simp only [Pi.sub_apply, Pi.add_apply, va]
    ring
  dsimp only
  rw [h1, h2]

lemma minkowskiFourier_diagConvSchwartz (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (q : Fin k → Fin 4 → ℝ) :
    minkowskiFourier (diagConvSchwartz k ψ F) q =
      minkowskiFourier ψ (fun _ => ∑ i : Fin k, q i) * minkowskiFourier F q := by
  let H : (Fin k → Fin 4 → ℝ) × (Fin 1 → Fin 4 → ℝ) → ℂ := fun p =>
    (ψ p.2 * F (p.1 - fun _ => p.2 0)) *
      Complex.exp (-(Complex.I * ((∑ i : Fin k, minkowskiInner (q i) (p.1 i) : ℝ) : ℂ)))
  have hH_cont : Continuous H :=
    (ψ.continuous.comp continuous_snd |>.mul
      (F.continuous.comp (continuous_fst.sub
        (continuous_pi fun _ => (continuous_apply 0).comp continuous_snd)))).mul
      (Complex.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_minkowskiPhase k q).comp continuous_fst)))))
  have h_prod_int : Integrable H (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' hH_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · refine ((F.integrable.norm).comp_sub_right (fun _ : Fin k => z 0)
        |>.const_mul ‖ψ z‖).mono' (hH_cont.comp (continuous_id.prodMk continuous_const)
          |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      dsimp [H]
      rw [norm_mul, norm_mul]
      have h_im : -(Complex.I * ((∑ i : Fin k, minkowskiInner (q i) (x i) : ℝ) : ℂ)) =
          ((-(∑ i : Fin k, minkowskiInner (q i) (x i)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h_im, Complex.norm_exp_ofReal_mul_I, mul_one]
    · have h_int_eq : (fun z : Fin 1 → Fin 4 → ℝ => ∫ x : Fin k → Fin 4 → ℝ, ‖H (x, z)‖) =
          fun z => ‖ψ z‖ * ∫ x : Fin k → Fin 4 → ℝ, ‖F x‖ := by
        ext z
        have h_fn : (fun x : Fin k → Fin 4 → ℝ => ‖H (x, z)‖) =
            fun x => ‖ψ z‖ * ‖F (x - fun _ => z 0)‖ := by
          ext x
          dsimp [H]
          rw [norm_mul, norm_mul]
          have h_im : -(Complex.I * ((∑ i : Fin k, minkowskiInner (q i) (x i) : ℝ) : ℂ)) =
              ((-(∑ i : Fin k, minkowskiInner (q i) (x i)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h_im, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [h_fn, integral_const_mul,
          MeasureTheory.integral_sub_right_eq_self (fun x : Fin k → Fin 4 → ℝ => ‖F x‖)
            (fun _ => z 0)]
      rw [h_int_eq]
      exact ψ.integrable.norm.mul_const _
  calc minkowskiFourier (diagConvSchwartz k ψ F) q
      = ∫ x : Fin k → Fin 4 → ℝ, ∫ z : Fin 1 → Fin 4 → ℝ, H (x, z) := by
        dsimp [minkowskiFourier]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [H]
        rw [← integral_mul_const]
    _ = ∫ z : Fin 1 → Fin 4 → ℝ, ∫ x : Fin k → Fin 4 → ℝ, H (x, z) :=
        MeasureTheory.integral_integral_swap h_prod_int
    _ = ∫ z : Fin 1 → Fin 4 → ℝ, ψ z * minkowskiFourier (schwartzDiagTranslateN k (z 0) F) q := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [minkowskiFourier, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp [H]
        have h_sub_x : (x - fun _ => z 0) = fun i : Fin k => x i - z 0 := rfl
        rw [h_sub_x]
        ring
    _ = ∫ z : Fin 1 → Fin 4 → ℝ,
          ψ z * (Complex.exp (-(Complex.I * ((minkowskiInner (∑ i : Fin k, q i) (z 0) : ℝ) :
            ℂ))) * minkowskiFourier F q) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [minkowskiFourier_schwartzDiagTranslateN]
    _ = (∫ z : Fin 1 → Fin 4 → ℝ, ψ z * Complex.exp (-(Complex.I *
          ((∑ j : Fin 1, minkowskiInner (∑ i : Fin k, q i) (z j) : ℝ) : ℂ)))) *
          minkowskiFourier F q := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Fin.sum_univ_one]
        ring
    _ = minkowskiFourier ψ (fun _ => ∑ i : Fin k, q i) * minkowskiFourier F q := rfl

def iterDirDerivSchwartz (k : ℕ) :
    ∀ m : ℕ, (Fin m → (Fin k → Fin 4 → ℝ)) →
      SchwartzMap (Fin k → Fin 4 → ℝ) ℂ → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ
  | 0, _, F => F
  | m + 1, w, F =>
      iterDirDerivSchwartz k m (Fin.init w) (schwartzDirDerivCLM k (w (Fin.last m)) F)

lemma iteratedFDeriv_eq_iterDirDerivSchwartz (k m : ℕ) :
    ∀ (w : Fin m → (Fin k → Fin 4 → ℝ)) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
      (p : Fin k → Fin 4 → ℝ),
      iteratedFDeriv ℝ m (⇑F) p w = iterDirDerivSchwartz k m w F p := by
  induction m with
  | zero =>
    intro w F p
    rw [iteratedFDeriv_zero_apply]
    rfl
  | succ m ih =>
    intro w F p
    rw [iteratedFDeriv_succ_apply_right]
    let v : Fin k → Fin 4 → ℝ := w (Fin.last m)
    let L_v : ((Fin k → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ v
    have h_comm : (iteratedFDeriv ℝ m (fderiv ℝ (⇑F)) p (Fin.init w)) v =
        iteratedFDeriv ℝ m (L_v ∘ fderiv ℝ (⇑F)) p (Fin.init w) := by
      have h_fcd : ContDiff ℝ (m : ℕ) (fderiv ℝ (⇑F)) :=
        (F.smooth (m + 1)).fderiv_right (by simp)
      change L_v _ = _
      rw [L_v.iteratedFDeriv_comp_left h_fcd.contDiffAt le_rfl]
      rfl
    have h_fn : (L_v ∘ fderiv ℝ (⇑F)) = ⇑(schwartzDirDerivCLM k v F) := rfl
    rw [h_comm, h_fn]
    exact ih (Fin.init w) (schwartzDirDerivCLM k v F) p

lemma continuous_jetCoord_schwartzDiagTranslateN (k l m : ℕ)
    (α : Fin m → Fin k × Fin 4) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    Continuous (fun z : Fin 1 → Fin 4 → ℝ =>
      jetCoordLM k l m α (schwartzDiagTranslateN k (z 0) F)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let G := iterDirDerivSchwartz k m (fun r => stdBasisVec k (α r)) F
  let A : ℝ := 2 ^ l *
    (SchwartzMap.seminorm ℝ l 1 G + (‖z₀‖ + 1) ^ l * SchwartzMap.seminorm ℝ 0 1 G)
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _)
      (mul_nonneg (by positivity) (apply_nonneg _ _)))
  refine ⟨min 1 (ε / (A + 1)), lt_min one_pos (div_pos hε (by linarith)), fun z hz => ?_⟩
  rw [lt_min_iff] at hz
  have hz1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz.1
  have hzA : ‖z - z₀‖ < ε / (A + 1) := by simpa [dist_eq_norm] using hz.2
  rw [dist_eq_norm, ← map_sub]
  have h_le_A : ‖jetCoordLM k l m α (schwartzDiagTranslateN k (z 0) F -
      schwartzDiagTranslateN k (z₀ 0) F)‖ ≤ A * ‖z - z₀‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hA_nn (norm_nonneg _))).mpr fun p => ?_
    dsimp [jetCoordLM, jetCoordBCF]
    change ‖((‖p‖ ^ l : ℝ) : ℂ) *
        (iteratedFDeriv ℝ m
          (⇑(schwartzDiagTranslateN k (z 0) F) - ⇑(schwartzDiagTranslateN k (z₀ 0) F)) p
          (fun r => stdBasisVec k (α r)))‖ ≤
      A * ‖z - z₀‖
    rw [iteratedFDeriv_sub_apply ((schwartzDiagTranslateN k (z 0) F).smooth m).contDiffAt
      ((schwartzDiagTranslateN k (z₀ 0) F).smooth m).contDiffAt,
      _root_.sub_apply,
      iteratedFDeriv_schwartzDiagTranslateN, iteratedFDeriv_schwartzDiagTranslateN,
      iteratedFDeriv_eq_iterDirDerivSchwartz, iteratedFDeriv_eq_iterDirDerivSchwartz]
    let q₀ : Fin k → Fin 4 → ℝ := p - fun _ => z₀ 0
    let q₁ : Fin k → Fin 4 → ℝ := p - fun _ => z 0
    have hq_sub : q₁ - q₀ = fun _ => z₀ 0 - z 0 := by
      ext i μ
      simp only [q₁, q₀, Pi.sub_apply]
      ring
    have hq_norm : ‖q₁ - q₀‖ ≤ ‖z - z₀‖ := by
      rw [hq_sub]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => ?_
      have h0 : ‖z₀ 0 - z 0‖ = ‖z 0 - z₀ 0‖ := norm_sub_rev _ _
      rw [h0]
      exact norm_le_pi_norm (z - z₀) 0
    have hq0_mem : q₀ ∈ Metric.closedBall q₀ 1 := Metric.mem_closedBall_self zero_le_one
    have hq1_mem : q₁ ∈ Metric.closedBall q₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hq_norm.trans hz1.le
    let φ : (Fin k → Fin 4 → ℝ) → ℂ := fun y => ((‖p‖ ^ l : ℝ) : ℂ) * G y
    have hφ_diff : ∀ y ∈ Metric.closedBall q₀ 1, DifferentiableAt ℝ φ y := fun y _ =>
      ((G.smooth 1).differentiable one_ne_zero y).const_mul ((‖p‖ ^ l : ℝ) : ℂ)
    have hφ_bd : ∀ y ∈ Metric.closedBall q₀ 1, ‖fderiv ℝ φ y‖ ≤ A := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hp_y : ‖p - y‖ ≤ ‖z₀‖ + 1 := by
        have h_pz₀ : ‖p - q₀‖ ≤ ‖z₀‖ := by
          have hpq : p - q₀ = fun _ => z₀ 0 := by
            ext i μ
            simp [q₀]
          rw [hpq]
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg z₀)).mpr fun _ => ?_
          exact norm_le_pi_norm z₀ 0
        calc ‖p - y‖ = ‖(p - q₀) + (q₀ - y)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖p - q₀‖ + ‖q₀ - y‖ := norm_add_le _ _
          _ = ‖p - q₀‖ + ‖y - q₀‖ := by rw [norm_sub_rev q₀ y]
          _ ≤ ‖z₀‖ + 1 := add_le_add h_pz₀ hy
      have hp_le : ‖p‖ ≤ ‖y‖ + (‖z₀‖ + 1) := by
        calc ‖p‖ = ‖y + (p - y)‖ := by rw [add_sub_cancel]
          _ ≤ ‖y‖ + ‖p - y‖ := norm_add_le _ _
          _ ≤ ‖y‖ + (‖z₀‖ + 1) := add_le_add le_rfl hp_y
      have hp_pow : ‖p‖ ^ l ≤ 2 ^ l * (‖y‖ ^ l + (‖z₀‖ + 1) ^ l) :=
        (pow_le_pow_left₀ (norm_nonneg p) hp_le l).trans
          (add_pow_le_two_pow_mul_add_pow (norm_nonneg y) (by positivity) l)
      have h_fd_φ : fderiv ℝ φ y = ((‖p‖ ^ l : ℝ) : ℂ) • fderiv ℝ (⇑G) y :=
        fderiv_const_mul ((G.smooth 1).differentiable one_ne_zero y) ((‖p‖ ^ l : ℝ) : ℂ)
      rw [h_fd_φ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) l)]
      have hG1 := SchwartzMap.le_seminorm ℝ l 1 G y
      have hG0 : ‖fderiv ℝ (⇑G) y‖ ≤ SchwartzMap.seminorm ℝ 0 1 G := by
        simpa [norm_iteratedFDeriv_one, pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 1 G y
      rw [norm_iteratedFDeriv_one] at hG1
      calc ‖p‖ ^ l * ‖fderiv ℝ (⇑G) y‖
          ≤ 2 ^ l * (‖y‖ ^ l + (‖z₀‖ + 1) ^ l) * ‖fderiv ℝ (⇑G) y‖ :=
            mul_le_mul_of_nonneg_right hp_pow (norm_nonneg _)
        _ = 2 ^ l * (‖y‖ ^ l * ‖fderiv ℝ (⇑G) y‖ + (‖z₀‖ + 1) ^ l * ‖fderiv ℝ (⇑G) y‖) := by
            ring
        _ ≤ A := by
            dsimp [A]
            gcongr
    have h_mvt := (convex_closedBall q₀ 1).norm_image_sub_le_of_norm_fderiv_le
      hφ_diff hφ_bd hq0_mem hq1_mem
    have h_lhs_eq : ((‖p‖ ^ l : ℝ) : ℂ) * (G q₁ - G q₀) = φ q₁ - φ q₀ := by
      dsimp [φ]
      ring
    rw [h_lhs_eq]
    exact h_mvt.trans (mul_le_mul_of_nonneg_left hq_norm hA_nn)
  calc ‖jetCoordLM k l m α (schwartzDiagTranslateN k (z 0) F -
          schwartzDiagTranslateN k (z₀ 0) F)‖
      ≤ A * ‖z - z₀‖ := h_le_A
    _ ≤ (A + 1) * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_left hzA (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

theorem clm_diagConvSchwartz_eq_integral (k : ℕ)
    (T : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    T (diagConvSchwartz k ψ F) =
      ∫ z : Fin 1 → Fin 4 → ℝ, ψ z * T (schwartzDiagTranslateN k (z 0) F) := by
  obtain ⟨s, T_tilde, h_factor⟩ := clm_factors_through_jetSpace k T
  let F_z : (Fin 1 → Fin 4 → ℝ) → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ :=
    fun z => schwartzDiagTranslateN k (z 0) F
  let G : (Fin 1 → Fin 4 → ℝ) → JetSpace k s := fun z => ψ z • jetMap k s (F_z z)
  have hG_int : Integrable G volume := by
    let M_l : ℕ := s.sup Prod.fst
    let h_ex := fun km : { km : ℕ × ℕ // km ∈ s } =>
      schwartzDiagTranslateN_poly_bound k km.1.1 km.1.2 F
    let C_tot : ℝ := ∑ km : { km : ℕ × ℕ // km ∈ s }, (h_ex km).choose
    let E_lp := (PiLp.continuousLinearEquiv ⊤ ℂ (fun _ : JetIdx k s => JetBCF k)).symm
    have hG_eq : G = fun z => E_lp fun j =>
        ψ z • jetCoordLM k j.1.1.1 j.1.1.2 j.2 (F_z z) := by
      funext z
      change ψ z • E_lp (jetMapRaw k s (F_z z)) = _
      rw [← map_smul]
      rfl
    have h_cont : Continuous G := by
      rw [hG_eq]
      exact E_lp.continuous.comp (continuous_pi fun j =>
        ψ.continuous.smul (continuous_jetCoord_schwartzDiagTranslateN k j.1.1.1 j.1.1.2 j.2 F))
    have : SecondCountableTopologyEither (Fin 1 → Fin 4 → ℝ) (JetSpace k s) :=
      ⟨Or.inl inferInstance⟩
    have hC_nn : 0 ≤ C_tot :=
      Finset.sum_nonneg fun km _ => (h_ex km).choose_spec.1
    refine (integrable_polynomial_mul_schwartz 1 ψ (2 * C_tot) M_l).mono
      h_cont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp [G]
    rw [norm_smul]
    have h_lp_bnd : ‖jetMap k s (F_z z)‖ ≤ 2 * C_tot * (1 + ‖z‖ ^ M_l) := by
      by_cases h_ne : Nonempty (JetIdx k s)
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun j => ?_
        have hCkm_nn : 0 ≤ (h_ex j.1).choose := (h_ex j.1).choose_spec.1
        have h_bcf : ‖(jetMap k s (F_z z)).ofLp j‖ ≤
            (h_ex j.1).choose * (1 + ‖z‖ ^ j.1.1.1) := by
          refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun p => ?_
          change ‖((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
              iteratedFDeriv ℝ j.1.1.2 (⇑(F_z z)) p (fun r => stdBasisVec k (j.2 r))‖ ≤ _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) j.1.1.1)]
          have h_eval : ‖iteratedFDeriv ℝ j.1.1.2 (⇑(F_z z)) p
              (fun r => stdBasisVec k (j.2 r))‖ ≤
              ‖iteratedFDeriv ℝ j.1.1.2 (⇑(F_z z)) p‖ := by
            calc _ ≤ _ * ∏ r : Fin j.1.1.2, ‖stdBasisVec k (j.2 r)‖ :=
                  ContinuousMultilinearMap.le_opNorm _ _
              _ ≤ _ * ∏ _r : Fin j.1.1.2, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.prod_le_prod₀ (fun r _ => norm_nonneg _)
                      (fun r _ => norm_stdBasisVec_le_one k (j.2 r)))
                    (norm_nonneg _)
              _ = _ := by simp
          calc ‖p‖ ^ j.1.1.1 * ‖iteratedFDeriv ℝ j.1.1.2 (⇑(F_z z)) p
                  (fun r => stdBasisVec k (j.2 r))‖
              ≤ ‖p‖ ^ j.1.1.1 * ‖iteratedFDeriv ℝ j.1.1.2 (⇑(F_z z)) p‖ :=
                mul_le_mul_of_nonneg_left h_eval (pow_nonneg (norm_nonneg p) j.1.1.1)
            _ ≤ (h_ex j.1).choose * (1 + ‖z‖ ^ j.1.1.1) := (h_ex j.1).choose_spec.2 z p
        have hC_km_le : (h_ex j.1).choose ≤ C_tot :=
          Finset.single_le_sum (fun km _ => (h_ex km).choose_spec.1) (Finset.mem_univ j.1)
        have h_pow_le : 1 + ‖z‖ ^ j.1.1.1 ≤ 2 * (1 + ‖z‖ ^ M_l) :=
          one_add_pow_le_two_mul_one_add_pow ‖z‖ (norm_nonneg z) j.1.1.1 M_l
            (Finset.le_sup (f := Prod.fst) j.1.2)
        calc ‖(jetMap k s (F_z z)).ofLp j‖
            ≤ (h_ex j.1).choose * (1 + ‖z‖ ^ j.1.1.1) := h_bcf
          _ ≤ C_tot * (2 * (1 + ‖z‖ ^ M_l)) := by gcongr
          _ = 2 * C_tot * (1 + ‖z‖ ^ M_l) := by ring
      · rw [not_nonempty_iff] at h_ne
        have h0 : jetMap k s (F_z z) = 0 :=
          (WithLp.equiv ⊤ (JetIdx k s → JetBCF k)).injective (Subsingleton.elim _ _)
        rw [h0, norm_zero]
        positivity
    calc ‖ψ z‖ * ‖jetMap k s (F_z z)‖
        ≤ ‖ψ z‖ * (2 * C_tot * (1 + ‖z‖ ^ M_l)) :=
          mul_le_mul_of_nonneg_left h_lp_bnd (norm_nonneg _)
      _ = 2 * C_tot * (1 + ‖z‖ ^ M_l) * ‖ψ z‖ := by ring
  have h_jet_eq : jetMap k s (diagConvSchwartz k ψ F) = ∫ z, G z := by
    apply (WithLp.equiv ⊤ (JetIdx k s → JetBCF k)).injective
    funext j
    ext p
    let E_jpC : JetSpace k s →L[ℂ] ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ p).comp
        (PiLp.proj ⊤ (𝕜 := ℂ) (fun _ : JetIdx k s => JetBCF k) j)
    let E_jp : JetSpace k s →L[ℝ] ℂ := E_jpC.restrictScalars ℝ
    have h_comm := ContinuousLinearMap.integral_comp_comm E_jp hG_int
    have h_rhs : ((∫ z, G z).ofLp j) p =
        ∫ z : Fin 1 → Fin 4 → ℝ, ψ z * (((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
          iteratedFDeriv ℝ j.1.1.2 (⇑F) (p - fun _ => z 0) (fun r => stdBasisVec k (j.2 r))) := by
      change E_jp (∫ z, G z) = _
      rw [← h_comm]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change E_jpC (ψ z • jetMap k s (F_z z)) = _
      rw [map_smul, smul_eq_mul]
      dsimp [E_jpC, jetMap, jetMapRaw, jetCoordLM, jetCoordBCF]
      rw [PiLp.continuousLinearEquiv_symm_apply]
      simp only [BoundedContinuousFunction.evalCLM_apply, PiLp.proj_apply]
      change ψ z * (((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
          iteratedFDeriv ℝ j.1.1.2 (⇑(schwartzDiagTranslateN k (z 0) F)) p
            (fun r => stdBasisVec k (j.2 r))) = _
      rw [iteratedFDeriv_schwartzDiagTranslateN]
    change ((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
        iteratedFDeriv ℝ j.1.1.2 (diagConvRaw k ψ F) p
          (fun r => stdBasisVec k (j.2 r)) = ((∫ z, G z).ofLp j) p
    rw [h_rhs, (iteratedFDeriv_diagConvRaw_eq_integral k j.1.1.2 ψ F p
      (fun r => stdBasisVec k (j.2 r))).2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    ring
  rw [h_factor, h_jet_eq]
  have h_tilde_comm := ContinuousLinearMap.integral_comp_comm (T_tilde.restrictScalars ℝ) hG_int
  change (T_tilde.restrictScalars ℝ) (∫ z, G z) = _
  rw [← h_tilde_comm]
  congr 1
  ext z
  change T_tilde (ψ z • jetMap k s (F_z z)) = ψ z * T (F_z z)
  rw [map_smul, smul_eq_mul, ← h_factor]

def subGapBumpRaw (m : ℝ) (hm : 0 < m) : ContDiffBump (0 : Fin 1 → Fin 4 → ℝ) where
  rIn := m / 4
  rOut := m / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def subGapMomBump (m : ℝ) (hm : 0 < m) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  ((subGapBumpRaw m hm).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (subGapBumpRaw m hm).contDiff)

lemma subGapMomBump_eq_one_of_norm_le {m : ℝ} (hm : 0 < m)
    {q : Fin 1 → Fin 4 → ℝ} (hq : ‖q‖ ≤ m / 4) :
    subGapMomBump m hm q = 1 := by
  dsimp [subGapMomBump]
  have hb : subGapBumpRaw m hm q = 1 :=
    (subGapBumpRaw m hm).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hq)
  change ((subGapBumpRaw m hm q : ℝ) : ℂ) = 1
  rw [hb, Complex.ofReal_one]

def subGapPosKernel (m : ℝ) (hm : 0 < m) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  invMinkowskiFourierCLM 1 (subGapMomBump m hm)

def smulFin1CLE {c : ℝ} (hc : c ≠ 0) :
    (Fin 1 → Fin 4 → ℝ) ≃L[ℝ] (Fin 1 → Fin 4 → ℝ) where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := by
    ext i μ
    simp [hc]
  right_inv x := by
    ext i μ
    simp [hc]
  map_add' x y := smul_add c x y
  map_smul' r x := smul_comm c r x
  continuous_toFun := continuous_id.const_smul c
  continuous_invFun := continuous_id.const_smul c⁻¹

def subGapPosKernelScale (m : ℝ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  (R⁻¹ ^ 4 : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (smulFin1CLE (inv_ne_zero hR.ne')) (subGapPosKernel m hm)

@[simp]
lemma subGapPosKernelScale_apply (m : ℝ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (z : Fin 1 → Fin 4 → ℝ) :
    subGapPosKernelScale m hm R hR z = ((R⁻¹ ^ 4 : ℝ) : ℂ) * subGapPosKernel m hm (R⁻¹ • z) := by
  dsimp [subGapPosKernelScale]
  rw [_root_.smul_apply, Complex.real_smul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

lemma finrank_fin1_fin4 : Module.finrank ℝ (Fin 1 → Fin 4 → ℝ) = 4 := by
  rw [(piSpaceEquiv 1).toLinearEquiv.finrank_eq]
  simp

lemma minkowskiFourier_subGapPosKernelScale (m : ℝ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (subGapPosKernelScale m hm R hR) p = subGapMomBump m hm (R • p) := by
  let H : (Fin 1 → Fin 4 → ℝ) → ℂ := fun y =>
    subGapPosKernel m hm y *
      Complex.exp (-(Complex.I * ((∑ i : Fin 1, minkowskiInner ((R • p) i) (y i) : ℝ) : ℂ)))
  have h_comp : (fun z : Fin 1 → Fin 4 → ℝ =>
      subGapPosKernel m hm (R⁻¹ • z) *
        Complex.exp (-(Complex.I * ((∑ i : Fin 1, minkowskiInner (p i) (z i) : ℝ) : ℂ)))) =
      fun z => H (R⁻¹ • z) := by
    ext z
    dsimp [H]
    congr 2
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul, minkowskiInner_explicit]
    have hRR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
    have h_m : p 0 0 * z 0 0 - p 0 1 * z 0 1 - p 0 2 * z 0 2 - p 0 3 * z 0 3 =
        R * p 0 0 * (R⁻¹ * z 0 0) - R * p 0 1 * (R⁻¹ * z 0 1) -
          R * p 0 2 * (R⁻¹ * z 0 2) - R * p 0 3 * (R⁻¹ * z 0 3) := by
      calc p 0 0 * z 0 0 - p 0 1 * z 0 1 - p 0 2 * z 0 2 - p 0 3 * z 0 3
          = (R * R⁻¹) * (p 0 0 * z 0 0 - p 0 1 * z 0 1 - p 0 2 * z 0 2 - p 0 3 * z 0 3) := by
              rw [hRR, one_mul]
        _ = R * p 0 0 * (R⁻¹ * z 0 0) - R * p 0 1 * (R⁻¹ * z 0 1) -
              R * p 0 2 * (R⁻¹ * z 0 2) - R * p 0 3 * (R⁻¹ * z 0 3) := by ring
    rw [h_m]
  have h_sc := Measure.integral_comp_smul_of_nonneg (μ := volume) H R⁻¹
    (hR := (by positivity : 0 ≤ R⁻¹))
  rw [finrank_fin1_fin4, inv_pow, inv_inv] at h_sc
  dsimp [minkowskiFourier]
  simp_rw [subGapPosKernelScale_apply, mul_assoc, integral_const_mul]
  rw [h_comp, h_sc, Complex.real_smul, ← mul_assoc]
  have h_inv_pow : ((R⁻¹ ^ 4 : ℝ) : ℂ) * ((R ^ 4 : ℝ) : ℂ) = 1 := by
    push_cast
    have hR4 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR4]
  rw [h_inv_pow, one_mul]
  change minkowskiFourier (subGapPosKernel m hm) (R • p) = subGapMomBump m hm (R • p)
  exact minkowskiFourier_invMinkowskiFourierCLM_one (subGapMomBump m hm) (R • p)

lemma integral_norm_shift_subGapPosKernelScale (m : ℝ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (a : Fin 4 → ℝ) :
    (∫ z : Fin 1 → Fin 4 → ℝ,
        ‖(schwartzDiagTranslateN 1 a (subGapPosKernelScale m hm R hR) -
          subGapPosKernelScale m hm R hR) z‖) =
      ∫ y : Fin 1 → Fin 4 → ℝ,
        ‖subGapPosKernel m hm (fun _ => y 0 - R⁻¹ • a) - subGapPosKernel m hm y‖ := by
  let G : (Fin 1 → Fin 4 → ℝ) → ℝ := fun y =>
    ‖subGapPosKernel m hm (fun _ => y 0 - R⁻¹ • a) - subGapPosKernel m hm y‖
  have h_norm_eq : (fun z : Fin 1 → Fin 4 → ℝ =>
      ‖(schwartzDiagTranslateN 1 a (subGapPosKernelScale m hm R hR) -
        subGapPosKernelScale m hm R hR) z‖) =
      fun z => (R⁻¹ ^ 4) * G (R⁻¹ • z) := by
    ext z
    rw [_root_.sub_apply, schwartzDiagTranslateN_apply, subGapPosKernelScale_apply,
      subGapPosKernelScale_apply, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine congrArg (R⁻¹ ^ 4 * ·) ?_
    dsimp [G]
    refine congrArg (‖· - subGapPosKernel m hm (R⁻¹ • z)‖) ?_
    refine congrArg (subGapPosKernel m hm ·) ?_
    ext i μ
    rw [Subsingleton.elim i 0]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [h_norm_eq, integral_const_mul]
  have h_sc := Measure.integral_comp_smul_of_nonneg (μ := volume) G R⁻¹
    (hR := (by positivity : 0 ≤ R⁻¹))
  rw [finrank_fin1_fin4, inv_pow, inv_inv, smul_eq_mul] at h_sc
  rw [h_sc, ← mul_assoc]
  have h_cancel : R⁻¹ ^ 4 * R ^ 4 = 1 := by field_simp [hR.ne']
  rw [h_cancel, one_mul]


end

end QFT
