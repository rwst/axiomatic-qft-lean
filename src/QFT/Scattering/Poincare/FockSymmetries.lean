import QFT.Scattering.HaagRuelle
import QFT.Scattering.Poincare.HilbertRepresentations

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section
section ModeMatrixAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_star_mul_wignerModeMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (p : Fin 3 → ℝ)
    (s₁ s₂ : Fin L.mode.ν) :
    (∑ s' : Fin L.mode.ν,
        star (wignerModeMatrix L A p s' s₁) * wignerModeMatrix L A p s' s₂) =
      ((massShellEnergy m (massShellBoost m A⁻¹ p) / massShellEnergy m p : ℝ) : ℂ) *
        if s₁ = s₂ then 1 else 0 := by
  simp_rw [wignerModeMatrix_eq_modeProj]
  rw [sum_star_mul_modeProj_rep L A p]
  congr 1
  have h_proj : ∀ s₀ s' : Fin L.mode.ν,
      modeProj L.mode (massShellBoost m A⁻¹ p) (L.dual_w s₀ (massShellBoost m A⁻¹ p)) s' =
        if s' = s₀ then 1 else 0 := fun s₀ s' => L.dual_orthonormal s' s₀ _
  simp_rw [h_proj]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [ite_eq_left rfl, Finset.sum_eq_single s₁]
    · simp
    · intro s' _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s₁))
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun s' _ => ?_
    by_cases h1 : s' = s₁
    · subst h1
      simp [hs]
    · simp [h1]

lemma wignerModeMatrix_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A B : SL2C) (p : Fin 3 → ℝ)
    (s' s : Fin L.mode.ν) :
    (∑ s'' : Fin L.mode.ν,
        wignerModeMatrix L A p s' s'' * wignerModeMatrix L B (massShellBoost m A⁻¹ p) s'' s) =
      wignerModeMatrix L (A * B) p s' s := by
  let p' := massShellBoost m A⁻¹ p
  let p'' := massShellBoost m B⁻¹ p'
  let ξ : ι → ℂ := fun α =>
    (∑ s'' : Fin L.mode.ν, L.dual_w s'' p' α * wignerModeMatrix L B p' s'' s) -
      ∑ β : ι, R.rep B⁻¹ β α * L.dual_w s p'' β
  have h_zero_p' : ∀ s'' : Fin L.mode.ν, modeProj L.mode p' ξ s'' = 0 := by
    intro s''
    dsimp [modeProj, ξ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 :
        (∑ x : Fin L.mode.ν, ∑ α : ι,
          L.mode.w s'' p' α * (L.dual_w x p' α * wignerModeMatrix L B p' x s)) =
        wignerModeMatrix L B p' s'' s := by
      have hterm : ∀ x : Fin L.mode.ν,
          (∑ α : ι, L.mode.w s'' p' α * (L.dual_w x p' α * wignerModeMatrix L B p' x s)) =
            (if s'' = x then 1 else 0) * wignerModeMatrix L B p' x s := by
        intro x
        have hmul :
            (∑ α : ι, L.mode.w s'' p' α * (L.dual_w x p' α * wignerModeMatrix L B p' x s)) =
              (∑ α : ι, L.mode.w s'' p' α * L.dual_w x p' α) * wignerModeMatrix L B p' x s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [hmul, L.dual_orthonormal s'' x p']
      simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 :
        (∑ α : ι, ∑ β : ι, L.mode.w s'' p' α * (R.rep B⁻¹ β α * L.dual_w s p'' β)) =
        wignerModeMatrix L B p' s'' s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
    rw [h1, h2, sub_self]
  have h_sum_zero :
      (∑ s₀ : Fin L.mode.ν,
        star (modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ α) s₀) *
          modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ α) s₀) = 0 := by
    have h_p' : (∑ s₀ : Fin L.mode.ν,
        star (modeProj L.mode p' ξ s₀) * modeProj L.mode p' ξ s₀) = 0 := by
      simp [h_zero_p']
    rw [sum_star_mul_modeProj_rep L A p ξ ξ, h_p', mul_zero]
  have h_pt := eq_zero_of_sum_star_mul_self_eq_zero h_sum_zero s'
  have h_diff_eq :
      modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ α) s' =
        (∑ s'' : Fin L.mode.ν,
          wignerModeMatrix L A p s' s'' * wignerModeMatrix L B p' s'' s) -
          wignerModeMatrix L (A * B) p s' s := by
    dsimp [modeProj, ξ]
    have h_term_diff : ∀ γ : ι,
        L.mode.w s' p γ * ∑ α : ι, R.rep A⁻¹ α γ *
            ((∑ s'' : Fin L.mode.ν, L.dual_w s'' p' α * wignerModeMatrix L B p' s'' s) -
              ∑ β : ι, R.rep B⁻¹ β α * L.dual_w s p'' β) =
          (∑ α : ι, ∑ s'' : Fin L.mode.ν,
            L.mode.w s' p γ * R.rep A⁻¹ α γ * L.dual_w s'' p' α *
              wignerModeMatrix L B p' s'' s) -
          ∑ α : ι, ∑ β : ι,
            L.mode.w s' p γ * R.rep A⁻¹ α γ * (R.rep B⁻¹ β α * L.dual_w s p'' β) := by
      intro γ
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_sub, mul_sub]
      simp_rw [Finset.mul_sum]
      refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun γ _ => h_term_diff γ, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_congr rfl fun γ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s'' _ => ?_
      dsimp [wignerModeMatrix]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
    · have hp_inv : massShellBoost m (A * B)⁻¹ p = p'' := by
        rw [_root_.mul_inv_rev, massShellBoost_mul L.hm]
      have hrep_inv : R.rep (A * B)⁻¹ = R.rep B⁻¹ * R.rep A⁻¹ := by
        rw [_root_.mul_inv_rev, map_mul]
      dsimp [wignerModeMatrix]
      rw [hp_inv, hrep_inv]
      have h_inner : ∀ γ α : ι,
          (∑ β : ι, L.mode.w s' p γ * R.rep A⁻¹ α γ * (R.rep B⁻¹ β α * L.dual_w s p'' β)) =
          ∑ β : ι, L.mode.w s' p γ * (R.rep B⁻¹ β α * R.rep A⁻¹ α γ) * L.dual_w s p'' β :=
        fun γ α => Finset.sum_congr rfl fun β _ => by ring
      rw [Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => h_inner γ α]
      rw [Finset.sum_congr rfl fun γ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [h_diff_eq] at h_pt
  exact sub_eq_zero.mp h_pt

def wignerUnitaryMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (p : Fin 3 → ℝ) :
    Matrix (Fin L.mode.ν) (Fin L.mode.ν) ℂ :=
  fun s' s =>
    ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) : ℝ) : ℂ) *
      wignerModeMatrix L A p s' s

theorem wignerUnitaryMatrix_conjTranspose_mul_self
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (p : Fin 3 → ℝ) :
    (wignerUnitaryMatrix L A p)ᴴ * wignerUnitaryMatrix L A p = 1 := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, wignerUnitaryMatrix]
  have hpos : 0 ≤ massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p) :=
    div_nonneg (massShellEnergy_pos L.hm p).le (massShellEnergy_pos L.hm _).le
  have h_conj :
      star ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) : ℝ) :
        ℂ) *
        ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) : ℝ) :
          ℂ) =
      ((massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  have h_sum :
      (∑ s' : Fin L.mode.ν,
        star
          (((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) : ℝ) :
            ℂ) * wignerModeMatrix L A p s' s₁) *
          (((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) : ℝ) :
            ℂ) * wignerModeMatrix L A p s' s₂)) =
      ((massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p) : ℝ) : ℂ) *
        ∑ s' : Fin L.mode.ν,
          star (wignerModeMatrix L A p s' s₁) * wignerModeMatrix L A p s' s₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    calc
      star (((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) :
          ℝ) : ℂ) * wignerModeMatrix L A p s' s₁) *
        (((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) :
          ℝ) : ℂ) * wignerModeMatrix L A p s' s₂)
        = (star ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) :
              ℝ) : ℂ) *
            ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) :
              ℝ) : ℂ)) *
            (star (wignerModeMatrix L A p s' s₁) * wignerModeMatrix L A p s' s₂) := by
            rw [star_mul']
            ring
      _ = _ := by rw [h_conj]
  rw [h_sum, sum_star_mul_wignerModeMatrix L A p s₁ s₂]
  have hω1 : (massShellEnergy m p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (massShellEnergy_pos L.hm p).ne'
  have hω2 : (massShellEnergy m (massShellBoost m A⁻¹ p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (massShellEnergy_pos L.hm _).ne'
  push_cast
  split_ifs <;> field_simp [hω1, hω2]

theorem wignerUnitaryMatrix_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A B : SL2C) (p : Fin 3 → ℝ) :
    wignerUnitaryMatrix L A p * wignerUnitaryMatrix L B (massShellBoost m A⁻¹ p) =
      wignerUnitaryMatrix L (A * B) p := by
  ext s' s
  rw [Matrix.mul_apply]
  dsimp [wignerUnitaryMatrix]
  have h_fac :
      Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) *
        Real.sqrt
          (massShellEnergy m (massShellBoost m A⁻¹ p) /
            massShellEnergy m (massShellBoost m B⁻¹ (massShellBoost m A⁻¹ p))) =
      Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m (A * B)⁻¹ p)) := by
    have hω1 : 0 < massShellEnergy m p := massShellEnergy_pos L.hm p
    have hω2 : 0 < massShellEnergy m (massShellBoost m A⁻¹ p) := massShellEnergy_pos L.hm _
    have hω3 :
        0 < massShellEnergy m (massShellBoost m B⁻¹ (massShellBoost m A⁻¹ p)) :=
      massShellEnergy_pos L.hm _
    rw [← Real.sqrt_mul (div_nonneg hω1.le hω2.le), div_mul_div_cancel₀ hω2.ne',
      ← massShellBoost_mul L.hm B⁻¹ A⁻¹, ← _root_.mul_inv_rev]
  have h_sum :
      (∑ x : Fin L.mode.ν,
        ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m A⁻¹ p)) : ℝ) :
          ℂ) * wignerModeMatrix L A p s' x *
        (((Real.sqrt
            (massShellEnergy m (massShellBoost m A⁻¹ p) /
              massShellEnergy m (massShellBoost m B⁻¹ (massShellBoost m A⁻¹ p))) : ℝ) : ℂ) *
          wignerModeMatrix L B (massShellBoost m A⁻¹ p) x s)) =
      ((Real.sqrt (massShellEnergy m p / massShellEnergy m (massShellBoost m (A * B)⁻¹ p)) : ℝ) :
        ℂ) * ∑ x : Fin L.mode.ν,
          wignerModeMatrix L A p s' x * wignerModeMatrix L B (massShellBoost m A⁻¹ p) x s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h_fac, Complex.ofReal_mul]
    ring
  rw [h_sum, wignerModeMatrix_mul L A B p s' s]

def pctModeMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (p : Fin 3 → ℝ) (s' s : Fin L.mode.ν) : ℂ :=
  ∑ α : ι, ∑ μ : ι, L.mode.w s' p μ * pctMatrix S α μ * star (L.dual_w s p α)

lemma pctModeMatrix_eq_modeProj
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (p : Fin 3 → ℝ) (s' s : Fin L.mode.ν) :
    pctModeMatrix L p s' s =
      modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (L.dual_w s p α)) s' := by
  dsimp [pctModeMatrix, modeProj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma contDiff_pctModeMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (s' s : Fin L.mode.ν) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => pctModeMatrix L p s' s) := by
  unfold pctModeMatrix
  refine ContDiff.sum fun α _ => ContDiff.sum fun μ _ => ?_
  exact ((L.contDiff_w s' μ).mul contDiff_const).mul
    (Complex.conjCLE.contDiff.comp (L.contDiff_dual_w s α))

lemma sum_star_mul_pctModeMatrix
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (p : Fin 3 → ℝ) (s₁ s₂ : Fin L.mode.ν) :
    (∑ s' : Fin L.mode.ν, star (pctModeMatrix L p s' s₁) * pctModeMatrix L p s' s₂) =
      if s₁ = s₂ then 1 else 0 := by
  simp_rw [pctModeMatrix_eq_modeProj]
  rw [sum_star_mul_modeProj_pct L hε hC_pct p]
  have h_proj : ∀ s₀ s' : Fin L.mode.ν,
      modeProj L.mode p (L.dual_w s₀ p) s' = if s' = s₀ then 1 else 0 :=
    fun s₀ s' => L.dual_orthonormal s' s₀ p
  simp_rw [h_proj]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [ite_eq_left rfl, Finset.sum_eq_single s₁]
    · simp
    · intro s' _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s₁))
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun s' _ => ?_
    by_cases h2 : s' = s₂
    · subst h2
      simp [Ne.symm hs]
    · simp [h2]

lemma pctModeMatrix_mul_conj
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (p : Fin 3 → ℝ) (s'' s : Fin L.mode.ν) :
    (∑ s' : Fin L.mode.ν, pctModeMatrix L p s'' s' * star (pctModeMatrix L p s' s)) =
      if s'' = s then η else 0 := by
  let ξ : ι → ℂ := fun α =>
    (∑ s' : Fin L.mode.ν, L.dual_w s' p α * pctModeMatrix L p s' s) -
      ∑ β : ι, pctMatrix S β α * star (L.dual_w s p β)
  have h_zero : ∀ s' : Fin L.mode.ν, modeProj L.mode p ξ s' = 0 := by
    intro s'
    dsimp [modeProj, ξ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 :
        (∑ x : Fin L.mode.ν, ∑ α : ι,
          L.mode.w s' p α * (L.dual_w x p α * pctModeMatrix L p x s)) =
        pctModeMatrix L p s' s := by
      have hterm : ∀ x : Fin L.mode.ν,
          (∑ α : ι, L.mode.w s' p α * (L.dual_w x p α * pctModeMatrix L p x s)) =
            (if s' = x then 1 else 0) * pctModeMatrix L p x s := by
        intro x
        have hmul :
            (∑ α : ι, L.mode.w s' p α * (L.dual_w x p α * pctModeMatrix L p x s)) =
              (∑ α : ι, L.mode.w s' p α * L.dual_w x p α) * pctModeMatrix L p x s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [hmul, L.dual_orthonormal s' x p]
      simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 :
        (∑ α : ι, ∑ β : ι, L.mode.w s' p α * (pctMatrix S β α * star (L.dual_w s p β))) =
        pctModeMatrix L p s' s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
    rw [h1, ← Complex.star_def, h2, sub_self]
  have h_sum_zero :
      (∑ s₀ : Fin L.mode.ν,
        star (modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ α)) s₀) *
          modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ α)) s₀) = 0 := by
    rw [sum_star_mul_modeProj_pct L hε hC_pct p ξ ξ]
    simp [h_zero]
  have h_pt := eq_zero_of_sum_star_mul_self_eq_zero h_sum_zero s''
  have h_diff_eq :
      modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ α)) s'' =
        (∑ s' : Fin L.mode.ν, pctModeMatrix L p s'' s' * star (pctModeMatrix L p s' s)) -
          if s'' = s then η else 0 := by
    dsimp [modeProj, ξ]
    simp_rw [← Complex.star_def]
    have h_term_diff : ∀ μ : ι,
        L.mode.w s'' p μ * ∑ α : ι, pctMatrix S α μ *
            star ((∑ s' : Fin L.mode.ν, L.dual_w s' p α * pctModeMatrix L p s' s) -
              ∑ β : ι, pctMatrix S β α * star (L.dual_w s p β)) =
          (∑ s' : Fin L.mode.ν, ∑ α : ι,
            L.mode.w s'' p μ * pctMatrix S α μ * star (L.dual_w s' p α) *
              star (pctModeMatrix L p s' s)) -
          ∑ β : ι, ∑ α : ι,
            L.mode.w s'' p μ * (star (pctMatrix S β α) * pctMatrix S α μ) * L.dual_w s p β := by
      intro μ
      rw [Finset.mul_sum]
      have h_alpha : ∀ α : ι,
          L.mode.w s'' p μ * (pctMatrix S α μ *
              star ((∑ s' : Fin L.mode.ν, L.dual_w s' p α * pctModeMatrix L p s' s) -
                ∑ β : ι, pctMatrix S β α * star (L.dual_w s p β))) =
            (∑ s' : Fin L.mode.ν,
              L.mode.w s'' p μ * pctMatrix S α μ * star (L.dual_w s' p α) *
                star (pctModeMatrix L p s' s)) -
            ∑ β : ι,
              L.mode.w s'' p μ * (star (pctMatrix S β α) * pctMatrix S α μ) * L.dual_w s p β := by
        intro α
        rw [star_sub, mul_sub, mul_sub, star_sum, star_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun _ _ => ?_
        · rw [star_mul']
          ring
        · rw [star_mul', star_star]
          ring
      rw [Finset.sum_congr rfl fun α _ => h_alpha α, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm
    rw [Finset.sum_congr rfl fun μ _ => h_term_diff μ, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      dsimp [pctModeMatrix]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
    · have h_self : ∀ β μ : ι,
          (∑ α : ι, star (pctMatrix S β α) * pctMatrix S α μ) =
            if β = μ then η else 0 := by
        intro β μ
        have hmat := pctMatrix_conj_mul_self S hε
        have hent := congrArg (fun M : Matrix ι ι ℂ => M β μ) hmat
        dsimp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hent
        rw [hent, Matrix.one_apply]
        split_ifs <;> simp
      rw [Finset.sum_comm]
      have h_fact : ∀ β μ : ι,
          (∑ α : ι, L.mode.w s'' p μ * (star (pctMatrix S β α) * pctMatrix S α μ) *
            L.dual_w s p β) =
          L.mode.w s'' p μ * (if β = μ then η else 0) * L.dual_w s p β := by
        intro β μ
        have hmul :
            (∑ α : ι, L.mode.w s'' p μ * (star (pctMatrix S β α) * pctMatrix S α μ) *
              L.dual_w s p β) =
            L.mode.w s'' p μ * (∑ α : ι, star (pctMatrix S β α) * pctMatrix S α μ) *
              L.dual_w s p β := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hmul, h_self β μ]
      rw [Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => h_fact β μ]
      have h_collapse :
          (∑ β : ι, ∑ μ : ι,
            L.mode.w s'' p μ * (if β = μ then η else 0) * L.dual_w s p β) =
          η * ∑ μ : ι, L.mode.w s'' p μ * L.dual_w s p μ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_eq_single μ]
        · rw [ite_eq_left rfl]
          ring
        · intro β _ hne
          rw [ite_eq_right hne]
          simp
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ μ))
      rw [h_collapse, L.dual_orthonormal s'' s p]
      split_ifs <;> simp
  rw [h_diff_eq] at h_pt
  exact sub_eq_zero.mp h_pt

lemma pctModeMatrix_mul_conj_wigner
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (A : SL2C) (p : Fin 3 → ℝ)
    (s'' s : Fin L.mode.ν) :
    (∑ s' : Fin L.mode.ν,
        pctModeMatrix L p s'' s' * star (wignerModeMatrix L A p s' s)) =
      ∑ s' : Fin L.mode.ν,
        wignerModeMatrix L A p s'' s' * pctModeMatrix L (massShellBoost m A⁻¹ p) s' s := by
  let p' := massShellBoost m A⁻¹ p
  let ξ₁ : ι → ℂ := fun α =>
    (∑ s' : Fin L.mode.ν, L.dual_w s' p α * wignerModeMatrix L A p s' s) -
      ∑ β : ι, R.rep A⁻¹ β α * L.dual_w s p' β
  have h1_zero : ∀ s' : Fin L.mode.ν, modeProj L.mode p ξ₁ s' = 0 := by
    intro s'
    dsimp [modeProj, ξ₁]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have ha :
        (∑ x : Fin L.mode.ν, ∑ α : ι,
          L.mode.w s' p α * (L.dual_w x p α * wignerModeMatrix L A p x s)) =
        wignerModeMatrix L A p s' s := by
      have hterm : ∀ x : Fin L.mode.ν,
          (∑ α : ι, L.mode.w s' p α * (L.dual_w x p α * wignerModeMatrix L A p x s)) =
            (if s' = x then 1 else 0) * wignerModeMatrix L A p x s := by
        intro x
        have hmul :
            (∑ α : ι, L.mode.w s' p α * (L.dual_w x p α * wignerModeMatrix L A p x s)) =
              (∑ α : ι, L.mode.w s' p α * L.dual_w x p α) * wignerModeMatrix L A p x s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [hmul, L.dual_orthonormal s' x p]
      simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hb :
        (∑ α : ι, ∑ β : ι, L.mode.w s' p α * (R.rep A⁻¹ β α * L.dual_w s p' β)) =
        wignerModeMatrix L A p s' s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
    rw [ha, hb, sub_self]
  have h1_sum :
      (∑ s₀ : Fin L.mode.ν,
        star (modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ₁ α)) s₀) *
          modeProj L.mode p (fun μ => ∑ α : ι, pctMatrix S α μ * star (ξ₁ α)) s₀) = 0 := by
    rw [sum_star_mul_modeProj_pct L hε hC_pct p ξ₁ ξ₁]
    simp [h1_zero]
  have h1_pt := eq_zero_of_sum_star_mul_self_eq_zero h1_sum s''
  have h1_eq :
      (∑ s' : Fin L.mode.ν,
        pctModeMatrix L p s'' s' * star (wignerModeMatrix L A p s' s)) =
      modeProj L.mode p
        (fun μ => ∑ α : ι, ∑ β : ι,
          pctMatrix S α μ * star (R.rep A⁻¹ β α) * star (L.dual_w s p' β)) s'' := by
    apply sub_eq_zero.mp
    rw [← h1_pt]
    dsimp [modeProj, ξ₁]
    simp_rw [← Complex.star_def]
    have h_term_diff : ∀ μ : ι,
        L.mode.w s'' p μ * ∑ α : ι, pctMatrix S α μ *
            star ((∑ s' : Fin L.mode.ν, L.dual_w s' p α * wignerModeMatrix L A p s' s) -
              ∑ β : ι, R.rep A⁻¹ β α * L.dual_w s p' β) =
          (∑ s' : Fin L.mode.ν, ∑ α : ι,
            L.mode.w s'' p μ * pctMatrix S α μ * star (L.dual_w s' p α) *
              star (wignerModeMatrix L A p s' s)) -
          ∑ α : ι, ∑ β : ι,
            L.mode.w s'' p μ *
              (pctMatrix S α μ * star (R.rep A⁻¹ β α) * star (L.dual_w s p' β)) := by
      intro μ
      rw [Finset.mul_sum]
      have h_alpha : ∀ α : ι,
          L.mode.w s'' p μ * (pctMatrix S α μ *
              star ((∑ s' : Fin L.mode.ν, L.dual_w s' p α * wignerModeMatrix L A p s' s) -
                ∑ β : ι, R.rep A⁻¹ β α * L.dual_w s p' β)) =
            (∑ s' : Fin L.mode.ν,
              L.mode.w s'' p μ * pctMatrix S α μ * star (L.dual_w s' p α) *
                star (wignerModeMatrix L A p s' s)) -
            ∑ β : ι,
              L.mode.w s'' p μ *
                (pctMatrix S α μ * star (R.rep A⁻¹ β α) * star (L.dual_w s p' β)) := by
        intro α
        rw [star_sub, mul_sub, mul_sub, star_sum, star_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_
        · rw [star_mul']
          ring
        · rw [star_mul']
          ring
      rw [Finset.sum_congr rfl fun α _ => h_alpha α, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun μ _ => h_term_diff μ, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      dsimp [pctModeMatrix]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp_rw [Finset.mul_sum]
  have h_comm :
      modeProj L.mode p
        (fun μ => ∑ α : ι, ∑ β : ι,
          pctMatrix S α μ * star (R.rep A⁻¹ β α) * star (L.dual_w s p' β)) s'' =
      modeProj L.mode p
        (fun μ => ∑ α : ι, R.rep A⁻¹ α μ *
          ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β)) s'' := by
    dsimp [modeProj]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    have h_entry : ∀ β : ι,
        (∑ α : ι, star (R.rep A⁻¹ β α) * pctMatrix S α μ) =
          ∑ α : ι, pctMatrix S β α * R.rep A⁻¹ α μ := by
      intro β
      have hent := congrArg (fun M : Matrix ι ι ℂ => M β μ) (pctMatrix_comm_rep S A⁻¹)
      dsimp only [Matrix.mul_apply, Matrix.map_apply] at hent
      exact hent
    calc (∑ α : ι, ∑ β : ι, pctMatrix S α μ * star (R.rep A⁻¹ β α) * star (L.dual_w s p' β))
        = ∑ β : ι, (∑ α : ι, star (R.rep A⁻¹ β α) * pctMatrix S α μ) * star (L.dual_w s p' β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ β : ι, (∑ α : ι, pctMatrix S β α * R.rep A⁻¹ α μ) * star (L.dual_w s p' β) := by
          refine Finset.sum_congr rfl fun β _ => by rw [h_entry β]
      _ = ∑ α : ι, R.rep A⁻¹ α μ * ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β) := by
          have h1 :
              (∑ β : ι, (∑ α : ι, pctMatrix S β α * R.rep A⁻¹ α μ) * star (L.dual_w s p' β)) =
              ∑ β : ι, ∑ α : ι, R.rep A⁻¹ α μ * (pctMatrix S β α * star (L.dual_w s p' β)) := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.mul_sum]
  let ξ₂ : ι → ℂ := fun α =>
    (∑ s' : Fin L.mode.ν, L.dual_w s' p' α * pctModeMatrix L p' s' s) -
      ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β)
  have h2_zero : ∀ s' : Fin L.mode.ν, modeProj L.mode p' ξ₂ s' = 0 := by
    intro s'
    dsimp [modeProj, ξ₂]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have ha :
        (∑ x : Fin L.mode.ν, ∑ α : ι,
          L.mode.w s' p' α * (L.dual_w x p' α * pctModeMatrix L p' x s)) =
        pctModeMatrix L p' s' s := by
      have hterm : ∀ x : Fin L.mode.ν,
          (∑ α : ι, L.mode.w s' p' α * (L.dual_w x p' α * pctModeMatrix L p' x s)) =
            (if s' = x then 1 else 0) * pctModeMatrix L p' x s := by
        intro x
        have hmul :
            (∑ α : ι, L.mode.w s' p' α * (L.dual_w x p' α * pctModeMatrix L p' x s)) =
              (∑ α : ι, L.mode.w s' p' α * L.dual_w x p' α) * pctModeMatrix L p' x s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [hmul, L.dual_orthonormal s' x p']
      simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hb :
        (∑ α : ι, ∑ β : ι, L.mode.w s' p' α * (pctMatrix S β α * star (L.dual_w s p' β))) =
        pctModeMatrix L p' s' s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
    rw [ha, ← Complex.star_def, hb, sub_self]
  have h2_sum :
      (∑ s₀ : Fin L.mode.ν,
        star (modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ₂ α) s₀) *
          modeProj L.mode p (fun γ => ∑ α : ι, R.rep A⁻¹ α γ * ξ₂ α) s₀) = 0 := by
    have h_p' : (∑ s₀ : Fin L.mode.ν,
        star (modeProj L.mode p' ξ₂ s₀) * modeProj L.mode p' ξ₂ s₀) = 0 := by
      simp [h2_zero]
    rw [sum_star_mul_modeProj_rep L A p ξ₂ ξ₂, h_p', mul_zero]
  have h2_pt := eq_zero_of_sum_star_mul_self_eq_zero h2_sum s''
  have h2_eq :
      (∑ s' : Fin L.mode.ν, wignerModeMatrix L A p s'' s' * pctModeMatrix L p' s' s) =
      modeProj L.mode p
        (fun μ => ∑ α : ι, R.rep A⁻¹ α μ *
          ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β)) s'' := by
    apply sub_eq_zero.mp
    rw [← h2_pt]
    dsimp [modeProj, ξ₂]
    simp_rw [← Complex.star_def]
    have h_term_diff : ∀ μ : ι,
        L.mode.w s'' p μ * ∑ α : ι, R.rep A⁻¹ α μ *
            ((∑ s' : Fin L.mode.ν, L.dual_w s' p' α * pctModeMatrix L p' s' s) -
              ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β)) =
          (∑ s' : Fin L.mode.ν, ∑ α : ι,
            L.mode.w s'' p μ * R.rep A⁻¹ α μ * L.dual_w s' p' α * pctModeMatrix L p' s' s) -
          ∑ α : ι, L.mode.w s'' p μ * (R.rep A⁻¹ α μ *
            ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β)) := by
      intro μ
      rw [Finset.mul_sum]
      have h_alpha : ∀ α : ι,
          L.mode.w s'' p μ * (R.rep A⁻¹ α μ *
              ((∑ s' : Fin L.mode.ν, L.dual_w s' p' α * pctModeMatrix L p' s' s) -
                ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β))) =
            (∑ s' : Fin L.mode.ν,
              L.mode.w s'' p μ * R.rep A⁻¹ α μ * L.dual_w s' p' α * pctModeMatrix L p' s' s) -
            L.mode.w s'' p μ *
              (R.rep A⁻¹ α μ * ∑ β : ι, pctMatrix S β α * star (L.dual_w s p' β)) := by
        intro α
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring) rfl
      rw [Finset.sum_congr rfl fun α _ => h_alpha α, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) Finset.sum_comm rfl
    rw [Finset.sum_congr rfl fun μ _ => h_term_diff μ, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      dsimp [wignerModeMatrix]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      exact Finset.mul_sum _ _ _
  rw [h1_eq, h_comm, ← h2_eq]

end ModeMatrixAlgebra

section FockWavepacketTransforms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma spatialPart_massShellVec (m : ℝ) (p : Fin 3 → ℝ) :
    spatialPart (massShellVec m p) = p := by
  ext j
  fin_cases j <;> rfl

def lorentzModeWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) : SmoothWavepacket where
  amp p := wignerModeMatrix L A p s' s * f.amp (massShellBoost m A⁻¹ p)
  smooth := (contDiff_wignerModeMatrix L A s' s).mul
    (f.smooth.comp (contDiff_massShellBoost L.hm A⁻¹))
  compactSupport := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.compactSupport.isCompact.image (contDiff_massShellBoost L.hm A).continuous) ?_
    intro p hp
    rw [Function.mem_support] at hp
    have hf_ne : f.amp (massShellBoost m A⁻¹ p) ≠ 0 := by
      intro h0
      exact hp (by simp [h0])
    refine ⟨massShellBoost m A⁻¹ p, subset_tsupport _ (Function.mem_support.mpr hf_ne), ?_⟩
    exact massShellBoost_comp_inv L.hm A p

@[simp]
lemma lorentzModeWavepacket_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (lorentzModeWavepacket L A s' s f).amp p =
      wignerModeMatrix L A p s' s * f.amp (massShellBoost m A⁻¹ p) := rfl

lemma tsupport_lorentzModeWavepacket_subset
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    tsupport (lorentzModeWavepacket L A s' s f).amp ⊆ massShellBoost m A '' tsupport f.amp := by
  have hK : IsCompact (massShellBoost m A '' tsupport f.amp) :=
    f.compactSupport.isCompact.image (contDiff_massShellBoost L.hm A).continuous
  refine closure_minimal ?_ hK.isClosed
  intro p hp
  rw [Function.mem_support, lorentzModeWavepacket_apply] at hp
  have hf_ne : f.amp (massShellBoost m A⁻¹ p) ≠ 0 := fun h0 => hp (by simp [h0])
  exact ⟨massShellBoost m A⁻¹ p, subset_tsupport _ (Function.mem_support.mpr hf_ne),
    massShellBoost_comp_inv L.hm A p⟩

lemma velocityDisjoint_lorentzModeWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s'₁ s₁ s'₂ s₂ : Fin L.mode.ν) {f₁ f₂ : SmoothWavepacket}
    (hf : VelocityDisjoint m f₁ f₂) :
    VelocityDisjoint m (lorentzModeWavepacket L A s'₁ s₁ f₁)
      (lorentzModeWavepacket L A s'₂ s₂ f₂) := by
  rw [velocityDisjoint_iff_tsupport_disjoint L.hm] at hf ⊢
  refine (Set.disjoint_image_of_injective ?_ hf).mono
    (tsupport_lorentzModeWavepacket_subset L A s'₁ s₁ f₁)
    (tsupport_lorentzModeWavepacket_subset L A s'₂ s₂ f₂)
  intro p q hpq
  exact (massShellBoost_injOn L.hm A) trivial trivial hpq

lemma lorentzModeWavepacket_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    lorentzModeWavepacket L 1 s' s f = if s' = s then f else zeroWavepacket := by
  apply SmoothWavepacket.ext
  funext p
  rw [lorentzModeWavepacket_apply, wignerModeMatrix_one, inv_one, massShellBoost_one]
  split_ifs <;> simp

lemma lorentzModeWavepacket_neg_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    lorentzModeWavepacket L (-1) s' s f =
      if s' = s then smulWavepacket η f else zeroWavepacket := by
  have hinv : (-1 : SL2C)⁻¹ = -1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  apply SmoothWavepacket.ext
  funext p
  rw [lorentzModeWavepacket_apply, wignerModeMatrix_neg_one L hε, hinv, massShellBoost_neg_one]
  split_ifs <;> simp

lemma finsetSum_lorentzModeWavepacket_comp
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A B : SL2C)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    finsetSumWavepacket Finset.univ
        (fun b => lorentzModeWavepacket L A s' b (lorentzModeWavepacket L B b s f)) =
      lorentzModeWavepacket L (A * B) s' s f := by
  apply SmoothWavepacket.ext
  funext p
  simp only [finsetSumWavepacket_apply, lorentzModeWavepacket_apply]
  have h_eq :
      (∑ b : Fin L.mode.ν,
        wignerModeMatrix L A p s' b *
          (wignerModeMatrix L B (massShellBoost m A⁻¹ p) b s *
            f.amp (massShellBoost m B⁻¹ (massShellBoost m A⁻¹ p)))) =
      (∑ b : Fin L.mode.ν,
        wignerModeMatrix L A p s' b * wignerModeMatrix L B (massShellBoost m A⁻¹ p) b s) *
        f.amp (massShellBoost m (A * B)⁻¹ p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [_root_.mul_inv_rev, massShellBoost_mul L.hm]
    ring
  rw [h_eq, wignerModeMatrix_mul L A B p s' s]

lemma lorentzModeWavepacket_translateWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (a : Fin 4 → ℝ)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    lorentzModeWavepacket L A s' s (translateWavepacket m L.hm a f) =
      translateWavepacket m L.hm ((lorentzOfSL2C A).mulVec a)
        (lorentzModeWavepacket L A s' s f) := by
  apply SmoothWavepacket.ext
  funext p
  simp only [lorentzModeWavepacket_apply, translateWavepacket_apply]
  have h_mink :
      minkowskiInner (massShellVec m (massShellBoost m A⁻¹ p)) a =
        minkowskiInner (massShellVec m p) ((lorentzOfSL2C A).mulVec a) := by
    rw [← lorentzOfSL2C_mulVec_massShellVec L.hm A⁻¹ p, ← minkowskiInner_lorentz_pair A]
  have hph :
      fockMinkowskiPhase a (massShellVec m (massShellBoost m A⁻¹ p)) =
        fockMinkowskiPhase ((lorentzOfSL2C A).mulVec a) (massShellVec m p) := by
    dsimp [fockMinkowskiPhase]
    rw [h_mink]
  rw [hph]
  ring

def pctModeWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) : SmoothWavepacket where
  amp p := pctModeMatrix L p s' s * star (f.amp p)
  smooth := (contDiff_pctModeMatrix L s' s).mul (Complex.conjCLE.contDiff.comp f.smooth)
  compactSupport :=
    (HasCompactSupport.comp_left f.compactSupport (star_zero ℂ)).mul_left

@[simp]
lemma pctModeWavepacket_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (pctModeWavepacket L s' s f).amp p = pctModeMatrix L p s' s * star (f.amp p) := rfl

lemma tsupport_pctModeWavepacket_subset
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    tsupport (pctModeWavepacket L s' s f).amp ⊆ tsupport f.amp := by
  refine closure_mono fun p hp => ?_
  rw [Function.mem_support, pctModeWavepacket_apply] at hp
  rw [Function.mem_support]
  intro h0
  exact hp (by simp [h0])

lemma velocityDisjoint_pctModeWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (s'₁ s₁ s'₂ s₂ : Fin L.mode.ν) {f₁ f₂ : SmoothWavepacket}
    (hf : VelocityDisjoint m f₁ f₂) :
    VelocityDisjoint m (pctModeWavepacket L s'₁ s₁ f₁)
      (pctModeWavepacket L s'₂ s₂ f₂) := by
  rw [velocityDisjoint_iff_tsupport_disjoint L.hm] at hf ⊢
  exact hf.mono (tsupport_pctModeWavepacket_subset L s'₁ s₁ f₁)
    (tsupport_pctModeWavepacket_subset L s'₂ s₂ f₂)

lemma finsetSum_pctModeWavepacket_comp
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell)
    (s'' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    finsetSumWavepacket Finset.univ
        (fun b => pctModeWavepacket L s'' b (pctModeWavepacket L b s f)) =
      if s'' = s then smulWavepacket η f else zeroWavepacket := by
  apply SmoothWavepacket.ext
  funext p
  simp only [finsetSumWavepacket_apply, pctModeWavepacket_apply]
  trans (∑ b : Fin L.mode.ν, pctModeMatrix L p s'' b * star (pctModeMatrix L p b s)) * f.amp p
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [star_mul', star_star]
    ring
  · rw [pctModeMatrix_mul_conj L hε hC_pct p s'' s]
    split_ifs <;> simp

lemma pctModeWavepacket_translateWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (a : Fin 4 → ℝ)
    (s' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    pctModeWavepacket L s' s (translateWavepacket m L.hm a f) =
      translateWavepacket m L.hm (-a) (pctModeWavepacket L s' s f) := by
  apply SmoothWavepacket.ext
  funext p
  simp only [pctModeWavepacket_apply, translateWavepacket_apply, star_mul']
  have hph : star (fockMinkowskiPhase a (massShellVec m p)) =
      fockMinkowskiPhase (-a) (massShellVec m p) := by
    unfold fockMinkowskiPhase
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    have h_mink :
        minkowskiInner (massShellVec m p) (-a) = -minkowskiInner (massShellVec m p) a := by
      simp only [minkowskiInner_explicit, Pi.neg_apply]
      ring
    rw [h_mink, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rw [hph]
  ring

lemma finsetSum_pctModeWavepacket_lorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (A : SL2C)
    (s'' s : Fin L.mode.ν) (f : SmoothWavepacket) :
    finsetSumWavepacket Finset.univ
        (fun b => pctModeWavepacket L s'' b (lorentzModeWavepacket L A b s f)) =
      finsetSumWavepacket Finset.univ
        (fun b => lorentzModeWavepacket L A s'' b (pctModeWavepacket L b s f)) := by
  apply SmoothWavepacket.ext
  funext p
  simp only [finsetSumWavepacket_apply, pctModeWavepacket_apply, lorentzModeWavepacket_apply]
  calc
    ∑ b : Fin L.mode.ν,
        pctModeMatrix L p s'' b *
          star (wignerModeMatrix L A p b s * f.amp (massShellBoost m A⁻¹ p))
      = (∑ b : Fin L.mode.ν, pctModeMatrix L p s'' b * star (wignerModeMatrix L A p b s)) *
          star (f.amp (massShellBoost m A⁻¹ p)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [star_mul']
          ring
    _ = (∑ b : Fin L.mode.ν,
          wignerModeMatrix L A p s'' b * pctModeMatrix L (massShellBoost m A⁻¹ p) b s) *
          star (f.amp (massShellBoost m A⁻¹ p)) := by
          rw [pctModeMatrix_mul_conj_wigner L hε hC_pct A p s'' s]
    _ = ∑ b : Fin L.mode.ν,
          wignerModeMatrix L A p s'' b *
            (pctModeMatrix L (massShellBoost m A⁻¹ p) b s *
              star (f.amp (massShellBoost m A⁻¹ p))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring

lemma inner_sum_fockOneParticleVec_lorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s₁ s₂ : Fin L.mode.ν) (f₁ f₂ : SmoothWavepacket) :
    ⟪∑ s' : Fin L.mode.ν, fockOneParticleVec L.mode.ν s' (lorentzModeWavepacket L A s' s₁ f₁),
      ∑ s' : Fin L.mode.ν, fockOneParticleVec L.mode.ν s' (lorentzModeWavepacket L A s' s₂ f₂)⟫_ℂ =
      ⟪fockOneParticleVec L.mode.ν s₁ f₁, fockOneParticleVec L.mode.ν s₂ f₂⟫_ℂ := by
  rw [sum_inner]
  simp_rw [inner_sum, inner_fockOneParticleVec_eq]
  have h_coll :
      (∑ s' : Fin L.mode.ν, ∑ s'' : Fin L.mode.ν,
        if s' = s'' then
          ∫ p : Fin 3 → ℝ,
            star ((lorentzModeWavepacket L A s' s₁ f₁).amp p) *
              (lorentzModeWavepacket L A s'' s₂ f₂).amp p
        else 0) =
      ∑ s' : Fin L.mode.ν,
        ∫ p : Fin 3 → ℝ,
          star ((lorentzModeWavepacket L A s' s₁ f₁).amp p) *
            (lorentzModeWavepacket L A s' s₂ f₂).amp p := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single s']
    · simp
    · intro s'' _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s'))
  have hint : ∀ s' : Fin L.mode.ν,
      Integrable (fun p : Fin 3 → ℝ =>
        star ((lorentzModeWavepacket L A s' s₁ f₁).amp p) *
          (lorentzModeWavepacket L A s' s₂ f₂).amp p) volume := fun s' =>
    ((lorentzModeWavepacket L A s' s₁ f₁).smooth.continuous.star.mul
      (lorentzModeWavepacket L A s' s₂ f₂).smooth.continuous).integrable_of_hasCompactSupport
      (lorentzModeWavepacket L A s' s₂ f₂).compactSupport.mul_left
  rw [h_coll, ← integral_finsetSum Finset.univ fun s' _ => hint s']
  have h_pt :
      (fun p : Fin 3 → ℝ =>
        ∑ s' : Fin L.mode.ν,
          star ((lorentzModeWavepacket L A s' s₁ f₁).amp p) *
            (lorentzModeWavepacket L A s' s₂ f₂).amp p) =
      fun p : Fin 3 → ℝ =>
        (if s₁ = s₂ then
          ((massShellEnergy m (massShellBoost m A⁻¹ p) / massShellEnergy m p : ℝ) : ℂ) *
            (star (f₁.amp (massShellBoost m A⁻¹ p)) * f₂.amp (massShellBoost m A⁻¹ p))
        else 0) := by
    ext p
    have h_fact :
        (∑ s' : Fin L.mode.ν,
          star (wignerModeMatrix L A p s' s₁ * f₁.amp (massShellBoost m A⁻¹ p)) *
            (wignerModeMatrix L A p s' s₂ * f₂.amp (massShellBoost m A⁻¹ p))) =
        (∑ s' : Fin L.mode.ν,
          star (wignerModeMatrix L A p s' s₁) * wignerModeMatrix L A p s' s₂) *
          (star (f₁.amp (massShellBoost m A⁻¹ p)) * f₂.amp (massShellBoost m A⁻¹ p)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [star_mul']
      ring
    dsimp only [lorentzModeWavepacket_apply]
    rw [h_fact, sum_star_mul_wignerModeMatrix L A p s₁ s₂]
    split_ifs <;> ring
  rw [h_pt]
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [↓reduceIte]
    let F : (Fin 4 → ℝ) → ℂ := fun q =>
      ((2 * q 0 : ℝ) : ℂ) * (star (f₁.amp (spatialPart q)) * f₂.amp (spatialPart q))
    have h_jac := integral_massShell_lorentzOfSL2C_eq L.hm A⁻¹ F
    have hL_eq :
        (fun p : Fin 3 → ℝ =>
          ((massShellEnergy m (massShellBoost m A⁻¹ p) / massShellEnergy m p : ℝ) : ℂ) *
            (star (f₁.amp (massShellBoost m A⁻¹ p)) * f₂.amp (massShellBoost m A⁻¹ p))) =
        fun p : Fin 3 → ℝ =>
          ((2 * massShellEnergy m p)⁻¹ : ℂ) *
            F ((lorentzOfSL2C A⁻¹).mulVec (massShellVec m p)) := by
      ext p
      dsimp [F]
      rw [lorentzOfSL2C_mulVec_massShellVec L.hm A⁻¹ p, spatialPart_massShellVec]
      have h0 : massShellVec m (massShellBoost m A⁻¹ p) 0 =
          massShellEnergy m (massShellBoost m A⁻¹ p) := rfl
      have hω1 : (massShellEnergy m p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (massShellEnergy_pos L.hm p).ne'
      rw [h0]
      push_cast
      field_simp [hω1]
    have hR_eq :
        (fun p : Fin 3 → ℝ => ((2 * massShellEnergy m p)⁻¹ : ℂ) * F (massShellVec m p)) =
        fun p : Fin 3 → ℝ => star (f₁.amp p) * f₂.amp p := by
      ext p
      dsimp [F]
      rw [spatialPart_massShellVec]
      have h0 : massShellVec m p 0 = massShellEnergy m p := rfl
      have hω1 : (massShellEnergy m p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (massShellEnergy_pos L.hm p).ne'
      rw [h0]
      push_cast
      field_simp [hω1]
    rw [hL_eq, h_jac, hR_eq]
  · simp_rw [ite_eq_right hs]
    simp only [integral_zero]

lemma inner_sum_fockOneParticleVec_pct
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell)
    (s₁ s₂ : Fin L.mode.ν) (f₁ f₂ : SmoothWavepacket) :
    ⟪∑ s' : Fin L.mode.ν, fockOneParticleVec L.mode.ν s' (pctModeWavepacket L s' s₁ f₁),
      ∑ s' : Fin L.mode.ν, fockOneParticleVec L.mode.ν s' (pctModeWavepacket L s' s₂ f₂)⟫_ℂ =
      star ⟪fockOneParticleVec L.mode.ν s₁ f₁, fockOneParticleVec L.mode.ν s₂ f₂⟫_ℂ := by
  rw [sum_inner]
  simp_rw [inner_sum, inner_fockOneParticleVec_eq]
  have h_coll :
      (∑ s' : Fin L.mode.ν, ∑ s'' : Fin L.mode.ν,
        if s' = s'' then
          ∫ p : Fin 3 → ℝ,
            star ((pctModeWavepacket L s' s₁ f₁).amp p) *
              (pctModeWavepacket L s'' s₂ f₂).amp p
        else 0) =
      ∑ s' : Fin L.mode.ν,
        ∫ p : Fin 3 → ℝ,
          star ((pctModeWavepacket L s' s₁ f₁).amp p) *
            (pctModeWavepacket L s' s₂ f₂).amp p := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single s']
    · simp
    · intro s'' _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s'))
  have hint : ∀ s' : Fin L.mode.ν,
      Integrable (fun p : Fin 3 → ℝ =>
        star ((pctModeWavepacket L s' s₁ f₁).amp p) *
          (pctModeWavepacket L s' s₂ f₂).amp p) volume := fun s' =>
    ((pctModeWavepacket L s' s₁ f₁).smooth.continuous.star.mul
      (pctModeWavepacket L s' s₂ f₂).smooth.continuous).integrable_of_hasCompactSupport
      (pctModeWavepacket L s' s₂ f₂).compactSupport.mul_left
  rw [h_coll, ← integral_finsetSum Finset.univ fun s' _ => hint s']
  have h_pt :
      (fun p : Fin 3 → ℝ =>
        ∑ s' : Fin L.mode.ν,
          star ((pctModeWavepacket L s' s₁ f₁).amp p) *
            (pctModeWavepacket L s' s₂ f₂).amp p) =
      fun p : Fin 3 → ℝ =>
        (if s₁ = s₂ then star (star (f₁.amp p) * f₂.amp p) else 0) := by
    ext p
    have h_fact :
        (∑ s' : Fin L.mode.ν,
          star (pctModeMatrix L p s' s₁ * star (f₁.amp p)) *
            (pctModeMatrix L p s' s₂ * star (f₂.amp p))) =
        (∑ s' : Fin L.mode.ν, star (pctModeMatrix L p s' s₁) * pctModeMatrix L p s' s₂) *
          star (star (f₁.amp p) * f₂.amp p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [star_mul', star_mul', star_star]
      ring
    dsimp only [pctModeWavepacket_apply]
    rw [h_fact, sum_star_mul_pctModeMatrix L hε hC_pct p s₁ s₂]
    split_ifs <;> ring
  rw [h_pt]
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [↓reduceIte]
    rw [Complex.star_def, ← integral_conj]
  · simp_rw [ite_eq_right hs]
    simp only [integral_zero, star_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma symmFockMultiParticleVec_eq_zero_of_zero_slot
    (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1) (r : ℕ)
    (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) {i₀ : Fin r}
    (hf0 : f i₀ = zeroWavepacket) :
    symmFockMultiParticleVec ν η hη r s f = 0 := by
  apply Subtype.ext
  rw [coe_symmFockMultiParticleVec, Submodule.coe_zero]
  have h_zero : symmSector ν r η (fockProdAmp ν r s f) = 0 := by
    ext ⟨k, s'⟩
    unfold symmSector
    have hsum :
        (∑ π : Equiv.Perm (Fin r),
          η ^ permInversions π * fockProdAmp ν r s f (fockSectorPermEquiv ν r π (k, s'))) = 0 := by
      refine Finset.sum_eq_zero fun π _ => ?_
      have hamp : fockProdAmp ν r s f (fockSectorPermEquiv ν r π (k, s')) = 0 := by
        dsimp [fockProdAmp, fockSectorPermEquiv]
        split_ifs
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [hf0]
          rfl
        · rfl
      rw [hamp, mul_zero]
    rw [hsum, mul_zero]
    rfl
  exact (liftSectorToFock_congr _ _ measurable_const MemLp.zero
    (fun x => congrFun h_zero x)).trans (liftSectorToFock_zero ν r)

omit [Fintype ι] [DecidableEq ι] in
lemma symmFockMultiParticleVec_smul_all
    (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1) (r : ℕ)
    (s : Fin r → Fin ν) (c : ℂ) (f : Fin r → SmoothWavepacket) :
    symmFockMultiParticleVec ν η hη r s (fun i => smulWavepacket c (f i)) =
      (c ^ r) • symmFockMultiParticleVec ν η hη r s f := by
  apply Subtype.ext
  rw [coe_symmFockMultiParticleVec, Submodule.coe_smul_of_tower, coe_symmFockMultiParticleVec]
  have h_fn :
      symmSector ν r η (fockProdAmp ν r s (fun i => smulWavepacket c (f i))) =
        c ^ r • symmSector ν r η (fockProdAmp ν r s f) := by
    ext x
    unfold symmSector
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_term : ∀ π : Equiv.Perm (Fin r),
        fockProdAmp ν r s (fun i => smulWavepacket c (f i)) (fockSectorPermEquiv ν r π x) =
          c ^ r * fockProdAmp ν r s f (fockSectorPermEquiv ν r π x) := by
      intro π
      dsimp [fockProdAmp, fockSectorPermEquiv]
      split_ifs
      · simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      · simp
    simp_rw [h_term]
    have h_eq :
        (∑ π : Equiv.Perm (Fin r),
          c ^ r * (η ^ permInversions π * fockProdAmp ν r s f (fockSectorPermEquiv ν r π x))) =
        c ^ r * ∑ π : Equiv.Perm (Fin r),
          η ^ permInversions π * fockProdAmp ν r s f (fockSectorPermEquiv ν r π x) :=
      (Finset.mul_sum _ _ _).symm
    have h_in :
        (∑ π : Equiv.Perm (Fin r),
          η ^ permInversions π *
            (c ^ r * fockProdAmp ν r s f (fockSectorPermEquiv ν r π x))) =
        ∑ π : Equiv.Perm (Fin r),
          c ^ r *
            (η ^ permInversions π * fockProdAmp ν r s f (fockSectorPermEquiv ν r π x)) :=
      Finset.sum_congr rfl fun π _ => by ring
    rw [h_in, h_eq]
    ring
  rw [← liftSectorToFock_smul (c ^ r)
    (measurable_symmSector η (measurable_fockProdAmp ν r s f))
    (memLp_symmSector η (memLp_fockProdAmp ν r s f))]
  exact liftSectorToFock_congr _ _ _ _ fun x => congrFun h_fn x

omit [Fintype ι] [DecidableEq ι] in
lemma symmFockMultiParticleVec_finsetSum_pi {κ : Type*} [Fintype κ]
    (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1) (r : ℕ)
    (s : Fin r → Fin ν) (g : Fin r → κ → SmoothWavepacket) :
    (∑ c : Fin r → κ, symmFockMultiParticleVec ν η hη r s (fun i => g i (c i))) =
      symmFockMultiParticleVec ν η hη r s (fun i => finsetSumWavepacket Finset.univ (g i)) := by
  apply Subtype.ext
  rw [Submodule.coe_sum, coe_symmFockMultiParticleVec]
  simp_rw [coe_symmFockMultiParticleVec]
  let G : (Fin r → κ) → FockSectorDom ν r → ℂ := fun c =>
    symmSector ν r η (fockProdAmp ν r s (fun i => g i (c i)))
  let hmG : ∀ c, Measurable (G c) := fun c =>
    measurable_symmSector η (measurable_fockProdAmp ν r s _)
  let hpG : ∀ c, MemLp (G c) 2 (fockSectorMeasure ν r) := fun c =>
    memLp_symmSector η (memLp_fockProdAmp ν r s _)
  have hsum_meas : Measurable (∑ c : Fin r → κ, G c) := by
    have h_eq : (∑ c : Fin r → κ, G c) = fun x => ∑ c : Fin r → κ, G c x := by
      ext x
      simp
    rw [h_eq]
    exact Finset.measurable_fun_sum Finset.univ fun c _ => hmG c
  have hsum_mem : MemLp (∑ c : Fin r → κ, G c) 2 (fockSectorMeasure ν r) :=
    MeasureTheory.memLp_finsetSum' Finset.univ fun c _ => hpG c
  refine Eq.trans
    ((Finset.sum_congr rfl fun c _ => liftSectorToFock_congr _ _ _ _ fun _ => rfl).trans
      (liftSectorToFock_finsetSum ν r Finset.univ G hmG hpG hsum_meas hsum_mem).symm) ?_
  refine liftSectorToFock_congr _ _ _ _ fun x => ?_
  simp only [Finset.sum_apply]
  dsimp only [G]
  unfold symmSector
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases h : x.2 ∘ π = s
  · have hL :
        (∑ c : Fin r → κ,
          fockProdAmp ν r s (fun i => g i (c i)) (fockSectorPermEquiv ν r π x)) =
        ∑ c : Fin r → κ, ∏ i : Fin r, (g i (c i)).amp (x.1 (π i)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [fockProdAmp, fockSectorPermEquiv, h]
    have hR :
        fockProdAmp ν r s (fun i => finsetSumWavepacket Finset.univ (g i))
          (fockSectorPermEquiv ν r π x) =
        ∏ i : Fin r, ∑ a : κ, (g i a).amp (x.1 (π i)) := by
      simp [fockProdAmp, fockSectorPermEquiv, h, finsetSumWavepacket_apply]
    rw [hL, hR]
    exact (Fintype.prod_sum fun i c => (g i c).amp (x.1 (π i))).symm
  · simp [fockProdAmp, fockSectorPermEquiv, h]

end FockWavepacketTransforms

section IntrinsicFockPoincareAndPCT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def symmFockTranslateEquiv (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ) :
    SymmFockHilbert ν η ≃ₗᵢ[ℂ] SymmFockHilbert ν η where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (symmFockMinkowskiTranslate m ν η a).toLinearMap
    (symmFockMinkowskiTranslate m ν η (-a)).toLinearMap
    (by
      apply LinearMap.ext
      intro x
      change (symmFockMinkowskiTranslate m ν η a).comp
        (symmFockMinkowskiTranslate m ν η (-a)) x = x
      rw [← symmFockMinkowskiTranslate_add, add_neg_cancel, symmFockMinkowskiTranslate_zero,
        ContinuousLinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro x
      change (symmFockMinkowskiTranslate m ν η (-a)).comp
        (symmFockMinkowskiTranslate m ν η a) x = x
      rw [← symmFockMinkowskiTranslate_add, neg_add_cancel, symmFockMinkowskiTranslate_zero,
        ContinuousLinearMap.id_apply])
  norm_map' x := norm_symmFockMinkowskiTranslate m ν η a x

@[simp]
lemma symmFockTranslateEquiv_apply (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ)
    (x : SymmFockHilbert ν η) :
    symmFockTranslateEquiv m ν η a x = symmFockMinkowskiTranslate m ν η a x := rfl

@[simp]
theorem symmFockTranslateEquiv_zero (m : ℝ) (ν : ℕ) (η : ℂ) :
    symmFockTranslateEquiv m ν η 0 = LinearIsometryEquiv.refl ℂ (SymmFockHilbert ν η) := by
  apply LinearIsometryEquiv.ext
  intro x
  change symmFockMinkowskiTranslate m ν η 0 x = x
  rw [symmFockMinkowskiTranslate_zero]
  rfl

theorem symmFockTranslateEquiv_add (m : ℝ) (ν : ℕ) (η : ℂ) (a b : Fin 4 → ℝ)
    (x : SymmFockHilbert ν η) :
    symmFockTranslateEquiv m ν η (a + b) x =
      symmFockTranslateEquiv m ν η a (symmFockTranslateEquiv m ν η b x) := by
  change symmFockMinkowskiTranslate m ν η (a + b) x =
    symmFockMinkowskiTranslate m ν η a (symmFockMinkowskiTranslate m ν η b x)
  rw [symmFockMinkowskiTranslate_add]
  rfl

@[simp]
lemma symmFockTranslateEquiv_symm (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ) :
    (symmFockTranslateEquiv m ν η a).symm = symmFockTranslateEquiv m ν η (-a) := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

@[simp]
theorem symmFockTranslateEquiv_vacuum (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ) :
    symmFockTranslateEquiv m ν η a (symmFockVacuum ν η) = symmFockVacuum ν η := by
  apply Subtype.ext
  rw [symmFockTranslateEquiv_apply, coe_symmFockMinkowskiTranslate, Lp.ext_iff]
  have h1 := fockMinkowskiTranslate_coeFn m ν a (fockVacuum ν)
  have hvac_coe : (fockVacuum ν : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      sectorToOmega ν 0 (fun _ => 1) :=
    liftSectorToFock_coeFn (ν := ν) (r := 0) measurable_const (memLp_const (1 : ℂ))
  filter_upwards [h1, hvac_coe] with z hz hzv
  change (fockMinkowskiTranslate m a (fockVacuum ν) : FockOmega ν → ℂ) z =
    (fockVacuum ν : FockOmega ν → ℂ) z
  rw [hz]
  rcases z with ⟨r, x⟩
  by_cases hr : r = 0
  · subst hr
    have hph : fockMinkowskiPhase a (fockTotalMomentum m ⟨0, x⟩) = 1 := by
      rw [fockTotalMomentum_zero]
      simp [fockMinkowskiPhase, minkowskiInner_explicit]
    rw [hph, one_mul]
  · have hvac0 : (fockVacuum ν : FockOmega ν → ℂ) ⟨r, x⟩ = 0 := by
      rw [hzv, sectorToOmega_sigmaMk_ne ν hr]
    rw [hvac0, mul_zero]

@[simp]
theorem symmFockTranslateEquiv_oneParticleVec {m : ℝ} (hm : 0 < m)
    (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ) (s : Fin ν) (f : SmoothWavepacket) :
    symmFockTranslateEquiv m ν η a (symmFockOneParticleVec ν η s f) =
      symmFockOneParticleVec ν η s (translateWavepacket m hm a f) := by
  apply Subtype.ext
  rw [symmFockTranslateEquiv_apply, coe_symmFockMinkowskiTranslate, Lp.ext_iff]
  have h1 := fockMinkowskiTranslate_coeFn m ν a (fockOneParticleVec ν s f)
  have h2 := liftSectorToFock_coeFn (measurable_fockOneParticleFun ν s f)
    (memLp_fockOneParticleFun ν s f)
  have h3 := liftSectorToFock_coeFn
    (measurable_fockOneParticleFun ν s (translateWavepacket m hm a f))
    (memLp_fockOneParticleFun ν s (translateWavepacket m hm a f))
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  change (fockMinkowskiTranslate m a (fockOneParticleVec ν s f) : FockOmega ν → ℂ) z =
    (fockOneParticleVec ν s (translateWavepacket m hm a f) : FockOmega ν → ℂ) z
  rw [hz1]
  unfold fockOneParticleVec
  rw [hz2, hz3]
  rcases z with ⟨r, x⟩
  by_cases hr : r = 1
  · subst hr
    simp only [sectorToOmega_sigmaMk_eq, fockOneParticleFun]
    have hmom : fockTotalMomentum m ⟨1, x⟩ = massShellVec m (x.1 0) := by
      simp [fockTotalMomentum]
    rw [hmom]
    split_ifs <;> simp [translateWavepacket_apply]
  · simp [sectorToOmega_sigmaMk_ne ν hr]

theorem symmFockTranslateEquiv_multiParticleVec {m : ℝ} (hm : 0 < m)
    (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1) (a : Fin 4 → ℝ)
    (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    symmFockTranslateEquiv m ν η a (symmFockMultiParticleVec ν η hη r s f) =
      symmFockMultiParticleVec ν η hη r s (fun i => translateWavepacket m hm a (f i)) :=
  symmFockMinkowskiTranslate_multiParticleVec hm ν hη a r s f

abbrev MultiParticleConfig (ν : ℕ) : Type :=
  Σ (r : ℕ), (Fin r → Fin ν) × (Fin r → SmoothWavepacket)

lemma dense_range_all_symmFockMultiParticleVec
    (ν : ℕ) {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η = 1 ∨ η = -1) :
    Dense (Submodule.span ℂ (Set.range (fun cfg : MultiParticleConfig ν =>
      symmFockMultiParticleVec ν η hη cfg.1 cfg.2.1 cfg.2.2)) :
      Set (SymmFockHilbert ν η)) := by
  have h_sub :
      (Set.range (fun cfg : DisjointWavepacketConfig ν m =>
        symmFockMultiParticleVec ν η hη cfg.1 cfg.2.1 cfg.2.2.1)) ⊆
      Set.range (fun cfg : MultiParticleConfig ν =>
        symmFockMultiParticleVec ν η hη cfg.1 cfg.2.1 cfg.2.2) := by
    rintro _ ⟨⟨r, s, f, _⟩, rfl⟩
    exact ⟨⟨r, s, f⟩, rfl⟩
  exact (dense_range_symmFockMultiParticleVec ν hm hη).mono (Submodule.span_mono h_sub)

def finsuppConjGen (α : Type*) : (α →₀ ℂ) →ₗ⋆[ℂ] (α →₀ ℂ) where
  toFun c := c.mapRange (starRingEnd ℂ) (map_zero _)
  map_add' c₁ c₂ := Finsupp.mapRange_add (map_add _) c₁ c₂
  map_smul' r c := by
    ext a
    simp

theorem exists_unique_antilinearCLM_of_inner_eq_of_dense
    {E F α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (x : α → E) (y : α → F)
    (hinner : ∀ a b : α, ⟪y a, y b⟫_ℂ = star ⟪x a, x b⟫_ℂ)
    (hdense : Dense (Submodule.span ℂ (Set.range x) : Set E)) :
    ∃! W : E →SL[starRingEnd ℂ] F, ∀ a : α, W (x a) = y a := by
  let e : (α →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ x
  let f : (α →₀ ℂ) →ₗ⋆[ℂ] F := (Finsupp.linearCombination ℂ y).comp (finsuppConjGen α)
  have hnorm_eq : ∀ c : α →₀ ℂ, ‖f c‖ = ‖e c‖ := by
    intro c
    have h_in : ⟪f c, f c⟫_ℂ = star ⟪e c, e c⟫_ℂ := by
      change ⟪Finsupp.linearCombination ℂ y (c.mapRange (starRingEnd ℂ) (map_zero _)),
          Finsupp.linearCombination ℂ y (c.mapRange (starRingEnd ℂ) (map_zero _))⟫_ℂ =
        star ⟪Finsupp.linearCombination ℂ x c, Finsupp.linearCombination ℂ x c⟫_ℂ
      have hsum_conj :
          (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) c).sum (fun a r => r • y a) =
            c.sum (fun a r => (starRingEnd ℂ r) • y a) := by
        refine Finsupp.sum_mapRange_index ?_
        intro a
        exact zero_smul ℂ (y a)
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, hsum_conj]
      simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        ← Complex.star_def, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hinner b a]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h_in,
      Complex.star_def, RCLike.conj_re]
  have h_norm_le : ∀ c : α →₀ ℂ, ‖f c‖ ≤ 1 * ‖e c‖ := fun c => by
    rw [one_mul, hnorm_eq c]
  have h_denseRange : DenseRange e := by
    rw [DenseRange]
    have h_range : Set.range e = (Submodule.span ℂ (Set.range x) : Set E) := by
      ext v
      change v ∈ LinearMap.range e ↔ v ∈ Submodule.span ℂ (Set.range x)
      rw [Finsupp.range_linearCombination]
    rw [h_range]
    exact hdense
  let W : E →SL[starRingEnd ℂ] F := f.extendOfNorm e
  have hW_eq : ∀ a : α, W (x a) = y a := fun a => by
    have he_a : e (Finsupp.single a (1 : ℂ)) = x a := by
      simp [e, Finsupp.linearCombination_single]
    have hf_a : f (Finsupp.single a (1 : ℂ)) = y a := by
      dsimp [f, finsuppConjGen]
      simp [Finsupp.linearCombination_single]
    rw [← he_a, LinearMap.extendOfNorm_eq h_denseRange ⟨1, h_norm_le⟩, hf_a]
  refine ⟨W, hW_eq, fun W' hW' => ?_⟩
  have hcomp : W'.toLinearMap.comp e = f := by
    apply Finsupp.lhom_ext
    intro a c
    have he_s : e (Finsupp.single a c) = c • x a := by
      simp [e, Finsupp.linearCombination_single]
    have hf_s : f (Finsupp.single a c) = (starRingEnd ℂ c) • y a := by
      simp [f, finsuppConjGen, Finsupp.mapRange_single, Finsupp.linearCombination_single]
    change W' (e (Finsupp.single a c)) = f (Finsupp.single a c)
    rw [he_s, hf_s, map_smulₛₗ, hW' a]
  exact (LinearMap.extendOfNorm_unique h_denseRange 1 h_norm_le W' hcomp).symm

lemma inner_antilinearCLM_of_dense
    {E F α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (W : E →SL[starRingEnd ℂ] F) (x : α → E)
    (hinner : ∀ a b : α, ⟪W (x a), W (x b)⟫_ℂ = star ⟪x a, x b⟫_ℂ)
    (hdense : Dense (Submodule.span ℂ (Set.range x) : Set E)) (u v : E) :
    ⟪W u, W v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range x)
  have h_span_left : ∀ a : α, ∀ u₀ ∈ S, ⟪W u₀, W (x a)⟫_ℂ = star ⟪u₀, x a⟫_ℂ := by
    intro a u₀ hu₀
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu₀
    · rintro _ ⟨b, rfl⟩
      exact hinner b a
    · simp
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [map_add, inner_add_left, inner_add_left, star_add, hu₁, hu₂]
    · intro c u₁ _ hu₁
      rw [map_smulₛₗ, inner_smul_left, inner_smul_left, RingHomCompTriple.comp_apply,
        RingHom.id_apply, star_mul', ← Complex.star_def, star_star, hu₁]
  have h_all_left : ∀ a : α, ∀ u₀ : E, ⟪W u₀, W (x a)⟫_ℂ = star ⟪u₀, x a⟫_ℂ := by
    intro a u₀
    have hc1 : Continuous (fun z : E => ⟪W z, W (x a)⟫_ℂ) :=
      Continuous.inner W.continuous continuous_const
    have hc2 : Continuous (fun z : E => star ⟪z, x a⟫_ℂ) :=
      continuous_star.comp (Continuous.inner continuous_id continuous_const)
    exact hdense.induction (h_span_left a) (isClosed_eq hc1 hc2) u₀
  have h_span_right : ∀ v₀ ∈ S, ⟪W u, W v₀⟫_ℂ = star ⟪u, v₀⟫_ℂ := by
    intro v₀ hv₀
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv₀
    · rintro _ ⟨a, rfl⟩
      exact h_all_left a u
    · simp
    · intro v₁ v₂ _ _ hv₁ hv₂
      rw [map_add, inner_add_right, inner_add_right, star_add, hv₁, hv₂]
    · intro c v₁ _ hv₁
      rw [map_smulₛₗ, inner_smul_right, inner_smul_right, star_mul', ← Complex.star_def, hv₁]
  have hc1 : Continuous (fun z : E => ⟪W u, W z⟫_ℂ) :=
    Continuous.inner continuous_const W.continuous
  have hc2 : Continuous (fun z : E => star ⟪u, z⟫_ℂ) :=
    continuous_star.comp (Continuous.inner continuous_const continuous_id)
  exact hdense.induction h_span_right (isClosed_eq hc1 hc2) v

def symmFockLorentzTarget
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    SymmFockHilbert L.mode.ν η :=
  ∑ s' : Fin r → Fin L.mode.ν,
    symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'
      (fun i => lorentzModeWavepacket L A (s' i) (s i) (f i))

lemma inner_symmFockLorentzTarget_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (r₁ r₂ : ℕ) (s₁ : Fin r₁ → Fin L.mode.ν) (f₁ : Fin r₁ → SmoothWavepacket)
    (s₂ : Fin r₂ → Fin L.mode.ν) (f₂ : Fin r₂ → SmoothWavepacket) :
    ⟪symmFockLorentzTarget L A r₁ s₁ f₁, symmFockLorentzTarget L A r₂ s₂ f₂⟫_ℂ =
      ⟪symmFockMultiParticleVec L.mode.ν η L.mode.hη r₁ s₁ f₁,
        symmFockMultiParticleVec L.mode.ν η L.mode.hη r₂ s₂ f₂⟫_ℂ := by
  by_cases hr : r₁ = r₂
  · subst hr
    unfold symmFockLorentzTarget
    rw [sum_inner, Finset.sum_congr rfl fun s'₁ _ => inner_sum _ _ _]
    simp_rw [inner_symmFockMultiParticleVec_eq]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun s'₁ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_congr rfl fun s'₁ _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have h_perm :
        (∑ s'₁ : Fin r₁ → Fin L.mode.ν, ∑ s'₂ : Fin r₁ → Fin L.mode.ν,
          ∏ i : Fin r₁,
            ⟪fockOneParticleVec L.mode.ν (s'₁ i) (lorentzModeWavepacket L A (s'₁ i) (s₁ i) (f₁ i)),
              fockOneParticleVec L.mode.ν (s'₂ (σ.symm i))
                (lorentzModeWavepacket L A (s'₂ (σ.symm i)) (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ) =
        ∑ s'₁ : Fin r₁ → Fin L.mode.ν, ∑ s'₂ : Fin r₁ → Fin L.mode.ν,
          ∏ i : Fin r₁,
            ⟪fockOneParticleVec L.mode.ν (s'₁ i) (lorentzModeWavepacket L A (s'₁ i) (s₁ i) (f₁ i)),
              fockOneParticleVec L.mode.ν (s'₂ i)
                (lorentzModeWavepacket L A (s'₂ i) (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ := by
      refine Finset.sum_congr rfl fun s'₁ _ => ?_
      let τ : (Fin r₁ → Fin L.mode.ν) ≃ (Fin r₁ → Fin L.mode.ν) :=
        { toFun := fun s' => s' ∘ σ
          invFun := fun s' => s' ∘ σ.symm
          left_inv := fun s' => by ext i; simp
          right_inv := fun s' => by ext i; simp }
      rw [← τ.sum_comp]
      refine Finset.sum_congr rfl fun s'₂ _ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [τ]
      simp
    rw [h_perm]
    rw [Finset.sum_congr rfl fun s'₁ _ => (Fintype.prod_sum fun (i : Fin r₁) (b₂ : Fin L.mode.ν) =>
      ⟪fockOneParticleVec L.mode.ν (s'₁ i) (lorentzModeWavepacket L A (s'₁ i) (s₁ i) (f₁ i)),
        fockOneParticleVec L.mode.ν b₂
          (lorentzModeWavepacket L A b₂ (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ).symm]
    rw [(Fintype.prod_sum fun (i : Fin r₁) (b₁ : Fin L.mode.ν) =>
      ∑ b₂ : Fin L.mode.ν,
        ⟪fockOneParticleVec L.mode.ν b₁ (lorentzModeWavepacket L A b₁ (s₁ i) (f₁ i)),
          fockOneParticleVec L.mode.ν b₂
            (lorentzModeWavepacket L A b₂ (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp_rw [← inner_sum]
    rw [← sum_inner]
    exact inner_sum_fockOneParticleVec_lorentz L A (s₁ i) (s₂ (σ.symm i)) (f₁ i) (f₂ (σ.symm i))
  · unfold symmFockLorentzTarget
    rw [sum_inner]
    refine Eq.trans (Finset.sum_eq_zero fun s'₁ _ => ?_)
      (inner_symmFockMultiParticleVec_ne L.mode.ν L.mode.hη hr s₁ f₁ s₂ f₂).symm
    rw [inner_sum]
    refine Finset.sum_eq_zero fun s'₂ _ => ?_
    exact inner_symmFockMultiParticleVec_ne L.mode.ν L.mode.hη hr _ _ _ _

def symmFockLorentzIsometry
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) :
    SymmFockHilbert L.mode.ν η →ₗᵢ[ℂ] SymmFockHilbert L.mode.ν η :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockMultiParticleVec L.mode.ν η L.mode.hη cfg.1 cfg.2.1 cfg.2.2)
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockLorentzTarget L A cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨r₁, s₁, f₁⟩ ⟨r₂, s₂, f₂⟩ => inner_symmFockLorentzTarget_eq L A r₁ r₂ s₁ f₁ s₂ f₂)
    (dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη)).choose

theorem symmFockLorentzIsometry_multiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    symmFockLorentzIsometry L A (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
      ∑ s' : Fin r → Fin L.mode.ν,
        symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'
          (fun i => lorentzModeWavepacket L A (s' i) (s i) (f i)) :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockMultiParticleVec L.mode.ν η L.mode.hη cfg.1 cfg.2.1 cfg.2.2)
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockLorentzTarget L A cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨r₁, s₁, f₁⟩ ⟨r₂, s₂, f₂⟩ => inner_symmFockLorentzTarget_eq L A r₁ r₂ s₁ f₁ s₂ f₂)
    (dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη)).choose_spec.1 ⟨r, s, f⟩

theorem symmFockLorentzIsometry_ext
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (U₁ U₂ : SymmFockHilbert L.mode.ν η →L[ℂ] SymmFockHilbert L.mode.ν η)
    (h_eq : ∀ (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket),
      U₁ (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
        U₂ (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)) :
    U₁ = U₂ := by
  apply ContinuousLinearMap.ext
  intro x
  have hdense := dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη
  refine hdense.induction ?_ (isClosed_eq U₁.continuous U₂.continuous) x
  intro y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨r, s, f⟩, rfl⟩
    exact h_eq r s f
  · simp
  · intro u v _ _ hu hv
    rw [map_add, map_add, hu, hv]
  · intro c u _ hu
    rw [map_smul, map_smul, hu]

@[simp]
theorem symmFockLorentzIsometry_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) :
    symmFockLorentzIsometry L A (symmFockVacuum L.mode.ν η) = symmFockVacuum L.mode.ν η := by
  rw [← symmFockMultiParticleVec_zero L.mode.ν L.mode.hη Fin.elim0 Fin.elim0,
    symmFockLorentzIsometry_multiParticleVec]
  rw [Fintype.sum_eq_single Fin.elim0 fun s' hne => False.elim (hne (Subsingleton.elim _ _))]
  exact congrArg (symmFockMultiParticleVec L.mode.ν η L.mode.hη 0 Fin.elim0)
    (Subsingleton.elim _ Fin.elim0)

theorem symmFockLorentzIsometry_oneParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s : Fin L.mode.ν) (f : SmoothWavepacket) :
    symmFockLorentzIsometry L A (symmFockOneParticleVec L.mode.ν η s f) =
      ∑ s' : Fin L.mode.ν,
        symmFockOneParticleVec L.mode.ν η s' (lorentzModeWavepacket L A s' s f) := by
  rw [← symmFockMultiParticleVec_one L.mode.ν L.mode.hη (fun _ => s) (fun _ => f),
    symmFockLorentzIsometry_multiParticleVec]
  rw [← (Equiv.funUnique (Fin 1) (Fin L.mode.ν)).symm.sum_comp]
  refine Finset.sum_congr rfl fun s' _ => ?_
  exact symmFockMultiParticleVec_one L.mode.ν L.mode.hη _ _

theorem symmFockLorentzIsometry_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) :
    symmFockLorentzIsometry L 1 = LinearIsometry.id := by
  have hclm : (symmFockLorentzIsometry L 1).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (SymmFockHilbert L.mode.ν η) := by
    refine symmFockLorentzIsometry_ext L _ _ fun r s f => ?_
    rw [ContinuousLinearMap.id_apply]
    change symmFockLorentzIsometry L 1 (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) = _
    rw [symmFockLorentzIsometry_multiParticleVec]
    rw [Finset.sum_eq_single s]
    · congr 1
      ext i
      rw [lorentzModeWavepacket_one, ite_eq_left rfl]
    · intro s' _ hne
      have hex : ∃ i₀ : Fin r, s' i₀ ≠ s i₀ := by
        by_contra h_all
        push Not at h_all
        exact hne (funext h_all)
      rcases hex with ⟨i₀, hi₀⟩
      refine symmFockMultiParticleVec_eq_zero_of_zero_slot L.mode.ν L.mode.hη r s' _ (i₀ := i₀) ?_
      rw [lorentzModeWavepacket_one, ite_eq_right hi₀]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s))
  refine DFunLike.ext _ _ fun x => ?_
  exact congrFun (congrArg DFunLike.coe hclm) x

theorem symmFockLorentzIsometry_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A B : SL2C) :
    symmFockLorentzIsometry L (A * B) =
      (symmFockLorentzIsometry L A).comp (symmFockLorentzIsometry L B) := by
  have hclm : (symmFockLorentzIsometry L (A * B)).toContinuousLinearMap =
      ((symmFockLorentzIsometry L A).comp (symmFockLorentzIsometry L B)).toContinuousLinearMap := by
    refine symmFockLorentzIsometry_ext L _ _ fun r s f => ?_
    change symmFockLorentzIsometry L (A * B)
        (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
      symmFockLorentzIsometry L A
        (symmFockLorentzIsometry L B (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f))
    rw [symmFockLorentzIsometry_multiParticleVec, symmFockLorentzIsometry_multiParticleVec, map_sum]
    simp_rw [symmFockLorentzIsometry_multiParticleVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s'' _ => ?_
    refine (congrArg (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'')
      (funext fun i =>
        (finsetSum_lorentzModeWavepacket_comp L A B (s'' i) (s i) (f i)).symm)).trans ?_
    exact (symmFockMultiParticleVec_finsetSum_pi L.mode.ν L.mode.hη r s'' (fun i b =>
      lorentzModeWavepacket L A (s'' i) b (lorentzModeWavepacket L B b (s i) (f i)))).symm
  refine DFunLike.ext _ _ fun x => ?_
  exact congrFun (congrArg DFunLike.coe hclm) x

theorem symmFockLorentzIsometry_neg_one_multiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    symmFockLorentzIsometry L (-1) (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
      (η ^ r) • symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f := by
  rw [symmFockLorentzIsometry_multiParticleVec, Finset.sum_eq_single s]
  · have h_eq' : symmFockMultiParticleVec L.mode.ν η L.mode.hη r s
        (fun i => lorentzModeWavepacket L (-1) (s i) (s i) (f i)) =
      symmFockMultiParticleVec L.mode.ν η L.mode.hη r s (fun i => smulWavepacket η (f i)) := by
      congr 1
      ext i
      rw [lorentzModeWavepacket_neg_one L hε, ite_eq_left rfl]
    rw [h_eq', symmFockMultiParticleVec_smul_all]
  · intro s' _ hne
    have hex : ∃ i₀ : Fin r, s' i₀ ≠ s i₀ := by
      by_contra h_all
      push Not at h_all
      exact hne (funext h_all)
    rcases hex with ⟨i₀, hi₀⟩
    refine symmFockMultiParticleVec_eq_zero_of_zero_slot L.mode.ν L.mode.hη r s' _ (i₀ := i₀) ?_
    rw [lorentzModeWavepacket_neg_one L hε, ite_eq_right hi₀]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ s))

theorem symmFockLorentzIsometry_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (a : Fin 4 → ℝ)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockLorentzIsometry L A (symmFockTranslateEquiv m L.mode.ν η a x) =
      symmFockTranslateEquiv m L.mode.ν η ((lorentzOfSL2C A).mulVec a)
        (symmFockLorentzIsometry L A x) := by
  have hclm :
      (symmFockLorentzIsometry L A).toContinuousLinearMap.comp
          (symmFockTranslateEquiv m L.mode.ν η a).toLinearIsometry.toContinuousLinearMap =
        (symmFockTranslateEquiv m L.mode.ν η
            ((lorentzOfSL2C A).mulVec a)).toLinearIsometry.toContinuousLinearMap.comp
          (symmFockLorentzIsometry L A).toContinuousLinearMap := by
    refine symmFockLorentzIsometry_ext L _ _ fun r s f => ?_
    change symmFockLorentzIsometry L A
        (symmFockTranslateEquiv m L.mode.ν η a
          (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)) =
      symmFockTranslateEquiv m L.mode.ν η ((lorentzOfSL2C A).mulVec a)
        (symmFockLorentzIsometry L A (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f))
    rw [symmFockTranslateEquiv_multiParticleVec L.hm, symmFockLorentzIsometry_multiParticleVec,
      symmFockLorentzIsometry_multiParticleVec, map_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [symmFockTranslateEquiv_multiParticleVec L.hm]
    exact congrArg (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s') (funext fun i =>
      lorentzModeWavepacket_translateWavepacket L A a (s' i) (s i) (f i))
  exact congrFun (congrArg DFunLike.coe hclm) x

def symmFockLorentzEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) :
    SymmFockHilbert L.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert L.mode.ν η where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (symmFockLorentzIsometry L A).toLinearMap
    (symmFockLorentzIsometry L A⁻¹).toLinearMap
    (by
      apply LinearMap.ext
      intro x
      change ((symmFockLorentzIsometry L A).comp (symmFockLorentzIsometry L A⁻¹)) x = x
      rw [← symmFockLorentzIsometry_mul, mul_inv_cancel, symmFockLorentzIsometry_one]
      rfl)
    (by
      apply LinearMap.ext
      intro x
      change ((symmFockLorentzIsometry L A⁻¹).comp (symmFockLorentzIsometry L A)) x = x
      rw [← symmFockLorentzIsometry_mul, inv_mul_cancel, symmFockLorentzIsometry_one]
      rfl)
  norm_map' x := (symmFockLorentzIsometry L A).norm_map x

@[simp]
lemma symmFockLorentzEquiv_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockLorentzEquiv L A x = symmFockLorentzIsometry L A x := rfl

@[simp]
lemma symmFockLorentzEquiv_symm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) :
    (symmFockLorentzEquiv L A).symm = symmFockLorentzEquiv L A⁻¹ := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

@[simp]
theorem symmFockLorentzEquiv_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) :
    symmFockLorentzEquiv L 1 = LinearIsometryEquiv.refl ℂ (SymmFockHilbert L.mode.ν η) := by
  apply LinearIsometryEquiv.ext
  intro x
  change symmFockLorentzIsometry L 1 x = x
  rw [symmFockLorentzIsometry_one]
  rfl

theorem symmFockLorentzEquiv_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A B : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockLorentzEquiv L (A * B) x =
      symmFockLorentzEquiv L A (symmFockLorentzEquiv L B x) := by
  change symmFockLorentzIsometry L (A * B) x =
    symmFockLorentzIsometry L A (symmFockLorentzIsometry L B x)
  rw [symmFockLorentzIsometry_mul]
  rfl

@[simp]
theorem symmFockLorentzEquiv_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) :
    symmFockLorentzEquiv L A (symmFockVacuum L.mode.ν η) = symmFockVacuum L.mode.ν η :=
  symmFockLorentzIsometry_vacuum L A

theorem symmFockLorentzEquiv_oneParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (s : Fin L.mode.ν) (f : SmoothWavepacket) :
    symmFockLorentzEquiv L A (symmFockOneParticleVec L.mode.ν η s f) =
      ∑ s' : Fin L.mode.ν,
        symmFockOneParticleVec L.mode.ν η s' (lorentzModeWavepacket L A s' s f) :=
  symmFockLorentzIsometry_oneParticleVec L A s f

theorem symmFockLorentzEquiv_multiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    symmFockLorentzEquiv L A (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
      ∑ s' : Fin r → Fin L.mode.ν,
        symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'
          (fun i => lorentzModeWavepacket L A (s' i) (s i) (f i)) :=
  symmFockLorentzIsometry_multiParticleVec L A r s f

theorem symmFockLorentzEquiv_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (A : SL2C) (a : Fin 4 → ℝ)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockLorentzEquiv L A (symmFockTranslateEquiv m L.mode.ν η a x) =
      symmFockTranslateEquiv m L.mode.ν η ((lorentzOfSL2C A).mulVec a)
        (symmFockLorentzEquiv L A x) :=
  symmFockLorentzIsometry_translate L A a x

def symmFockPoincareEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (a : Fin 4 → ℝ) (A : SL2C) :
    SymmFockHilbert L.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert L.mode.ν η :=
  (symmFockLorentzEquiv L A).trans (symmFockTranslateEquiv m L.mode.ν η a)

@[simp]
lemma symmFockPoincareEquiv_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (a : Fin 4 → ℝ) (A : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPoincareEquiv L a A x =
      symmFockTranslateEquiv m L.mode.ν η a (symmFockLorentzEquiv L A x) := rfl

@[simp]
theorem symmFockPoincareEquiv_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) :
    symmFockPoincareEquiv L 0 1 = LinearIsometryEquiv.refl ℂ (SymmFockHilbert L.mode.ν η) := by
  apply LinearIsometryEquiv.ext
  intro x
  simp only [symmFockPoincareEquiv_apply, symmFockLorentzEquiv_one,
    symmFockTranslateEquiv_zero]
  rfl

@[simp]
theorem symmFockPoincareEquiv_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (a : Fin 4 → ℝ) (A : SL2C) :
    symmFockPoincareEquiv L a A (symmFockVacuum L.mode.ν η) = symmFockVacuum L.mode.ν η := by
  simp only [symmFockPoincareEquiv_apply, symmFockLorentzEquiv_vacuum,
    symmFockTranslateEquiv_vacuum]

theorem symmFockPoincareEquiv_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (a₁ a₂ : Fin 4 → ℝ) (A₁ A₂ : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPoincareEquiv L a₁ A₁ (symmFockPoincareEquiv L a₂ A₂ x) =
      symmFockPoincareEquiv L (a₁ + (lorentzOfSL2C A₁).mulVec a₂) (A₁ * A₂) x := by
  simp only [symmFockPoincareEquiv_apply]
  rw [symmFockLorentzEquiv_translate, symmFockLorentzEquiv_mul, ← symmFockTranslateEquiv_add]

def symmFockPCTTarget
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    SymmFockHilbert L.mode.ν η :=
  (η ^ (r * (r - 1) / 2)) •
    ∑ s' : Fin r → Fin L.mode.ν,
      symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'
        (fun i => pctModeWavepacket L (s' i) (s i) (f i))

lemma inner_symmFockPCTTarget_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell)
    (r₁ r₂ : ℕ) (s₁ : Fin r₁ → Fin L.mode.ν) (f₁ : Fin r₁ → SmoothWavepacket)
    (s₂ : Fin r₂ → Fin L.mode.ν) (f₂ : Fin r₂ → SmoothWavepacket) :
    ⟪symmFockPCTTarget L r₁ s₁ f₁, symmFockPCTTarget L r₂ s₂ f₂⟫_ℂ =
      star ⟪symmFockMultiParticleVec L.mode.ν η L.mode.hη r₁ s₁ f₁,
        symmFockMultiParticleVec L.mode.ν η L.mode.hη r₂ s₂ f₂⟫_ℂ := by
  by_cases hr : r₁ = r₂
  · subst hr
    unfold symmFockPCTTarget
    rw [inner_smul_left, inner_smul_right, ← Complex.star_def]
    have hη_sq : star (η ^ (r₁ * (r₁ - 1) / 2)) * (η ^ (r₁ * (r₁ - 1) / 2)) = 1 := by
      rcases L.mode.hη with h1 | h1 <;> rw [h1]
      · simp
      · simp only [star_pow, star_neg, star_one]
        rw [← pow_add, ← two_mul]
        exact Even.neg_one_pow (even_two_mul _)
    rw [← mul_assoc, hη_sq, one_mul, sum_inner,
      Finset.sum_congr rfl fun s'₁ _ => inner_sum _ _ _]
    simp_rw [inner_symmFockMultiParticleVec_eq]
    rw [star_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun s'₁ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hη_perm : star (η ^ permInversions σ) = η ^ permInversions σ := by
      rcases L.mode.hη with h1 | h1 <;> rw [h1] <;> simp
    rw [star_mul', hη_perm]
    rw [Finset.sum_congr rfl fun s'₁ _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have h_perm :
        (∑ s'₁ : Fin r₁ → Fin L.mode.ν, ∑ s'₂ : Fin r₁ → Fin L.mode.ν,
          ∏ i : Fin r₁,
            ⟪fockOneParticleVec L.mode.ν (s'₁ i) (pctModeWavepacket L (s'₁ i) (s₁ i) (f₁ i)),
              fockOneParticleVec L.mode.ν (s'₂ (σ.symm i))
                (pctModeWavepacket L (s'₂ (σ.symm i)) (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ) =
        ∑ s'₁ : Fin r₁ → Fin L.mode.ν, ∑ s'₂ : Fin r₁ → Fin L.mode.ν,
          ∏ i : Fin r₁,
            ⟪fockOneParticleVec L.mode.ν (s'₁ i) (pctModeWavepacket L (s'₁ i) (s₁ i) (f₁ i)),
              fockOneParticleVec L.mode.ν (s'₂ i)
                (pctModeWavepacket L (s'₂ i) (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ := by
      refine Finset.sum_congr rfl fun s'₁ _ => ?_
      let τ : (Fin r₁ → Fin L.mode.ν) ≃ (Fin r₁ → Fin L.mode.ν) :=
        { toFun := fun s' => s' ∘ σ
          invFun := fun s' => s' ∘ σ.symm
          left_inv := fun s' => by ext i; simp
          right_inv := fun s' => by ext i; simp }
      rw [← τ.sum_comp]
      refine Finset.sum_congr rfl fun s'₂ _ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [τ]
      simp
    rw [h_perm]
    rw [Finset.sum_congr rfl fun s'₁ _ => (Fintype.prod_sum fun (i : Fin r₁) (b₂ : Fin L.mode.ν) =>
      ⟪fockOneParticleVec L.mode.ν (s'₁ i) (pctModeWavepacket L (s'₁ i) (s₁ i) (f₁ i)),
        fockOneParticleVec L.mode.ν b₂
          (pctModeWavepacket L b₂ (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ).symm]
    rw [(Fintype.prod_sum fun (i : Fin r₁) (b₁ : Fin L.mode.ν) =>
      ∑ b₂ : Fin L.mode.ν,
        ⟪fockOneParticleVec L.mode.ν b₁ (pctModeWavepacket L b₁ (s₁ i) (f₁ i)),
          fockOneParticleVec L.mode.ν b₂
            (pctModeWavepacket L b₂ (s₂ (σ.symm i)) (f₂ (σ.symm i)))⟫_ℂ).symm]
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp_rw [← inner_sum]
    rw [← sum_inner]
    exact inner_sum_fockOneParticleVec_pct L hε hC_pct (s₁ i) (s₂ (σ.symm i))
      (f₁ i) (f₂ (σ.symm i))
  · unfold symmFockPCTTarget
    rw [inner_smul_left, inner_smul_right, sum_inner]
    have h0 :
        (∑ x : Fin r₁ → Fin L.mode.ν,
          ⟪symmFockMultiParticleVec L.mode.ν η L.mode.hη r₁ x
              (fun i => pctModeWavepacket L (x i) (s₁ i) (f₁ i)),
            ∑ x_1 : Fin r₂ → Fin L.mode.ν,
              symmFockMultiParticleVec L.mode.ν η L.mode.hη r₂ x_1
                (fun i => pctModeWavepacket L (x_1 i) (s₂ i) (f₂ i))⟫_ℂ) = 0 := by
      refine Finset.sum_eq_zero fun s'₁ _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun s'₂ _ => ?_
      exact inner_symmFockMultiParticleVec_ne L.mode.ν L.mode.hη hr _ _ _ _
    rw [h0, mul_zero, mul_zero,
      inner_symmFockMultiParticleVec_ne L.mode.ν L.mode.hη hr s₁ f₁ s₂ f₂, star_zero]

def symmFockPCTCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) :
    SymmFockHilbert L.mode.ν η →SL[starRingEnd ℂ] SymmFockHilbert L.mode.ν η :=
  (exists_unique_antilinearCLM_of_inner_eq_of_dense
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockMultiParticleVec L.mode.ν η L.mode.hη cfg.1 cfg.2.1 cfg.2.2)
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockPCTTarget L cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨r₁, s₁, f₁⟩ ⟨r₂, s₂, f₂⟩ =>
      inner_symmFockPCTTarget_eq L hε hC_pct r₁ r₂ s₁ f₁ s₂ f₂)
    (dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη)).choose

theorem symmFockPCTCLM_multiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    symmFockPCTCLM L hε hC_pct (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
      (η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin L.mode.ν,
          symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'
            (fun i => pctModeWavepacket L (s' i) (s i) (f i)) :=
  (exists_unique_antilinearCLM_of_inner_eq_of_dense
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockMultiParticleVec L.mode.ν η L.mode.hη cfg.1 cfg.2.1 cfg.2.2)
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockPCTTarget L cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨r₁, s₁, f₁⟩ ⟨r₂, s₂, f₂⟩ =>
      inner_symmFockPCTTarget_eq L hε hC_pct r₁ r₂ s₁ f₁ s₂ f₂)
    (dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη)).choose_spec.1 ⟨r, s, f⟩

theorem symmFockPCTCLM_ext
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell)
    (T₁ T₂ : SymmFockHilbert L.mode.ν η →SL[starRingEnd ℂ] SymmFockHilbert L.mode.ν η)
    (h_eq : ∀ (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket),
      T₁ (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
        T₂ (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)) :
    T₁ = T₂ := by
  apply ContinuousLinearMap.ext
  intro x
  have hdense := dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη
  refine hdense.induction ?_ (isClosed_eq T₁.continuous T₂.continuous) x
  intro y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨r, s, f⟩, rfl⟩
    exact h_eq r s f
  · simp
  · intro u v _ _ hu hv
    rw [map_add, map_add, hu, hv]
  · intro c u _ hu
    rw [map_smulₛₗ, map_smulₛₗ, hu]

theorem inner_symmFockPCTCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (x y : SymmFockHilbert L.mode.ν η) :
    ⟪symmFockPCTCLM L hε hC_pct x, symmFockPCTCLM L hε hC_pct y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  refine inner_antilinearCLM_of_dense (symmFockPCTCLM L hε hC_pct)
    (fun cfg : MultiParticleConfig L.mode.ν =>
      symmFockMultiParticleVec L.mode.ν η L.mode.hη cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨r₁, s₁, f₁⟩ ⟨r₂, s₂, f₂⟩ => by
      rw [symmFockPCTCLM_multiParticleVec, symmFockPCTCLM_multiParticleVec]
      exact inner_symmFockPCTTarget_eq L hε hC_pct r₁ r₂ s₁ f₁ s₂ f₂)
    (dense_range_all_symmFockMultiParticleVec L.mode.ν L.hm L.mode.hη) x y

@[simp]
theorem norm_symmFockPCTCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (x : SymmFockHilbert L.mode.ν η) :
    ‖symmFockPCTCLM L hε hC_pct x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    inner_symmFockPCTCLM L hε hC_pct x x, Complex.star_def, RCLike.conj_re]

@[simp]
theorem symmFockPCTCLM_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) :
    symmFockPCTCLM L hε hC_pct (symmFockVacuum L.mode.ν η) = symmFockVacuum L.mode.ν η := by
  rw [← symmFockMultiParticleVec_zero L.mode.ν L.mode.hη Fin.elim0 Fin.elim0,
    symmFockPCTCLM_multiParticleVec]
  rw [Fintype.sum_eq_single Fin.elim0 fun s' hne => False.elim (hne (Subsingleton.elim _ _))]
  simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul]
  exact congrArg (symmFockMultiParticleVec L.mode.ν η L.mode.hη 0 Fin.elim0)
    (Subsingleton.elim _ Fin.elim0)

theorem symmFockPCTCLM_oneParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell)
    (s : Fin L.mode.ν) (f : SmoothWavepacket) :
    symmFockPCTCLM L hε hC_pct (symmFockOneParticleVec L.mode.ν η s f) =
      ∑ s' : Fin L.mode.ν,
        symmFockOneParticleVec L.mode.ν η s' (pctModeWavepacket L s' s f) := by
  rw [← symmFockMultiParticleVec_one L.mode.ν L.mode.hη (fun _ => s) (fun _ => f),
    symmFockPCTCLM_multiParticleVec]
  simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul]
  rw [← (Equiv.funUnique (Fin 1) (Fin L.mode.ν)).symm.sum_comp]
  refine Finset.sum_congr rfl fun s' _ => ?_
  exact symmFockMultiParticleVec_one L.mode.ν L.mode.hη _ _

theorem symmFockPCTCLM_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTCLM L hε hC_pct (symmFockPCTCLM L hε hC_pct x) =
      symmFockLorentzEquiv L (-1) x := by
  have hclm :
      ((symmFockPCTCLM L hε hC_pct).comp (symmFockPCTCLM L hε hC_pct)).comp
          (ContinuousLinearMap.id ℂ _) =
        (symmFockLorentzIsometry L (-1)).toContinuousLinearMap := by
    refine symmFockLorentzIsometry_ext L _ _ fun r s f => ?_
    change symmFockPCTCLM L hε hC_pct
        (symmFockPCTCLM L hε hC_pct (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)) =
      symmFockLorentzIsometry L (-1) (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)
    rw [symmFockPCTCLM_multiParticleVec, map_smulₛₗ, ← Complex.star_def, map_sum]
    simp_rw [symmFockPCTCLM_multiParticleVec]
    rw [← Finset.smul_sum, smul_smul]
    have hη_sq : star (η ^ (r * (r - 1) / 2)) * (η ^ (r * (r - 1) / 2)) = 1 := by
      rcases L.mode.hη with h1 | h1 <;> rw [h1]
      · simp
      · simp only [star_pow, star_neg, star_one]
        rw [← pow_add, ← two_mul]
        exact Even.neg_one_pow (even_two_mul _)
    rw [hη_sq, one_smul, Finset.sum_comm]
    have h_eq' :
        (∑ s'' : Fin r → Fin L.mode.ν, ∑ x : Fin r → Fin L.mode.ν,
          symmFockMultiParticleVec L.mode.ν η L.mode.hη r s''
            (fun i =>
              pctModeWavepacket L (s'' i) (x i) (pctModeWavepacket L (x i) (s i) (f i)))) =
        ∑ s'' : Fin r → Fin L.mode.ν,
          symmFockMultiParticleVec L.mode.ν η L.mode.hη r s''
            (fun i => if s'' i = s i then smulWavepacket η (f i) else zeroWavepacket) := by
      refine Finset.sum_congr rfl fun s'' _ => ?_
      rw [symmFockMultiParticleVec_finsetSum_pi (g := fun i b =>
        pctModeWavepacket L (s'' i) b (pctModeWavepacket L b (s i) (f i)))]
      congr 1
      ext i
      exact finsetSum_pctModeWavepacket_comp L hε hC_pct (s'' i) (s i) (f i)
    rw [h_eq', Finset.sum_eq_single s]
    · have h_pos :
          (fun i => if s i = s i then smulWavepacket η (f i) else zeroWavepacket) =
          fun i => smulWavepacket η (f i) := by
        ext i
        rw [ite_eq_left rfl]
      rw [h_pos, symmFockMultiParticleVec_smul_all,
        symmFockLorentzIsometry_neg_one_multiParticleVec L hε]
    · intro s'' _ hne
      have hex : ∃ i₀ : Fin r, s'' i₀ ≠ s i₀ := by
        by_contra h_all
        push Not at h_all
        exact hne (funext h_all)
      rcases hex with ⟨i₀, hi₀⟩
      refine symmFockMultiParticleVec_eq_zero_of_zero_slot L.mode.ν L.mode.hη r s'' _
        (i₀ := i₀) ?_
      rw [ite_eq_right hi₀]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s))
  exact congrFun (congrArg DFunLike.coe hclm) x

theorem symmFockPCTCLM_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (a : Fin 4 → ℝ)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTCLM L hε hC_pct (symmFockTranslateEquiv m L.mode.ν η a x) =
      symmFockTranslateEquiv m L.mode.ν η (-a) (symmFockPCTCLM L hε hC_pct x) := by
  have hclm :
      (symmFockPCTCLM L hε hC_pct).comp
          (symmFockTranslateEquiv m L.mode.ν η a).toLinearIsometry.toContinuousLinearMap =
        (symmFockTranslateEquiv m L.mode.ν η (-a)).toLinearIsometry.toContinuousLinearMap.comp
          (symmFockPCTCLM L hε hC_pct) := by
    refine symmFockPCTCLM_ext L _ _ fun r s f => ?_
    change symmFockPCTCLM L hε hC_pct
        (symmFockTranslateEquiv m L.mode.ν η a
          (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)) =
      symmFockTranslateEquiv m L.mode.ν η (-a)
        (symmFockPCTCLM L hε hC_pct (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f))
    rw [symmFockTranslateEquiv_multiParticleVec L.hm, symmFockPCTCLM_multiParticleVec,
      symmFockPCTCLM_multiParticleVec, map_smul, map_sum]
    refine congrArg ((η ^ (r * (r - 1) / 2)) • ·) ?_
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [symmFockTranslateEquiv_multiParticleVec L.hm]
    exact congrArg (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s') (funext fun i =>
      pctModeWavepacket_translateWavepacket L a (s' i) (s i) (f i))
  exact congrFun (congrArg DFunLike.coe hclm) x

theorem symmFockPCTCLM_lorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (A : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTCLM L hε hC_pct (symmFockLorentzEquiv L A x) =
      symmFockLorentzEquiv L A (symmFockPCTCLM L hε hC_pct x) := by
  have hclm :
      (symmFockPCTCLM L hε hC_pct).comp
          (symmFockLorentzEquiv L A).toLinearIsometry.toContinuousLinearMap =
        (symmFockLorentzEquiv L A).toLinearIsometry.toContinuousLinearMap.comp
          (symmFockPCTCLM L hε hC_pct) := by
    refine symmFockPCTCLM_ext L _ _ fun r s f => ?_
    change symmFockPCTCLM L hε hC_pct
        (symmFockLorentzEquiv L A (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f)) =
      symmFockLorentzEquiv L A
        (symmFockPCTCLM L hε hC_pct (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f))
    rw [symmFockLorentzEquiv_multiParticleVec, symmFockPCTCLM_multiParticleVec, map_sum,
      map_smul, map_sum]
    rw [Finset.sum_congr rfl fun s' _ => symmFockPCTCLM_multiParticleVec L hε hC_pct r s' _]
    conv_rhs =>
      arg 2
      rw [Finset.sum_congr rfl fun s' _ => symmFockLorentzEquiv_multiParticleVec L A r s' _]
    rw [← Finset.smul_sum]
    refine congrArg ((η ^ (r * (r - 1) / 2)) • ·) ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s'' _ => ?_
    rw [symmFockMultiParticleVec_finsetSum_pi (g := fun i b =>
      pctModeWavepacket L (s'' i) b (lorentzModeWavepacket L A b (s i) (f i)))]
    rw [symmFockMultiParticleVec_finsetSum_pi (g := fun i b =>
      lorentzModeWavepacket L A (s'' i) b (pctModeWavepacket L b (s i) (f i)))]
    exact congrArg (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'') (funext fun i =>
      finsetSum_pctModeWavepacket_lorentz L hε hC_pct A (s'' i) (s i) (f i))
  exact congrFun (congrArg DFunLike.coe hclm) x

def symmFockPCTEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) :
    SymmFockHilbert L.mode.ν η ≃ₗᵢ⋆[ℂ] SymmFockHilbert L.mode.ν η where
  toFun := symmFockPCTCLM L hε hC_pct
  invFun x := symmFockLorentzEquiv L (-1) (symmFockPCTCLM L hε hC_pct x)
  left_inv x := by
    dsimp only
    rw [symmFockPCTCLM_sq, ← symmFockLorentzEquiv_mul]
    have hsq : (-1 : SL2C) * (-1 : SL2C) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsq, symmFockLorentzEquiv_one]
    rfl
  right_inv x := by
    dsimp only
    rw [symmFockPCTCLM_lorentz, symmFockPCTCLM_sq, ← symmFockLorentzEquiv_mul]
    have hsq : (-1 : SL2C) * (-1 : SL2C) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsq, symmFockLorentzEquiv_one]
    rfl
  map_add' := map_add (symmFockPCTCLM L hε hC_pct)
  map_smul' := map_smulₛₗ (symmFockPCTCLM L hε hC_pct)
  norm_map' := norm_symmFockPCTCLM L hε hC_pct

@[simp]
lemma symmFockPCTEquiv_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTEquiv L hε hC_pct x = symmFockPCTCLM L hε hC_pct x := rfl

theorem inner_symmFockPCTEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (x y : SymmFockHilbert L.mode.ν η) :
    ⟪symmFockPCTEquiv L hε hC_pct x, symmFockPCTEquiv L hε hC_pct y⟫_ℂ = star ⟪x, y⟫_ℂ :=
  inner_symmFockPCTCLM L hε hC_pct x y

@[simp]
theorem symmFockPCTEquiv_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) :
    symmFockPCTEquiv L hε hC_pct (symmFockVacuum L.mode.ν η) = symmFockVacuum L.mode.ν η :=
  symmFockPCTCLM_vacuum L hε hC_pct

theorem symmFockPCTEquiv_oneParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (s : Fin L.mode.ν) (f : SmoothWavepacket) :
    symmFockPCTEquiv L hε hC_pct (symmFockOneParticleVec L.mode.ν η s f) =
      ∑ s' : Fin L.mode.ν,
        symmFockOneParticleVec L.mode.ν η s' (pctModeWavepacket L s' s f) :=
  symmFockPCTCLM_oneParticleVec L hε hC_pct s f

theorem symmFockPCTEquiv_multiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell)
    (r : ℕ) (s : Fin r → Fin L.mode.ν) (f : Fin r → SmoothWavepacket) :
    symmFockPCTEquiv L hε hC_pct (symmFockMultiParticleVec L.mode.ν η L.mode.hη r s f) =
      (η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin L.mode.ν,
          symmFockMultiParticleVec L.mode.ν η L.mode.hη r s'
            (fun i => pctModeWavepacket L (s' i) (s i) (f i)) :=
  symmFockPCTCLM_multiParticleVec L hε hC_pct r s f

theorem symmFockPCTEquiv_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTEquiv L hε hC_pct (symmFockPCTEquiv L hε hC_pct x) =
      symmFockLorentzEquiv L (-1) x :=
  symmFockPCTCLM_sq L hε hC_pct x

theorem symmFockPCTEquiv_sq_oneParticle_fermion
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m (-1) C_shell) (hε : R.HasSpinParity (-1))
    (hC_pct : OnShellPCT R m (-1) C_shell) (s : Fin L.mode.ν) (f : SmoothWavepacket) :
    symmFockPCTEquiv L hε hC_pct
        (symmFockPCTEquiv L hε hC_pct (symmFockOneParticleVec L.mode.ν (-1) s f)) =
      -(symmFockOneParticleVec L.mode.ν (-1) s f) := by
  rw [symmFockPCTEquiv_sq, symmFockLorentzEquiv_apply,
    ← symmFockMultiParticleVec_one L.mode.ν L.mode.hη (fun _ => s) (fun _ => f),
    symmFockLorentzIsometry_neg_one_multiParticleVec L hε, pow_one, neg_one_smul]

theorem symmFockPCTEquiv_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (a : Fin 4 → ℝ)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTEquiv L hε hC_pct (symmFockTranslateEquiv m L.mode.ν η a x) =
      symmFockTranslateEquiv m L.mode.ν η (-a) (symmFockPCTEquiv L hε hC_pct x) :=
  symmFockPCTCLM_translate L hε hC_pct a x

theorem symmFockPCTEquiv_lorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (A : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTEquiv L hε hC_pct (symmFockLorentzEquiv L A x) =
      symmFockLorentzEquiv L A (symmFockPCTEquiv L hε hC_pct x) :=
  symmFockPCTCLM_lorentz L hε hC_pct A x

theorem symmFockPCTEquiv_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m : ℝ} {η : ℂ} {C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (L : LorentzModeData R S m η C_shell) (hε : R.HasSpinParity η)
    (hC_pct : OnShellPCT R m η C_shell) (a : Fin 4 → ℝ) (A : SL2C)
    (x : SymmFockHilbert L.mode.ν η) :
    symmFockPCTEquiv L hε hC_pct (symmFockPoincareEquiv L a A x) =
      symmFockPoincareEquiv L (-a) A (symmFockPCTEquiv L hε hC_pct x) := by
  simp only [symmFockPoincareEquiv_apply]
  rw [symmFockPCTEquiv_translate, symmFockPCTEquiv_lorentz]

end IntrinsicFockPoincareAndPCT


end

end QFT
