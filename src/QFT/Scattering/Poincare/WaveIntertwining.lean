import QFT.Scattering.HaagRuelle
import QFT.Scattering.Poincare.FockSymmetries

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

section PoincareMassShellAndOneParticle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure PoincareIsolatedMassShellData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (m M : ℝ) (η : ℂ) extends IsolatedMassShellData R S m M η where
  contDiff_w : ∀ (s : Fin mode.ν) (α : ι),
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => mode.w s p α)
  hC_cov : ∀ (A : SL2C) (p : Fin 3 → ℝ) (α : Fin 2 → ι),
    C_shell α ((lorentzOfSL2C A).mulVec (massShellVec m p)) =
      ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C_shell β (massShellVec m p)

namespace PoincareIsolatedMassShellData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R} {m M : ℝ} {η : ℂ}

abbrev modeData (P : PoincareIsolatedMassShellData R S m M η) :
    LorentzModeData R S m η P.C_shell where
  hm := P.hm
  mode := P.mode
  contDiff_w := P.contDiff_w
  dual_w := P.dual_w
  contDiff_dual_w := P.contDiff_dual_w
  dual_orthonormal := P.dual_orthonormal
  hC_cov := P.hC_cov

def lorentzEquiv (P : PoincareIsolatedMassShellData R S m M η) (A : SL2C) :
    P.Hilbert ≃ₗᵢ[ℂ] P.Hilbert :=
  P.wightman.toWightmanAxioms.lorentzEquiv A

def poincareEquiv (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) :
    P.Hilbert ≃ₗᵢ[ℂ] P.Hilbert :=
  P.wightman.toWightmanAxioms.poincareEquiv a A

def pctEquiv (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) :
    P.Hilbert ≃ₗᵢ⋆[ℂ] P.Hilbert :=
  P.wightman.toWightmanAxioms.pctEquiv hε

def fockTranslateEquiv (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) :
    SymmFockHilbert P.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert P.mode.ν η :=
  symmFockTranslateEquiv m P.mode.ν η a

def fockLorentzEquiv (P : PoincareIsolatedMassShellData R S m M η) (A : SL2C) :
    SymmFockHilbert P.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert P.mode.ν η :=
  symmFockLorentzEquiv P.modeData A

def fockPoincareEquiv (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) :
    SymmFockHilbert P.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert P.mode.ν η :=
  symmFockPoincareEquiv P.modeData a A

def fockPCTEquiv (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell) :
    SymmFockHilbert P.mode.ν η ≃ₗᵢ⋆[ℂ] SymmFockHilbert P.mode.ν η :=
  symmFockPCTEquiv P.modeData hε hC_pct

lemma poincareEquiv_eq_translate_lorentz (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) (x : P.Hilbert) :
    P.poincareEquiv a A x = P.translate a (P.lorentzEquiv A x) := by
  dsimp [poincareEquiv, lorentzEquiv, IsolatedMassShellData.translate,
    WightmanAxioms.poincareEquiv, WightmanAxioms.lorentzEquiv]

end PoincareIsolatedMassShellData

def lorentzIndexedTest (R : HolomorphicLorentzRep ι) (A : SL2C)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun γ => ∑ α : ι, R.rep A⁻¹ α γ • schwartzLorentzCLM 1 A⁻¹ (Ψ α)

def pctIndexedTest {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun μ => ∑ α : ι, pctMatrix S α μ • schwartzPTConj 1 (Ψ α)

lemma lorentzIndexedTest_sub (R : HolomorphicLorentzRep ι) (A : SL2C)
    (Ψ₁ Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (γ : ι) :
    lorentzIndexedTest R A Ψ₁ γ - lorentzIndexedTest R A Ψ₂ γ =
      lorentzIndexedTest R A (fun α => Ψ₁ α - Ψ₂ α) γ := by
  dsimp [lorentzIndexedTest]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_sub, smul_sub]

lemma pctIndexedTest_sub {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (Ψ₁ Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (μ : ι) :
    pctIndexedTest S Ψ₁ μ - pctIndexedTest S Ψ₂ μ =
      pctIndexedTest S (fun α => Ψ₁ α - Ψ₂ α) μ := by
  dsimp [pctIndexedTest]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_sub, smul_sub]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzPrepend_sum_left {κ : Type*} [Fintype κ] (k : ℕ)
    (ψ : κ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k (∑ a : κ, ψ a) F = ∑ a : κ, schwartzPrepend k (ψ a) F := by
  ext x
  simp only [schwartzPrepend_apply, schwartzMap_sum_apply, Finset.sum_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzPrepend_sum_right {κ : Type*} [Fintype κ] (k : ℕ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : κ → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k ψ (∑ a : κ, F a) = ∑ a : κ, schwartzPrepend k ψ (F a) := by
  ext x
  simp only [schwartzPrepend_apply, schwartzMap_sum_apply, Finset.mul_sum]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzChain_sum {κ : Type*} [Fintype κ] (r : ℕ)
    (f : Fin r → κ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (fun i => ∑ a : κ, f i a) =
      ∑ c : Fin r → κ, schwartzChain r (fun i => f i (c i)) := by
  induction r with
  | zero =>
    dsimp [schwartzChain]
    rw [Fintype.sum_eq_single Fin.elim0 fun c hne => False.elim (hne (Subsingleton.elim _ _))]
  | succ k ih =>
    dsimp [schwartzChain]
    change schwartzPrepend k (∑ a : κ, f 0 a)
        (schwartzChain k (fun i => ∑ a : κ, (f ∘ Fin.succ) i a)) = _
    rw [ih (f ∘ Fin.succ), schwartzPrepend_sum_left]
    rw [Finset.sum_congr rfl fun a _ => schwartzPrepend_sum_right k (f 0 a) _]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => κ)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzChain_smul (r : ℕ) (c : Fin r → ℂ)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (fun i => c i • ψ i) = (∏ i : Fin r, c i) • schwartzChain r ψ := by
  induction r with
  | zero => simp [schwartzChain]
  | succ k ih =>
    dsimp [schwartzChain]
    have h_tail : ((fun i : Fin (k + 1) => c i • ψ i) ∘ Fin.succ) =
        fun i : Fin k => (c ∘ Fin.succ) i • (ψ ∘ Fin.succ) i := rfl
    rw [Fin.prod_univ_succ, mul_smul, h_tail, ih (c ∘ Fin.succ) (ψ ∘ Fin.succ),
      schwartzPrepend_smul_left, schwartzPrepend_smul_right]
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzLorentzCLM_fin0_vac (A : SL2C) :
    schwartzLorentzCLM 0 A (momentumWavepacketSchwartz 0 0) =
      momentumWavepacketSchwartz 0 0 := by
  ext x
  rw [schwartzLorentzCLM_apply]
  have hx1 : (fun i : Fin 0 => (lorentzOfSL2C A).mulVec (x i)) = 0 := Subsingleton.elim _ _
  have hx2 : x = 0 := Subsingleton.elim _ _
  rw [hx1, hx2]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzLorentzCLM_schwartzPrepend (k : ℕ) (A : SL2C)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzLorentzCLM (k + 1) A (schwartzPrepend k ψ F) =
      schwartzPrepend k (schwartzLorentzCLM 1 A ψ) (schwartzLorentzCLM k A F) := by
  ext x
  rw [schwartzLorentzCLM_apply, schwartzPrepend_apply, schwartzPrepend_apply,
    schwartzLorentzCLM_apply, schwartzLorentzCLM_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzLorentzCLM_schwartzChain (r : ℕ) (A : SL2C)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzLorentzCLM r A (schwartzChain r ψ) =
      schwartzChain r (fun i => schwartzLorentzCLM 1 A (ψ i)) := by
  induction r with
  | zero =>
    dsimp [schwartzChain]
    exact schwartzLorentzCLM_fin0_vac A
  | succ k ih =>
    dsimp [schwartzChain]
    rw [schwartzLorentzCLM_schwartzPrepend, ih]
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzPTConj_fin0_vac :
    schwartzPTConj 0 (momentumWavepacketSchwartz 0 0) =
      momentumWavepacketSchwartz 0 0 := by
  ext x
  rw [schwartzPTConj_apply]
  have hx1 : -x = 0 := Subsingleton.elim _ _
  have hx2 : x = 0 := Subsingleton.elim _ _
  rw [hx1, hx2, momentumWavepacketSchwartz_zero_eval_zero, star_one]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzPTConj_schwartzPrepend (k : ℕ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPTConj (k + 1) (schwartzPrepend k ψ F) =
      schwartzPrepend k (schwartzPTConj 1 ψ) (schwartzPTConj k F) := by
  ext x
  rw [schwartzPTConj_apply, schwartzPrepend_apply, schwartzPrepend_apply,
    schwartzPTConj_apply, schwartzPTConj_apply]
  have hL : (fun _ : Fin 1 => (-x) 0) = -fun _ : Fin 1 => x 0 := rfl
  have hR : (fun u : Fin k => (-x) (Fin.succ u)) = -fun u : Fin k => x (Fin.succ u) := rfl
  rw [hL, hR, star_mul']

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzPTConj_schwartzChain (r : ℕ)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzPTConj r (schwartzChain r ψ) =
      schwartzChain r (fun i => schwartzPTConj 1 (ψ i)) := by
  induction r with
  | zero =>
    dsimp [schwartzChain]
    exact schwartzPTConj_fin0_vac
  | succ k ih =>
    dsimp [schwartzChain]
    rw [schwartzPTConj_schwartzPrepend, ih]
    rfl

lemma wightmanIndexedVec_indexedChain_finsetSum_pi {κ : Type*} [Fintype κ]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ)
    (g : Fin r → κ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData r (indexedChain ι r (fun i => ∑ a : κ, g i a)) =
      ∑ c : Fin r → κ, wightmanIndexedVec WData r (indexedChain ι r (fun i => g i (c i))) := by
  unfold wightmanIndexedVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [indexedChain_apply]
  have h_pt : (fun i : Fin r => (∑ a : κ, g i a) (γ i)) =
      fun i : Fin r => ∑ a : κ, g i a (γ i) := by
    funext i
    rw [Finset.sum_apply]
  rw [h_pt, schwartzChain_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [indexedChain_apply]

lemma lorentzIndexedSchwartz_indexedChain (R : HolomorphicLorentzRep ι) (r : ℕ) (A : SL2C)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    lorentzIndexedSchwartz R r A (indexedChain ι r Ψ) =
      indexedChain ι r (fun i => lorentzIndexedTest R A (Ψ i)) := by
  funext γ
  dsimp [lorentzIndexedSchwartz]
  rw [indexedChain_apply]
  dsimp only [lorentzIndexedTest]
  rw [schwartzChain_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [indexedChain_apply, schwartzLorentzCLM_schwartzChain, schwartzChain_smul]

theorem wightmanSpinorLorentz_indexedChain
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    (A : SL2C) (r : ℕ) (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanSpinorLorentz WData hP A (wightmanIndexedVec WData r (indexedChain ι r Ψ)) =
      wightmanIndexedVec WData r (indexedChain ι r (fun i => lorentzIndexedTest R A (Ψ i))) := by
  rw [wightmanSpinorLorentz_wightmanIndexedVec, lorentzIndexedSchwartz_indexedChain]

lemma pctIndexedSchwartz_indexedChain {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (η : ℂ) (r : ℕ) (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (μ : Fin r → ι) :
    pctIndexedSchwartz S η r (indexedChain ι r Ψ) μ =
      (η ^ (r * (r - 1) / 2)) •
        indexedChain ι r (fun i => pctIndexedTest S (Ψ i)) μ := by
  dsimp [pctIndexedSchwartz]
  congr 1
  rw [indexedChain_apply]
  dsimp only [pctIndexedTest]
  rw [schwartzChain_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [indexedChain_apply, schwartzPTConj_schwartzChain, schwartzChain_smul]

theorem wightmanPCTEquiv_indexedChain
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hP : PoincareCovariant R WData.W)
    {η : ℂ} (hpct : WightmanPCT η R WData.W) (hε : R.HasSpinParity η)
    (r : ℕ) (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanPCTEquiv WData hP hpct hε (wightmanIndexedVec WData r (indexedChain ι r Ψ)) =
      (η ^ (r * (r - 1) / 2)) •
        wightmanIndexedVec WData r (indexedChain ι r (fun i => pctIndexedTest S (Ψ i))) := by
  rw [wightmanPCTEquiv_wightmanIndexedVec]
  unfold wightmanIndexedVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pctIndexedSchwartz_indexedChain, map_smul]

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_schwartzPTConj_one
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (q : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (schwartzPTConj 1 ψ) q = star (minkowskiFourier ψ q) := by
  change minkowskiFourier (schwartzConj (schwartzNeg 1 ψ)) q = _
  rw [minkowskiFourier_schwartzConj_one]
  refine congrArg star ?_
  dsimp [minkowskiFourier]
  refine Eq.trans (integral_neg_eq_self (μ := volume) _).symm ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [neg_neg, Fin.sum_univ_one, Fin.sum_univ_one]
  congr 2
  have hm : minkowskiInner (-q 0) ((-x) 0) = minkowskiInner (q 0) (x 0) := by
    simp [minkowskiInner_explicit]
  rw [hm]

omit [Fintype ι] [DecidableEq ι] in
def IsIsolatedShellSupported (m M : ℝ)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) : Prop :=
  (∃ K : Set (Fin 4 → ℝ), IsClosed K ∧
    (∀ q ∈ K, 0 < q 0 ∧ minkowskiInner q q < M ^ 2) ∧
    ∀ (γ : ι) (q : Fin 4 → ℝ), q ∉ K → minkowskiFourier (Ψ γ) (fun _ => -q) = 0) ∧
  ∀ γ : ι, HasCompactSupport (fun p : Fin 3 → ℝ =>
    minkowskiFourier (Ψ γ) (fun _ => -massShellVec m p))

omit [Fintype ι] [DecidableEq ι] in
lemma isIsolatedShellSupported_sub {m M : ℝ}
    {Ψ₁ Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h₁ : IsIsolatedShellSupported m M Ψ₁) (h₂ : IsIsolatedShellSupported m M Ψ₂) :
    IsIsolatedShellSupported m M (fun γ => Ψ₁ γ - Ψ₂ γ) := by
  rcases h₁ with ⟨⟨K₁, hK₁_cl, hK₁_bd, hK₁_z⟩, h₁_cs⟩
  rcases h₂ with ⟨⟨K₂, hK₂_cl, hK₂_bd, hK₂_z⟩, h₂_cs⟩
  refine ⟨⟨K₁ ∪ K₂, hK₁_cl.union hK₂_cl, fun q hq => ?_, fun γ q hq => ?_⟩, fun γ => ?_⟩
  · rcases hq with hq1 | hq2
    · exact hK₁_bd q hq1
    · exact hK₂_bd q hq2
  · rw [Set.mem_union, not_or] at hq
    rw [← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply, minkowskiFourierCLM_apply,
      minkowskiFourierCLM_apply, hK₁_z γ q hq.1, hK₂_z γ q hq.2, sub_zero]
  · have h_eq : (fun p : Fin 3 → ℝ =>
        minkowskiFourier (Ψ₁ γ - Ψ₂ γ) (fun _ => -massShellVec m p)) =
        (fun p => minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p)) -
          fun p => minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p) := by
      ext p
      rw [← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply,
        minkowskiFourierCLM_apply, minkowskiFourierCLM_apply]
      rfl
    rw [h_eq]
    exact (h₁_cs γ).sub (h₂_cs γ)

omit [Fintype ι] [DecidableEq ι] in
lemma isIsolatedShellSupported_finsetSum {κ : Type*} [Fintype κ] {m M : ℝ}
    (Ψ : κ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hΨ : ∀ b : κ, IsIsolatedShellSupported m M (Ψ b)) :
    IsIsolatedShellSupported m M (fun γ => ∑ b : κ, Ψ b γ) := by
  choose K hK_cl hK_bd hK_z using fun b => (hΨ b).1
  have hK_cs : ∀ (b : κ) (γ : ι), HasCompactSupport (fun p : Fin 3 → ℝ =>
      minkowskiFourier (Ψ b γ) (fun _ => -massShellVec m p)) := fun b => (hΨ b).2
  refine ⟨⟨⋃ b : κ, K b, isClosed_iUnion_of_finite hK_cl, fun q hq => ?_, fun γ q hq => ?_⟩,
    fun γ => ?_⟩
  · rw [Set.mem_iUnion] at hq
    rcases hq with ⟨b, hb⟩
    exact hK_bd b q hb
  · rw [Set.mem_iUnion, not_exists] at hq
    rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [minkowskiFourierCLM_apply]
    exact hK_z b γ q (hq b)
  · have h_eq : (fun p : Fin 3 → ℝ =>
        minkowskiFourier (∑ b : κ, Ψ b γ) (fun _ => -massShellVec m p)) =
        fun p => ∑ b : κ, minkowskiFourier (Ψ b γ) (fun _ => -massShellVec m p) := by
      ext p
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply]
      exact Finset.sum_congr rfl fun b _ => minkowskiFourierCLM_apply 1 (Ψ b γ) _
    rw [h_eq]
    refine HasCompactSupport.of_support_subset_isCompact
      (Finset.isCompact_biUnion Finset.univ fun b _ => (hK_cs b γ).isCompact) ?_
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hnot
    apply hp
    refine Finset.sum_eq_zero fun b _ => ?_
    refine image_eq_zero_of_notMem_tsupport
      (f := fun p : Fin 3 → ℝ => minkowskiFourier (Ψ b γ) (fun _ => -massShellVec m p))
      fun hpb => hnot ?_
    exact Set.mem_biUnion (Finset.mem_univ b) hpb

lemma isIsolatedShellSupported_haagRuelleIndexedTest
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    IsIsolatedShellSupported m M (haagRuelleIndexedTest D s f t) := by
  refine ⟨⟨tsupport (massShellCutoff m M D.hm D.hM), isClosed_tsupport _, fun q hq => ?_,
      fun γ q hq => ?_⟩, fun γ => ?_⟩
  · have hb := tsupport_massShellCutoff_bounds D.hm D.hM hq
    exact ⟨lt_of_lt_of_le (div_pos D.hm (by norm_num)) hb.1, hb.2.2⟩
  · exact minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
      (dualModeWavepacket D s γ f) t hq
  · have h_eq : (fun p : Fin 3 → ℝ =>
        minkowskiFourier (haagRuelleIndexedTest D s f t γ) (fun _ => -massShellVec m p)) =
        fun p => D.dual_w s p γ * f.amp p := by
      ext p
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply]
    rw [h_eq]
    exact f.compactSupport.mul_left

lemma isIsolatedShellSupported_lorentzIndexedTest
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (A : SL2C) (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    IsIsolatedShellSupported m M (lorentzIndexedTest R A (haagRuelleIndexedTest D s f t)) := by
  let L_inv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (lorentzOfSL2C A⁻¹))
  let K : Set (Fin 4 → ℝ) := L_inv ⁻¹' tsupport (massShellCutoff m M D.hm D.hM)
  refine ⟨⟨K, (isClosed_tsupport _).preimage L_inv.continuous, fun q hq => ?_,
      fun γ q hq => ?_⟩, fun γ => ?_⟩
  · let q' : Fin 4 → ℝ := (lorentzOfSL2C A⁻¹).mulVec q
    have hq' : q' ∈ tsupport (massShellCutoff m M D.hm D.hM) := hq
    have hb := tsupport_massShellCutoff_bounds D.hm D.hM hq'
    have h_abs := abs_le.mp hb.2.1
    have h_sq4 := massShellGapDelta_four_le_sq (m := m) (M := M)
    have hq'_pos_sq : 0 < minkowskiInner q' q' := by linarith [sq_pos_of_pos D.hm]
    have hq'_cone : q' ∈ forward_light_cone :=
      ⟨lt_of_lt_of_le (div_pos D.hm (by norm_num)) hb.1, hq'_pos_sq⟩
    have hq_cone := lorentzOfSL2C_preserves_forward_light_cone A hq'_cone
    have hq_eq : (lorentzOfSL2C A).mulVec q' = q := by
      dsimp [q']
      rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, mul_inv_cancel, lorentzOfSL2C_one,
        Matrix.one_mulVec]
    rw [hq_eq] at hq_cone
    have hmink : minkowskiInner q q = minkowskiInner q' q' := by
      conv_lhs => rw [← hq_eq]
      exact minkowskiInner_lorentz A q' q'
    exact ⟨hq_cone.1, hmink ▸ hb.2.2⟩
  · dsimp [lorentzIndexedTest]
    rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
      minkowskiFourier_schwartzLorentzCLM_one]
    have h_arg : lorentzEquiv 1 A⁻¹ (fun _ : Fin 1 => -q) =
        fun _ : Fin 1 => -((lorentzOfSL2C A⁻¹).mulVec q) := by
      ext i μ
      change (lorentzOfSL2C A⁻¹).mulVec (-q) μ = -((lorentzOfSL2C A⁻¹).mulVec q) μ
      rw [Matrix.mulVec_neg]
      rfl
    have hq' : (lorentzOfSL2C A⁻¹).mulVec q ∉ tsupport (massShellCutoff m M D.hm D.hM) := hq
    dsimp [haagRuelleIndexedTest]
    rw [h_arg, minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
      (dualModeWavepacket D s α f) t hq', mul_zero]
  · have h_eq : (fun p : Fin 3 → ℝ =>
        minkowskiFourier (lorentzIndexedTest R A (haagRuelleIndexedTest D s f t) γ)
          (fun _ => -massShellVec m p)) =
        fun p => (∑ α : ι, R.rep A⁻¹ α γ * D.dual_w s (massShellBoost m A⁻¹ p) α) *
          f.amp (massShellBoost m A⁻¹ p) := by
      ext p
      dsimp [lorentzIndexedTest]
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
        minkowskiFourier_schwartzLorentzCLM_one]
      have h_arg : lorentzEquiv 1 A⁻¹ (fun _ : Fin 1 => -massShellVec m p) =
          fun _ : Fin 1 => -massShellVec m (massShellBoost m A⁻¹ p) := by
        ext i μ
        change (lorentzOfSL2C A⁻¹).mulVec (-massShellVec m p) μ = _
        rw [Matrix.mulVec_neg, lorentzOfSL2C_mulVec_massShellVec D.hm]
      rw [h_arg]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply]
      ring
    rw [h_eq]
    have h_cs : HasCompactSupport (fun p : Fin 3 → ℝ => f.amp (massShellBoost m A⁻¹ p)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (f.compactSupport.isCompact.image (contDiff_massShellBoost D.hm A).continuous) ?_
      intro p hp
      rw [Function.mem_support] at hp
      exact ⟨massShellBoost m A⁻¹ p, subset_tsupport _ (Function.mem_support.mpr hp),
        massShellBoost_comp_inv D.hm A p⟩
    exact h_cs.mul_left

lemma isIsolatedShellSupported_pctIndexedTest
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (t : ℝ) :
    IsIsolatedShellSupported m M (pctIndexedTest S (haagRuelleIndexedTest D s f t)) := by
  refine ⟨⟨tsupport (massShellCutoff m M D.hm D.hM), isClosed_tsupport _, fun q hq => ?_,
      fun μ q hq => ?_⟩, fun μ => ?_⟩
  · have hb := tsupport_massShellCutoff_bounds D.hm D.hM hq
    exact ⟨lt_of_lt_of_le (div_pos D.hm (by norm_num)) hb.1, hb.2.2⟩
  · dsimp [pctIndexedTest]
    rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
      minkowskiFourier_schwartzPTConj_one]
    dsimp [haagRuelleIndexedTest]
    rw [minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
      (dualModeWavepacket D s α f) t hq, map_zero, mul_zero]
  · have h_eq : (fun p : Fin 3 → ℝ =>
        minkowskiFourier (pctIndexedTest S (haagRuelleIndexedTest D s f t) μ)
          (fun _ => -massShellVec m p)) =
        fun p => (∑ α : ι, pctMatrix S α μ * star (D.dual_w s p α)) * star (f.amp p) := by
      ext p
      dsimp [pctIndexedTest]
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
        minkowskiFourier_schwartzPTConj_one]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply, map_mul]
      ring
    rw [h_eq]
    exact (HasCompactSupport.comp_left f.compactSupport (star_zero ℂ)).mul_left

lemma twoPoint_borchersConcat_eq_massShell_of_right_closed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (β : Fin 2 → ι) (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (K : Set (Fin 4 → ℝ)) (hK_closed : IsClosed K)
    (hK_bounds : ∀ q ∈ K, 0 < q 0 ∧ minkowskiInner q q < M ^ 2)
    (hψ₂ : ∀ q : Fin 4 → ℝ, q ∉ K → minkowskiFourier ψ₂ (fun _ => -q) = 0) :
    D.wightman.WData.W 2 β (borchersConcatSchwartz 1 1 ψ₁ ψ₂) =
      massShellTwoPointW m D.C_shell D.hC 2 β (borchersConcatSchwartz 1 1 ψ₁ ψ₂) := by
  refine D.twoPoint_shell β (borchersConcatSchwartz 1 1 ψ₁ ψ₂) ?_
  let U : Set (Fin 2 → Fin 4 → ℝ) := { p | -p 1 ∉ K }
  have hU_open : IsOpen U :=
    hK_closed.isOpen_compl.preimage (by fun_prop : Continuous fun p : Fin 2 → Fin 4 → ℝ => -p 1)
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
    intro hp_k
    have hb := hK_bounds (p 0) hp_k
    rcases h_cases with hp0 | hpM
    · rw [hp0] at hb
      exact (lt_irrefl (0 : ℝ)) hb.1
    · linarith [hpM.2, hb.2]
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

lemma continuous_minkowskiFourier_on_massShell {m : ℝ}
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    Continuous (fun p : Fin 3 → ℝ => minkowskiFourier ψ (fun _ => -massShellVec m p)) := by
  have h_eq : (fun p : Fin 3 → ℝ => minkowskiFourier ψ (fun _ => -massShellVec m p)) =
      fun p : Fin 3 → ℝ => (minkowskiFourierCLM 1 ψ) (fun _ => -massShellVec m p) := by
    ext p
    rw [minkowskiFourierCLM_apply]
  rw [h_eq]
  exact (minkowskiFourierCLM 1 ψ).continuous.comp
    (continuous_pi fun _ => (continuous_massShellVec m).neg)

lemma wightmanIndexedVec_one_eq_sum (WData : WightmanPositiveData R S)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData 1 (indexedChain ι 1 (fun _ => Ψ)) =
      ∑ α : ι, wightmanSchwartzVec WData 1 (fun _ => α) (Ψ α) := by
  unfold wightmanIndexedVec
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_eq : (fun _ : Fin 1 => α) = (Equiv.funUnique (Fin 1) ι).symm α := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h_eq, indexedChain_apply]
  have h_arg : (fun i : Fin 1 => Ψ (((Equiv.funUnique (Fin 1) ι).symm α) i)) =
      fun _ : Fin 1 => Ψ α := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h_arg]
  dsimp [schwartzChain]
  rw [schwartzPrepend_zero_vac]

lemma inner_wightmanIndexedVec_one_of_isolatedShellSupported
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (Ψ₁ Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h₁ : IsIsolatedShellSupported m M Ψ₁) (h₂ : IsIsolatedShellSupported m M Ψ₂) :
    ⟪wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₁)),
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₂))⟫_ℂ =
      ∫ p : Fin 3 → ℝ,
        ∑ s' : Fin D.mode.ν,
          star (modeProj D.mode p
            (fun γ => minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p)) s') *
            modeProj D.mode p
              (fun γ => minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p)) s' := by
  rcases h₁ with ⟨_, hcs₁⟩
  rcases h₂ with ⟨⟨K₂, hK₂_cl, hK₂_bd, hK₂_z⟩, hcs₂⟩
  rw [wightmanIndexedVec_one_eq_sum, wightmanIndexedVec_one_eq_sum, sum_inner]
  simp_rw [inner_sum]
  let g₁ : ι → (Fin 3 → ℝ) → ℂ := fun α₁ p => minkowskiFourier (Ψ₁ α₁) (fun _ => -massShellVec m p)
  let g₂ : ι → (Fin 3 → ℝ) → ℂ := fun α₂ p => minkowskiFourier (Ψ₂ α₂) (fun _ => -massShellVec m p)
  have hg₁_cont : ∀ α₁ : ι, Continuous (g₁ α₁) := fun α₁ =>
    continuous_minkowskiFourier_on_massShell (Ψ₁ α₁)
  have hg₂_cont : ∀ α₂ : ι, Continuous (g₂ α₂) := fun α₂ =>
    continuous_minkowskiFourier_on_massShell (Ψ₂ α₂)
  have h_term : ∀ α₁ α₂ : ι,
      ⟪wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₁) (Ψ₁ α₁),
        wightmanSchwartzVec D.wightman.WData 1 (fun _ => α₂) (Ψ₂ α₂)⟫_ℂ =
      ∫ p : Fin 3 → ℝ, (star (g₁ α₁ p) * g₂ α₂ p) *
        (∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p) := by
    intro α₁ α₂
    rw [inner_wightmanSchwartzVec, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    have h_shell : ∀ γ : ι,
        D.wightman.WData.W (1 + 1)
          (Fin.append ((fun _ : Fin 1 => γ) ∘ Fin.rev) (fun _ : Fin 1 => α₂))
          (borchersConcatSchwartz 1 1 (Ψ₁ α₁) (Ψ₂ α₂)) =
        ∫ p : Fin 3 → ℝ,
          massShellWeight m D.C_shell ![γ, α₂] p * (star (g₁ α₁ p) * g₂ α₂ p) := by
      intro γ
      have h_app : (Fin.append ((fun _ : Fin 1 => γ) ∘ Fin.rev) (fun _ : Fin 1 => α₂)) =
          ![γ, α₂] := by
        ext i; fin_cases i <;> rfl
      rw [h_app]
      have h_two := twoPoint_borchersConcat_eq_massShell_of_right_closed D ![γ, α₂]
        (Ψ₁ α₁) (Ψ₂ α₂) K₂ hK₂_cl hK₂_bd (hK₂_z α₂)
      rw [h_two, massShellTwoPointW_two_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [minkowskiFourier_split_one_one_twoPointMomentum (massShellVec m p)
        (Ψ₁ α₁) (Ψ₂ α₂) _ (borchersConcatSchwartz_apply 1 1 _ _)]
      rfl
    have h_sum_step :
        (∑ γ : ι,
          (∏ i : Fin 1, S.C α₁ ((Equiv.funUnique (Fin 1) ι).symm γ i)) *
            D.wightman.WData.W (1 + 1)
              (Fin.append ((Equiv.funUnique (Fin 1) ι).symm γ ∘ Fin.rev) (fun _ => α₂))
              (borchersConcatSchwartz 1 1 (Ψ₁ α₁) (Ψ₂ α₂))) =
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
      rcases D.hC.2 ![γ, α₂] with ⟨B_w, _, hBw⟩
      let K_int : (Fin 3 → ℝ) → ℝ := fun p =>
        ‖S.C α₁ γ‖ * B_w * ‖star (g₁ α₁ p) * g₂ α₂ p‖
      have h_prod_cont : Continuous (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
        (hg₁_cont α₁).star.mul (hg₂_cont α₂)
      have h_prod_supp : HasCompactSupport (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
        (hcs₂ α₂).mul_left
      have hK_int : Integrable K_int volume :=
        ((h_prod_cont.norm).integrable_of_hasCompactSupport h_prod_supp.norm).const_mul
          (‖S.C α₁ γ‖ * B_w)
      have h_meas : Measurable (fun p : Fin 3 → ℝ =>
          S.C α₁ γ * (massShellWeight m D.C_shell ![γ, α₂] p * (star (g₁ α₁ p) * g₂ α₂ p))) :=
        measurable_const.mul ((measurable_massShellWeight D.hC ![γ, α₂]).mul h_prod_cont.measurable)
      refine hK_int.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul]
      calc ‖S.C α₁ γ‖ * (‖massShellWeight m D.C_shell ![γ, α₂] p‖ *
            ‖star (g₁ α₁ p) * g₂ α₂ p‖)
          ≤ ‖S.C α₁ γ‖ * (B_w * ‖star (g₁ α₁ p) * g₂ α₂ p‖) := by gcongr; exact hBw p
        _ = K_int p := by dsimp [K_int]; ring
    rw [← integral_finsetSum Finset.univ fun γ _ => h_int_each γ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  simp_rw [h_term]
  have h_prod_int : ∀ α₁ α₂ : ι, Integrable
      (fun p : Fin 3 → ℝ => (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p) volume := by
    intro α₁ α₂
    have h_prod_cont : Continuous (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
      (hg₁_cont α₁).star.mul (hg₂_cont α₂)
    have h_prod_supp : HasCompactSupport (fun p : Fin 3 → ℝ => star (g₁ α₁ p) * g₂ α₂ p) :=
      (hcs₂ α₂).mul_left
    have h_meas_w : Measurable (fun p : Fin 3 → ℝ =>
        ∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p) :=
      Finset.measurable_sum Finset.univ fun δ _ =>
        measurable_const.mul (measurable_massShellWeight D.hC ![δ, α₂])
    have hB : ∀ δ : ι, ∃ B_w : ℝ, 0 ≤ B_w ∧
        ∀ p : Fin 3 → ℝ, ‖massShellWeight m D.C_shell ![δ, α₂] p‖ ≤ B_w :=
      fun δ => D.hC.2 ![δ, α₂]
    choose B_w hBw_nn hBw using hB
    let C_bd : ℝ := ∑ δ : ι, ‖S.C α₁ δ‖ * B_w δ
    have h_dom_int : Integrable (fun p : Fin 3 → ℝ =>
        C_bd * ‖star (g₁ α₁ p) * g₂ α₂ p‖) volume :=
      ((h_prod_cont.norm).integrable_of_hasCompactSupport h_prod_supp.norm).const_mul C_bd
    refine h_dom_int.mono' (h_prod_cont.measurable.mul h_meas_w).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    have h_sum_le :
        ‖∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p‖ ≤ C_bd := by
      calc ‖∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p‖
          ≤ ∑ δ : ι, ‖S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p‖ := norm_sum_le _ _
        _ ≤ ∑ δ : ι, ‖S.C α₁ δ‖ * B_w δ := by
            refine Finset.sum_le_sum fun δ _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hBw δ p) (norm_nonneg _)
        _ = C_bd := rfl
    exact (mul_le_mul_of_nonneg_left h_sum_le (norm_nonneg _)).trans (le_of_eq (mul_comm _ _))
  have h_sum_int :
      (∑ α₁ : ι, ∑ α₂ : ι, ∫ p : Fin 3 → ℝ, (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p) =
      ∫ p : Fin 3 → ℝ, ∑ α₁ : ι, ∑ α₂ : ι, (star (g₁ α₁ p) * g₂ α₂ p) *
        ∑ δ : ι, S.C α₁ δ * massShellWeight m D.C_shell ![δ, α₂] p := by
    symm
    rw [integral_finsetSum Finset.univ fun α₁ _ =>
      integrable_finsetSum Finset.univ fun α₂ _ => h_prod_int α₁ α₂]
    refine Finset.sum_congr rfl fun α₁ _ => ?_
    exact integral_finsetSum Finset.univ fun α₂ _ => h_prod_int α₁ α₂
  rw [h_sum_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact (sum_star_mul_modeProj D.mode p (fun α => g₁ α p) (fun α => g₂ α p)).symm

lemma wightmanIndexedVec_one_eq_of_modeProj_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (Ψ₁ Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h₁ : IsIsolatedShellSupported m M Ψ₁) (h₂ : IsIsolatedShellSupported m M Ψ₂)
    (h_proj : ∀ (s' : Fin D.mode.ν) (p : Fin 3 → ℝ),
      modeProj D.mode p (fun γ => minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p)) s' =
      modeProj D.mode p (fun γ => minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p)) s') :
    wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₁)) =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₂)) := by
  have hdiff : wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₁)) -
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₂)) =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => fun γ => Ψ₁ γ - Ψ₂ γ)) := by
    rw [wightmanIndexedVec_one_eq_sum, wightmanIndexedVec_one_eq_sum, wightmanIndexedVec_one_eq_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => (map_sub _ _ _).symm
  rw [← sub_eq_zero, hdiff, ← inner_self_eq_zero (𝕜 := ℂ)]
  have h_sub := isIsolatedShellSupported_sub h₁ h₂
  rw [inner_wightmanIndexedVec_one_of_isolatedShellSupported D _ _ h_sub h_sub]
  have h_zero : (fun p : Fin 3 → ℝ =>
      ∑ s' : Fin D.mode.ν,
        star (modeProj D.mode p (fun γ => minkowskiFourier (Ψ₁ γ - Ψ₂ γ)
            (fun _ => -massShellVec m p)) s') *
          modeProj D.mode p (fun γ => minkowskiFourier (Ψ₁ γ - Ψ₂ γ)
            (fun _ => -massShellVec m p)) s') = fun _ => 0 := by
    ext p
    refine Finset.sum_eq_zero fun s' _ => ?_
    have hz : modeProj D.mode p (fun γ => minkowskiFourier (Ψ₁ γ - Ψ₂ γ)
        (fun _ => -massShellVec m p)) s' = 0 := by
      dsimp [modeProj]
      have h_sub_proj :
          (∑ γ : ι, D.mode.w s' p γ *
            minkowskiFourier (Ψ₁ γ - Ψ₂ γ) (fun _ => -massShellVec m p)) =
          modeProj D.mode p (fun γ => minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p)) s' -
          modeProj D.mode p (fun γ => minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p)) s' := by
        dsimp [modeProj]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply, minkowskiFourierCLM_apply,
          minkowskiFourierCLM_apply, mul_sub]
      rw [h_sub_proj, h_proj s' p, sub_self]
    rw [hz, mul_zero]
  rw [h_zero, integral_zero]

theorem lorentz_haagRuelleVacCreate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (s : Fin P.mode.ν) (f : SmoothWavepacket) (t t' : ℝ) :
    P.lorentzEquiv A (haagRuelleVacCreate P.toIsolatedMassShellData s f t) =
      ∑ s' : Fin P.mode.ν,
        haagRuelleVacCreate P.toIsolatedMassShellData s'
          (lorentzModeWavepacket P.modeData A s' s f) t' := by
  let D := P.toIsolatedMassShellData
  let Ψ₁ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    lorentzIndexedTest R A (haagRuelleIndexedTest D s f t)
  let Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun γ => ∑ s' : Fin P.mode.ν,
      haagRuelleIndexedTest D s' (lorentzModeWavepacket P.modeData A s' s f) t' γ
  have hL : P.lorentzEquiv A (haagRuelleVacCreate D s f t) =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₁)) := by
    have h_vac_eq : haagRuelleVacCreate D s f t =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ => haagRuelleIndexedTest D s f t)) := by
      unfold haagRuelleVacCreate haagRuelleApply indexedChain
      rfl
    rw [h_vac_eq]
    exact wightmanSpinorLorentz_indexedChain D.wightman.WData D.wightman.poincare A 1
      (fun _ => haagRuelleIndexedTest D s f t)
  have hR : (∑ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (lorentzModeWavepacket P.modeData A s' s f) t') =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₂)) := by
    have h_each : ∀ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (lorentzModeWavepacket P.modeData A s' s f) t' =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ =>
            haagRuelleIndexedTest D s' (lorentzModeWavepacket P.modeData A s' s f) t')) := by
      intro s'
      unfold haagRuelleVacCreate haagRuelleApply indexedChain
      rfl
    simp_rw [h_each, wightmanIndexedVec_one_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← map_sum]
  rw [hL, hR]
  refine wightmanIndexedVec_one_eq_of_modeProj_eq D Ψ₁ Ψ₂
    (isIsolatedShellSupported_lorentzIndexedTest D A s f t)
    (isIsolatedShellSupported_finsetSum _ fun s' =>
      isIsolatedShellSupported_haagRuelleIndexedTest D s'
        (lorentzModeWavepacket P.modeData A s' s f) t')
    fun s' p => ?_
  dsimp [modeProj]
  have h_lhs :
      (∑ γ : ι, P.mode.w s' p γ * minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p)) =
      wignerModeMatrix P.modeData A p s' s * f.amp (massShellBoost m A⁻¹ p) := by
    have h_term : ∀ γ : ι,
        P.mode.w s' p γ * minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p) =
          ∑ α : ι,
            P.mode.w s' p γ * R.rep A⁻¹ α γ *
              (P.dual_w s (massShellBoost m A⁻¹ p) α * f.amp (massShellBoost m A⁻¹ p)) := by
      intro γ
      dsimp [Ψ₁, lorentzIndexedTest]
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
        minkowskiFourier_schwartzLorentzCLM_one]
      have h_arg : lorentzEquiv 1 A⁻¹ (fun _ : Fin 1 => -massShellVec m p) =
          fun _ : Fin 1 => -massShellVec m (massShellBoost m A⁻¹ p) := by
        ext i μ
        change (lorentzOfSL2C A⁻¹).mulVec (-massShellVec m p) μ = _
        rw [Matrix.mulVec_neg, lorentzOfSL2C_mulVec_massShellVec D.hm]
      rw [h_arg]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply]
      ring
    rw [Finset.sum_congr rfl fun γ _ => h_term γ, Finset.sum_comm]
    dsimp [wignerModeMatrix, PoincareIsolatedMassShellData.modeData]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    calc (∑ γ : ι, P.mode.w s' p γ * R.rep A⁻¹ α γ *
            (P.dual_w s (massShellBoost m A⁻¹ p) α *
              f.amp (massShellBoost m A⁻¹ p)))
        = ∑ γ : ι, (P.mode.w s' p γ * R.rep A⁻¹ α γ *
            P.dual_w s (massShellBoost m A⁻¹ p) α) *
              f.amp (massShellBoost m A⁻¹ p) :=
          Finset.sum_congr rfl fun γ _ => by ring
      _ = (∑ γ : ι, P.mode.w s' p γ * R.rep A⁻¹ α γ *
            P.dual_w s (massShellBoost m A⁻¹ p) α) *
              f.amp (massShellBoost m A⁻¹ p) :=
          (Finset.sum_mul _ _ _).symm
  have h_rhs :
      (∑ γ : ι, P.mode.w s' p γ * minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p)) =
      wignerModeMatrix P.modeData A p s' s * f.amp (massShellBoost m A⁻¹ p) := by
    have h_term : ∀ γ : ι,
        P.mode.w s' p γ * minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p) =
          ∑ b : Fin P.mode.ν,
            (P.mode.w s' p γ * P.dual_w b p γ) *
              (wignerModeMatrix P.modeData A p b s * f.amp (massShellBoost m A⁻¹ p)) := by
      intro γ
      dsimp [Ψ₂]
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [minkowskiFourierCLM_apply]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply,
        lorentzModeWavepacket_apply]
      ring
    rw [Finset.sum_congr rfl fun γ _ => h_term γ, Finset.sum_comm]
    have h_b : ∀ b : Fin P.mode.ν,
        (∑ γ : ι, P.mode.w s' p γ * P.dual_w b p γ *
            (wignerModeMatrix P.modeData A p b s * f.amp (massShellBoost m A⁻¹ p))) =
          (if s' = b then 1 else 0) *
            (wignerModeMatrix P.modeData A p b s * f.amp (massShellBoost m A⁻¹ p)) := by
      intro b
      rw [← Finset.sum_mul, P.dual_orthonormal s' b p]
    rw [Finset.sum_congr rfl fun b _ => h_b b, Finset.sum_eq_single s']
    · simp
    · intro b _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s'))
  rw [h_lhs, h_rhs]

theorem pct_haagRuelleVacCreate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (s : Fin P.mode.ν) (f : SmoothWavepacket) (t t' : ℝ) :
    P.pctEquiv hε (haagRuelleVacCreate P.toIsolatedMassShellData s f t) =
      ∑ s' : Fin P.mode.ν,
        haagRuelleVacCreate P.toIsolatedMassShellData s'
          (pctModeWavepacket P.modeData s' s f) t' := by
  let D := P.toIsolatedMassShellData
  let Ψ₁ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    pctIndexedTest S (haagRuelleIndexedTest D s f t)
  let Ψ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun γ => ∑ s' : Fin P.mode.ν,
      haagRuelleIndexedTest D s' (pctModeWavepacket P.modeData s' s f) t' γ
  have hL : P.pctEquiv hε (haagRuelleVacCreate D s f t) =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₁)) := by
    have h_vac_eq : haagRuelleVacCreate D s f t =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ => haagRuelleIndexedTest D s f t)) := by
      unfold haagRuelleVacCreate haagRuelleApply indexedChain
      rfl
    rw [h_vac_eq]
    have h_pct := wightmanPCTEquiv_indexedChain D.wightman.WData D.wightman.poincare
      D.wightman.toWightmanAxioms.wightmanPCT hε 1 (fun _ => haagRuelleIndexedTest D s f t)
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul] at h_pct
    exact h_pct
  have hR : (∑ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (pctModeWavepacket P.modeData s' s f) t') =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ₂)) := by
    have h_each : ∀ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (pctModeWavepacket P.modeData s' s f) t' =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ =>
            haagRuelleIndexedTest D s' (pctModeWavepacket P.modeData s' s f) t')) := by
      intro s'
      unfold haagRuelleVacCreate haagRuelleApply indexedChain
      rfl
    simp_rw [h_each, wightmanIndexedVec_one_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← map_sum]
  rw [hL, hR]
  refine wightmanIndexedVec_one_eq_of_modeProj_eq D Ψ₁ Ψ₂
    (isIsolatedShellSupported_pctIndexedTest D s f t)
    (isIsolatedShellSupported_finsetSum _ fun s' =>
      isIsolatedShellSupported_haagRuelleIndexedTest D s'
        (pctModeWavepacket P.modeData s' s f) t')
    fun s' p => ?_
  dsimp [modeProj]
  have h_lhs :
      (∑ γ : ι, P.mode.w s' p γ * minkowskiFourier (Ψ₁ γ) (fun _ => -massShellVec m p)) =
      pctModeMatrix P.modeData p s' s * star (f.amp p) := by
    have h_term : ∀ μ : ι,
        P.mode.w s' p μ * minkowskiFourier (Ψ₁ μ) (fun _ => -massShellVec m p) =
          ∑ α : ι,
            P.mode.w s' p μ * pctMatrix S α μ * star (P.dual_w s p α) * star (f.amp p) := by
      intro μ
      dsimp [Ψ₁, pctIndexedTest]
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
        minkowskiFourier_schwartzPTConj_one]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply, map_mul]
      dsimp [D]
      ring
    rw [Finset.sum_congr rfl fun μ _ => h_term μ, Finset.sum_comm]
    dsimp [pctModeMatrix, PoincareIsolatedMassShellData.modeData]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul]
  have h_rhs :
      (∑ γ : ι, P.mode.w s' p γ * minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p)) =
      pctModeMatrix P.modeData p s' s * star (f.amp p) := by
    have h_term : ∀ γ : ι,
        P.mode.w s' p γ * minkowskiFourier (Ψ₂ γ) (fun _ => -massShellVec m p) =
          ∑ b : Fin P.mode.ν,
            (P.mode.w s' p γ * P.dual_w b p γ) *
              (pctModeMatrix P.modeData p b s * star (f.amp p)) := by
      intro γ
      dsimp [Ψ₂]
      rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [minkowskiFourierCLM_apply]
      dsimp [haagRuelleIndexedTest]
      rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply,
        pctModeWavepacket_apply]
      dsimp [D]
      ring
    rw [Finset.sum_congr rfl fun γ _ => h_term γ, Finset.sum_comm]
    have h_b : ∀ b : Fin P.mode.ν,
        (∑ γ : ι, P.mode.w s' p γ * P.dual_w b p γ *
            (pctModeMatrix P.modeData p b s * star (f.amp p))) =
          (if s' = b then 1 else 0) * (pctModeMatrix P.modeData p b s * star (f.amp p)) := by
      intro b
      rw [← Finset.sum_mul, P.dual_orthonormal s' b p]
    rw [Finset.sum_congr rfl fun b _ => h_b b, Finset.sum_eq_single s']
    · simp
    · intro b _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s'))
  rw [h_lhs, h_rhs]

end PoincareMassShellAndOneParticle

section QuasiLocalChainEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma seminorm_comp_realCLM_le
    (T : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℝ] SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (l d : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
        SchwartzMap.seminorm ℝ l d (T φ) ≤
          C * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 φ := by
  have h_with := schwartz_withSeminorms ℝ (Fin 1 → Fin 4 → ℝ) ℂ
  let q_sem : Seminorm ℝ (SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :=
    (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ (l, d)).comp T.toLinearMap
  have hq_cont : Continuous q_sem := (h_with.continuous_seminorm (l, d)).comp T.continuous
  obtain ⟨s, C₀, _, h_bd⟩ := Seminorm.bound_of_continuous h_with q_sem hq_cont
  refine ⟨s, (C₀ : ℝ), NNReal.coe_nonneg C₀, fun φ => ?_⟩
  have h1 : SchwartzMap.seminorm ℝ l d (T φ) ≤
      (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ)) φ := by
    have h_le := h_bd φ
    exact le_trans h_le (le_of_eq (NNReal.smul_def _ _))
  have h2 : (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ)) φ ≤
      ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 φ := by
    refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun p _ => apply_nonneg _ _)
      fun p hp => ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    exact Finset.single_le_sum (fun p' _ => apply_nonneg (SchwartzMap.seminorm ℝ p'.1 p'.2) φ) hp
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg C₀))

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_realCLM
    (T : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℝ] SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t α => T (Ψ t α)) := by
  intro α l d
  obtain ⟨s, C₀, hC₀_nn, h_bd⟩ := seminorm_comp_realCLM_le T l d
  have h_each : ∀ p : s, ∃ (deg_p : ℕ) (C_p : ℝ), 0 ≤ C_p ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ p.1.1 p.1.2 (Ψ t α) ≤ C_p * (1 + |t|) ^ deg_p :=
    fun p => h α p.1.1 p.1.2
  choose deg_p C_p hCp_nn hCp_bd using h_each
  let deg : ℕ := Finset.univ.sup deg_p
  let C : ℝ := C₀ * ∑ p : s, C_p p
  refine ⟨deg, C, mul_nonneg hC₀_nn (Finset.sum_nonneg fun p _ => hCp_nn p), fun t => ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  refine (h_bd (Ψ t α)).trans ?_
  have h_sum : (∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 (Ψ t α)) ≤
      (∑ p : s, C_p p) * (1 + |t|) ^ deg := by
    rw [← Finset.sum_attach s fun p => SchwartzMap.seminorm ℝ p.1 p.2 (Ψ t α), Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => (hCp_bd p t).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht1 (Finset.le_sup (Finset.mem_univ p))) (hCp_nn p)
  calc C₀ * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 (Ψ t α)
      ≤ C₀ * ((∑ p : s, C_p p) * (1 + |t|) ^ deg) := mul_le_mul_of_nonneg_left h_sum hC₀_nn
    _ = C * (1 + |t|) ^ deg := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestRapidDecay_realCLM
    (T : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℝ] SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t α => T (Ψ t α)) := by
  intro α l d N
  obtain ⟨s, C₀, hC₀_nn, h_bd⟩ := seminorm_comp_realCLM_le T l d
  have h_each : ∀ p : s, ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ p.1.1 p.1.2 (Ψ t α) * (1 + |t|) ^ N ≤ C_p :=
    fun p => h α p.1.1 p.1.2 N
  choose C_p hCp_nn hCp_bd using h_each
  let C : ℝ := C₀ * ∑ p : s, C_p p
  refine ⟨C, mul_nonneg hC₀_nn (Finset.sum_nonneg fun p _ => hCp_nn p), fun t => ?_⟩
  have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
  calc SchwartzMap.seminorm ℝ l d (T (Ψ t α)) * (1 + |t|) ^ N
      ≤ (C₀ * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 (Ψ t α)) * (1 + |t|) ^ N :=
        mul_le_mul_of_nonneg_right (h_bd (Ψ t α)) ht_nn
    _ = C₀ * ∑ p : s, SchwartzMap.seminorm ℝ p.1.1 p.1.2 (Ψ t α) * (1 + |t|) ^ N := by
        rw [mul_assoc, Finset.sum_mul, Finset.univ_eq_attach]
        congr 1
        exact (Finset.sum_attach s fun p =>
          SchwartzMap.seminorm ℝ p.1 p.2 (Ψ t α) * (1 + |t|) ^ N).symm
    _ ≤ C := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hCp_bd p t) hC₀_nn

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_finsetSum {κ : Type*} [Fintype κ]
    (Ψ : κ → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h : ∀ b : κ, IndexedTestPolyGrowth (Ψ b)) :
    IndexedTestPolyGrowth (fun t α => ∑ b : κ, Ψ b t α) := by
  intro α l d
  have h_each : ∀ b : κ, ∃ (deg_b : ℕ) (C_b : ℝ), 0 ≤ C_b ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ l d (Ψ b t α) ≤ C_b * (1 + |t|) ^ deg_b :=
    fun b => h b α l d
  choose deg_b C_b hCb_nn hCb_bd using h_each
  let deg : ℕ := Finset.univ.sup deg_b
  let C : ℝ := ∑ b : κ, C_b b
  refine ⟨deg, C, Finset.sum_nonneg fun b _ => hCb_nn b, fun t => ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc SchwartzMap.seminorm ℝ l d (∑ b : κ, Ψ b t α)
      ≤ ∑ b : κ, SchwartzMap.seminorm ℝ l d (Ψ b t α) := seminorm_finset_sum_le l d Finset.univ _
    _ ≤ ∑ b : κ, C_b b * (1 + |t|) ^ deg := by
        refine Finset.sum_le_sum fun b _ => (hCb_bd b t).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht1 (Finset.le_sup (Finset.mem_univ b))) (hCb_nn b)
    _ = C * (1 + |t|) ^ deg := (Finset.sum_mul _ _ _).symm

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestRapidDecay_finsetSum {κ : Type*} [Fintype κ]
    (Ψ : κ → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h : ∀ b : κ, IndexedTestRapidDecay (Ψ b)) :
    IndexedTestRapidDecay (fun t α => ∑ b : κ, Ψ b t α) := by
  intro α l d N
  have h_each : ∀ b : κ, ∃ C_b : ℝ, 0 ≤ C_b ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ l d (Ψ b t α) * (1 + |t|) ^ N ≤ C_b :=
    fun b => h b α l d N
  choose C_b hCb_nn hCb_bd using h_each
  refine ⟨∑ b : κ, C_b b, Finset.sum_nonneg fun b _ => hCb_nn b, fun t => ?_⟩
  have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
  calc SchwartzMap.seminorm ℝ l d (∑ b : κ, Ψ b t α) * (1 + |t|) ^ N
      ≤ (∑ b : κ, SchwartzMap.seminorm ℝ l d (Ψ b t α)) * (1 + |t|) ^ N :=
        mul_le_mul_of_nonneg_right (seminorm_finset_sum_le l d Finset.univ _) ht_nn
    _ = ∑ b : κ, SchwartzMap.seminorm ℝ l d (Ψ b t α) * (1 + |t|) ^ N := Finset.sum_mul _ _ _
    _ ≤ ∑ b : κ, C_b b := Finset.sum_le_sum fun b _ => hCb_bd b t

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_smul_const (c : ι → ℂ)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t α => c α • Ψ t α) := by
  intro α l d
  obtain ⟨deg, C, hC_nn, hC⟩ := h α l d
  refine ⟨deg, ‖c α‖ * C, mul_nonneg (norm_nonneg _) hC_nn, fun t => ?_⟩
  rw [seminorm_complex_smul_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestRapidDecay_smul_const (c : ι → ℂ)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t α => c α • Ψ t α) := by
  intro α l d N
  obtain ⟨C, hC_nn, hC⟩ := h α l d N
  refine ⟨‖c α‖ * C, mul_nonneg (norm_nonneg _) hC_nn, fun t => ?_⟩
  rw [seminorm_complex_smul_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

omit [DecidableEq ι] in
lemma indexedTestPolyGrowth_matrixTransform (M : Matrix ι ι ℂ)
    (T : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℝ] SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t γ => ∑ α : ι, M α γ • T (Ψ t α)) := by
  have h_term : ∀ α : ι, IndexedTestPolyGrowth (fun t γ => M α γ • T (Ψ t α)) := fun α => by
    intro γ l d
    obtain ⟨deg, C, hC_nn, hC⟩ :=
      indexedTestPolyGrowth_realCLM T h α l d
    refine ⟨deg, ‖M α γ‖ * C, mul_nonneg (norm_nonneg _) hC_nn, fun t => ?_⟩
    rw [seminorm_complex_smul_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)
  have h_sum := indexedTestPolyGrowth_finsetSum (fun α t γ => M α γ • T (Ψ t α)) h_term
  simpa only [Finset.sum_apply] using h_sum

omit [DecidableEq ι] in
lemma indexedTestRapidDecay_matrixTransform (M : Matrix ι ι ℂ)
    (T : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℝ] SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t γ => ∑ α : ι, M α γ • T (Ψ t α)) := by
  have h_term : ∀ α : ι, IndexedTestRapidDecay (fun t γ => M α γ • T (Ψ t α)) := fun α => by
    intro γ l d N
    obtain ⟨C, hC_nn, hC⟩ := indexedTestRapidDecay_realCLM T h α l d N
    refine ⟨‖M α γ‖ * C, mul_nonneg (norm_nonneg _) hC_nn, fun t => ?_⟩
    rw [seminorm_complex_smul_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)
  exact indexedTestRapidDecay_finsetSum (fun α t γ => M α γ • T (Ψ t α)) h_term

lemma indexedTestPolyGrowth_lorentzIndexedTest (R : HolomorphicLorentzRep ι) (A : SL2C)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t => lorentzIndexedTest R A (Ψ t)) :=
  indexedTestPolyGrowth_matrixTransform (R.rep A⁻¹)
    ((schwartzLorentzCLM 1 A⁻¹).restrictScalars ℝ) h

lemma indexedTestRapidDecay_lorentzIndexedTest (R : HolomorphicLorentzRep ι) (A : SL2C)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t => lorentzIndexedTest R A (Ψ t)) :=
  indexedTestRapidDecay_matrixTransform (R.rep A⁻¹)
    ((schwartzLorentzCLM 1 A⁻¹).restrictScalars ℝ) h

omit [Fintype ι] [DecidableEq ι] in
def schwartzPTConjRealCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℝ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ where
  toLinearMap :=
    { toFun := schwartzPTConj n
      map_add' := map_add (schwartzPTConj n)
      map_smul' := fun r f => by
        change schwartzPTConj n ((r : ℂ) • f) = (r : ℂ) • schwartzPTConj n f
        rw [map_smulₛₗ, Complex.conj_ofReal] }
  cont := (schwartzPTConj n).continuous

lemma indexedTestPolyGrowth_pctIndexedTest {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t => pctIndexedTest S (Ψ t)) :=
  indexedTestPolyGrowth_matrixTransform (pctMatrix S) (schwartzPTConjRealCLM 1) h

lemma indexedTestRapidDecay_pctIndexedTest {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t => pctIndexedTest S (Ψ t)) :=
  indexedTestRapidDecay_matrixTransform (pctMatrix S) (schwartzPTConjRealCLM 1) h

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_comp_neg
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t => Ψ (-t)) := by
  intro α l d
  obtain ⟨deg, C, hC_nn, hC⟩ := h α l d
  refine ⟨deg, C, hC_nn, fun t => ?_⟩
  simpa [abs_neg] using hC (-t)

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestRapidDecay_comp_neg
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t => Ψ (-t)) := by
  intro α l d N
  obtain ⟨C, hC_nn, hC⟩ := h α l d N
  refine ⟨C, hC_nn, fun t => ?_⟩
  simpa [abs_neg] using hC (-t)

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestRapidDecay_sub
    {Ψ₁ Ψ₂ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h₁ : IndexedTestRapidDecay Ψ₁) (h₂ : IndexedTestRapidDecay Ψ₂) :
    IndexedTestRapidDecay (fun t α => Ψ₁ t α - Ψ₂ t α) := by
  intro α l d N
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := h₁ α l d N
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := h₂ α l d N
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun t => ?_⟩
  have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
  have h_tri := map_sub_le_add (SchwartzMap.seminorm ℝ l d) (Ψ₁ t α) (Ψ₂ t α)
  calc SchwartzMap.seminorm ℝ l d (Ψ₁ t α - Ψ₂ t α) * (1 + |t|) ^ N
      ≤ (SchwartzMap.seminorm ℝ l d (Ψ₁ t α) + SchwartzMap.seminorm ℝ l d (Ψ₂ t α)) *
          (1 + |t|) ^ N := mul_le_mul_of_nonneg_right h_tri ht_nn
    _ = SchwartzMap.seminorm ℝ l d (Ψ₁ t α) * (1 + |t|) ^ N +
          SchwartzMap.seminorm ℝ l d (Ψ₂ t α) * (1 + |t|) ^ N := add_mul _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ t) (hC₂ t)

omit [Fintype ι] [DecidableEq ι] in
def cycleToLastFun {p : ℕ} (j : Fin (p + 1)) (a : Fin (p + 1)) : Fin (p + 1) :=
  if a.val < j.val then a
  else if h : a.val < p then ⟨a.val + 1, by omega⟩
  else j

omit [Fintype ι] [DecidableEq ι] in
lemma eq_cycleToLastFun_of_move_right {p : ℕ} (j : Fin (p + 1))
    (σ : Equiv.Perm (Fin (p + 1)))
    (h_last : σ ⟨j.val + (p - j.val), by omega⟩ = j)
    (h_lt : ∀ a : Fin (p + 1), a.val < j.val → σ a = a)
    (h_mid : ∀ u : Fin (p - j.val),
      σ ⟨j.val + u.val, by omega⟩ = ⟨j.val + 1 + u.val, by omega⟩)
    (a : Fin (p + 1)) :
    σ a = cycleToLastFun j a := by
  dsimp [cycleToLastFun]
  by_cases ha : a.val < j.val
  · rw [ite_eq_left ha]
    exact h_lt a ha
  · rw [ite_eq_right ha]
    by_cases hap : a.val < p
    · rw [dite_eq_left hap]
      let u : Fin (p - j.val) := ⟨a.val - j.val, by omega⟩
      have ha_eq : a = ⟨j.val + u.val, by omega⟩ := by
        ext
        dsimp [u]
        omega
      have hσa : σ a = ⟨j.val + 1 + u.val, by omega⟩ :=
        (congrArg σ ha_eq).trans (h_mid u)
      rw [hσa]
      ext
      dsimp [u]
      omega
    · rw [dite_eq_right hap]
      have ha_lt := a.isLt
      have hj_lt := j.isLt
      have ha_eq : a = ⟨j.val + (p - j.val), by omega⟩ := by
        ext
        dsimp only
        omega
      rw [ha_eq, h_last]

omit [Fintype ι] [DecidableEq ι] in
lemma tsupport_sub_subset_union {E : Type*} [TopologicalSpace E] (f g : E → ℂ) :
    tsupport (fun x => f x - g x) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have hf : f x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
  have hg : g x = 0 := image_eq_zero_of_notMem_tsupport hnot.2
  exact hx (by rw [hf, hg, sub_zero])

theorem norm_indexedChain_sub_rapid_decay_of_oneParticle_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (Ψ Φ Ψ_core Φ_core : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i))
    (hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ i))
    (hΨc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ_core i))
    (hΦc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ_core i))
    (hΨ_tail : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Ψ i t α - Ψ_core i t α))
    (hΦ_tail : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Φ i t α - Φ_core i t α))
    (hsp : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ∀ (j k : Fin r), j.val < k.val → ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        (x₁ ∈ tsupport (Ψ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
          x₁ ∈ tsupport (Φ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ)) →
        x₂ ∈ tsupport (Ψ_core k t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0))
    (hone : ∀ (j : Fin r) (t : ℝ),
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ j t)) =
        wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Φ j t)))
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))‖ *
        (1 + |t|) ^ N ≤ C := by
  rcases r with _ | p
  · refine ⟨0, le_rfl, fun t => ?_⟩
    have h0 : indexedChain ι 0 (fun i => Ψ i t) = indexedChain ι 0 (fun i => Φ i t) := by
      funext γ
      rfl
    rw [h0, sub_self, norm_zero, zero_mul]
  · let r := p + 1
    obtain ⟨C_diff1, hCd1_nn, hCd1⟩ := norm_indexedChain_sub_rapid_decay D.wightman.WData r
      Ψ Ψ_core hΨ_poly hΨc_poly hΨ_tail N
    obtain ⟨C_diff2, hCd2_nn, hCd2⟩ := norm_indexedChain_sub_rapid_decay D.wightman.WData r
      Φ Φ_core hΦ_poly hΦc_poly hΦ_tail N
    obtain ⟨T₀, hT0_pos, hT0_sp⟩ := hsp
    let hyb : ℕ → Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
      fun m i => if i.val < m then Φ_core i else Ψ_core i
    have h_hyb_poly : ∀ (m : ℕ) (i : Fin r), IndexedTestPolyGrowth (hyb m i) := fun m i => by
      dsimp [hyb]
      split_ifs
      · exact hΦc_poly i
      · exact hΨc_poly i
    have h_slot : ∀ j : Fin r, ∃ C_j : ℝ, 0 ≤ C_j ∧ ∀ t : ℝ,
        ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => hyb j.val i t)) -
          wightmanIndexedVec D.wightman.WData r
            (indexedChain ι r (fun i => hyb (j.val + 1) i t))‖ * (1 + |t|) ^ N ≤ C_j := by
      intro j
      obtain ⟨deg1, C1, hC1_nn, hC1⟩ := norm_indexedChain_poly_growth D.wightman.WData r
        (hyb j.val) (h_hyb_poly j.val)
      obtain ⟨deg2, C2, hC2_nn, hC2⟩ := norm_indexedChain_poly_growth D.wightman.WData r
        (hyb (j.val + 1)) (h_hyb_poly (j.val + 1))
      let M_small : ℝ := 1 + max T₀ 1
      have hMs_pos : 0 < M_small := by positivity
      let C_small : ℝ :=
        C1 * M_small ^ (deg1 + N) + C2 * M_small ^ (deg2 + N)
      let tail_diff : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
        Function.update (fun i => hyb j.val (cycleToLastFun j i)) (Fin.last p)
          (fun t α => (Ψ j t α - Ψ_core j t α) - (Φ j t α - Φ_core j t α))
      have h_td_poly : ∀ i : Fin r, IndexedTestPolyGrowth (tail_diff i) := fun i => by
        by_cases hi : i = Fin.last p
        · subst hi
          simpa [tail_diff, Function.update_self] using indexedTestPolyGrowth_sub
            (indexedTestPolyGrowth_of_rapidDecay (hΨ_tail j))
            (indexedTestPolyGrowth_of_rapidDecay (hΦ_tail j))
        · simpa [tail_diff, Function.update_of_ne hi] using
            h_hyb_poly j.val (cycleToLastFun j i)
      have h_td_dec : IndexedTestRapidDecay (tail_diff (Fin.last p)) := by
        simpa [tail_diff, Function.update_self] using
          indexedTestRapidDecay_sub (hΨ_tail j) (hΦ_tail j)
      obtain ⟨C_large, hCl_nn, hCl⟩ := norm_indexedChain_rapid_decay_of_slot D.wightman.WData r
        (Fin.last p) tail_diff h_td_poly h_td_dec N
      refine ⟨max C_small C_large, le_trans (by positivity) (le_max_left _ _), fun t => ?_⟩
      have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
      by_cases ht_lt : |t| < max T₀ 1
      · have h_1t : 1 + |t| ≤ M_small := by dsimp [M_small]; linarith
        have h_1t_nn : 0 ≤ 1 + |t| := by positivity
        calc ‖wightmanIndexedVec D.wightman.WData r
                (indexedChain ι r (fun i => hyb j.val i t)) -
              wightmanIndexedVec D.wightman.WData r
                (indexedChain ι r (fun i => hyb (j.val + 1) i t))‖ * (1 + |t|) ^ N
            ≤ (‖wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb j.val i t))‖ +
                ‖wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb (j.val + 1) i t))‖) * (1 + |t|) ^ N :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht_nn
          _ = ‖wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb j.val i t))‖ * (1 + |t|) ^ N +
                ‖wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb (j.val + 1) i t))‖ * (1 + |t|) ^ N :=
              add_mul _ _ _
          _ ≤ C1 * (1 + |t|) ^ deg1 * (1 + |t|) ^ N +
                C2 * (1 + |t|) ^ deg2 * (1 + |t|) ^ N :=
              add_le_add (mul_le_mul_of_nonneg_right (hC1 t) ht_nn)
                (mul_le_mul_of_nonneg_right (hC2 t) ht_nn)
          _ ≤ C_small := by
              refine add_le_add ?_ ?_
              · calc C1 * (1 + |t|) ^ deg1 * (1 + |t|) ^ N
                    ≤ C1 * M_small ^ deg1 * M_small ^ N := mul_le_mul
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_1t_nn h_1t _) hC1_nn)
                        (pow_le_pow_left₀ h_1t_nn h_1t _) ht_nn (by positivity)
                  _ = C1 * M_small ^ (deg1 + N) := by rw [pow_add]; ring
              · calc C2 * (1 + |t|) ^ deg2 * (1 + |t|) ^ N
                    ≤ C2 * M_small ^ deg2 * M_small ^ N := mul_le_mul
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_1t_nn h_1t _) hC2_nn)
                        (pow_le_pow_left₀ h_1t_nn h_1t _) ht_nn (by positivity)
                  _ = C2 * M_small ^ (deg2 + N) := by rw [pow_add]; ring
          _ ≤ max C_small C_large := le_max_left _ _
      · have ht_ge : max T₀ 1 ≤ |t| := not_lt.mp ht_lt
        have ht_T0 : T₀ ≤ |t| := (le_max_left T₀ 1).trans ht_ge
        let diff_j : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
          Function.update (fun i => hyb j.val i t) j (Ψ_core j t - Φ_core j t)
        have h_diff_eq :
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => hyb j.val i t)) -
              wightmanIndexedVec D.wightman.WData r
                (indexedChain ι r (fun i => hyb (j.val + 1) i t)) =
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r diff_j) := by
          have h_lhs_upd : (fun i => hyb j.val i t) =
              Function.update (fun i => hyb j.val i t) j (Ψ_core j t) := by
            ext i α x
            by_cases hi : i = j
            · subst hi; simp [hyb]
            · simp [Function.update_of_ne hi]
          have h_rhs_upd : (fun i => hyb (j.val + 1) i t) =
              Function.update (fun i => hyb j.val i t) j (Φ_core j t) := by
            ext i α x
            by_cases hi : i = j
            · subst hi; simp [hyb]
            · have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
              have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
              simp [hyb, hiff, Function.update_of_ne hi]
          rw [h_lhs_upd, h_rhs_upd, ← wightmanIndexedVec_indexedChain_update_sub]
        have h_sp_j : ∀ u : Fin (p - j.val), ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
            x₁ ∈ tsupport (diff_j j α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
            x₂ ∈ tsupport (diff_j ⟨j.val + 1 + u.val, by omega⟩ α₂ :
              (Fin 1 → Fin 4 → ℝ) → ℂ) →
            is_spacelike (x₁ 0 - x₂ 0) := by
          intro u α₁ α₂ x₁ x₂ hx₁ hx₂
          have hne : (⟨j.val + 1 + u.val, by omega⟩ : Fin r) ≠ j := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          have hnot_lt : ¬(j.val + 1 + u.val < j.val) := by omega
          have hx₁' : x₁ ∈ tsupport (Ψ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
              x₁ ∈ tsupport (Φ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
            dsimp [diff_j] at hx₁
            rw [Function.update_self] at hx₁
            exact tsupport_sub_subset_union _ _ hx₁
          have hx₂' : x₂ ∈ tsupport (Ψ_core ⟨j.val + 1 + u.val, by omega⟩ t α₂ :
              (Fin 1 → Fin 4 → ℝ) → ℂ) := by
            dsimp [diff_j] at hx₂
            rw [Function.update_of_ne hne] at hx₂
            simpa [hyb, hnot_lt] using hx₂
          exact hT0_sp t ht_T0 j ⟨j.val + 1 + u.val, by omega⟩
            (by dsimp; omega) α₁ α₂ x₁ x₂ hx₁' hx₂'
        obtain ⟨σ, ⟨hσ_last, hσ_lt, hσ_mid, _⟩, h_mv⟩ :=
          wightmanIndexedVec_indexedChain_move_right D.wightman.WData D.locality r diff_j j
            (p - j.val) (by omega) h_sp_j
        have h_η_norm : ‖η ^ (p - j.val)‖ = 1 := by
          rw [norm_pow]
          rcases D.mode.hη with h1 | h1 <;> simp [h1]
        let base_j : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
          Function.update (fun i => hyb j.val (cycleToLastFun j i) t) (Fin.last p) (Ψ j t - Φ j t)
        have h_perm_eq : (diff_j ∘ σ) =
            Function.update base_j (Fin.last p) (Ψ_core j t - Φ_core j t) := by
          ext i α x
          have hσ_eq := eq_cycleToLastFun_of_move_right j σ hσ_last hσ_lt hσ_mid i
          by_cases hi : i = Fin.last p
          · subst hi
            have hc_last : cycleToLastFun j (Fin.last p) = j := by
              dsimp [cycleToLastFun]
              have h1 : ¬(p < j.val) := by omega
              have h2 : ¬(p < p) := lt_irrefl p
              rw [ite_eq_right h1, dite_eq_right h2]
            rw [Function.comp_apply, hσ_eq, hc_last]
            simp [diff_j, Function.update_self]
          · have hc_ne : cycleToLastFun j i ≠ j := by
              dsimp [cycleToLastFun]
              split_ifs with h1 h2
              · intro h
                have hv := congrArg Fin.val h
                omega
              · intro h
                have hv := congrArg Fin.val h
                simp at hv
                omega
              · exfalso
                apply hi
                ext
                simp only [Fin.val_last]
                omega
            rw [Function.comp_apply, hσ_eq, Function.update_of_ne hi]
            simp [diff_j, base_j, Function.update_of_ne hi, Function.update_of_ne hc_ne]
        have h_last_sub : Ψ_core j t - Φ_core j t =
            (Ψ j t - Φ j t) - (fun α => (Ψ j t α - Ψ_core j t α) - (Φ j t α - Φ_core j t α)) := by
          ext α x
          simp only [Pi.sub_apply, _root_.sub_apply]
          ring
        have h_zero_main :
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r base_j) = 0 := by
          have h_tail_zero : wightmanIndexedVec D.wightman.WData 1
              (indexedChain ι 1 (fun u => base_j (Fin.natAdd p u))) = (0 : ℂ) • D.vacuum := by
            rw [zero_smul]
            have h_base_last : (fun u : Fin 1 => base_j (Fin.natAdd p u)) =
                fun _ => Ψ j t - Φ j t := by
              ext u α x
              have hu : (Fin.natAdd p u : Fin (p + 1)) = Fin.last p := by
                ext
                rw [Subsingleton.elim u 0]
                simp
              rw [hu]
              simp [base_j, Function.update_self]
            rw [h_base_last]
            have h_sub_w :
                wightmanIndexedVec D.wightman.WData 1
                  (indexedChain ι 1 (fun _ => Ψ j t - Φ j t)) =
                wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ j t)) -
                wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Φ j t)) := by
              rw [wightmanIndexedVec_one_eq_sum, wightmanIndexedVec_one_eq_sum,
                wightmanIndexedVec_one_eq_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun γ _ => map_sub _ _ _
            rw [h_sub_w, hone j t, sub_self]
          have h_con := wightmanIndexedVec_indexedChain_contract_right D.wightman.WData p 1
            base_j h_tail_zero
          rw [zero_smul] at h_con
          exact h_con
        have h_eq_tail :
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r (diff_j ∘ σ)) =
            -(wightmanIndexedVec D.wightman.WData r
              (indexedChain ι r (fun i => tail_diff i t))) := by
          have h_upd_tail : Function.update base_j (Fin.last p)
              (fun α => (Ψ j t α - Ψ_core j t α) - (Φ j t α - Φ_core j t α)) =
              fun i => tail_diff i t := by
            ext i α x
            by_cases hi : i = Fin.last p
            · subst hi
              simp [tail_diff, Function.update_self]
            · simp [tail_diff, base_j, Function.update_of_ne hi]
          have h_base_id : Function.update base_j (Fin.last p) (Ψ j t - Φ j t) = base_j := by
            ext i α x
            by_cases hi : i = Fin.last p
            · subst hi; simp [base_j, Function.update_self]
            · simp [Function.update_of_ne hi]
          rw [h_perm_eq, h_last_sub, wightmanIndexedVec_indexedChain_update_sub, h_base_id,
            h_zero_main, zero_sub, h_upd_tail]
        calc ‖wightmanIndexedVec D.wightman.WData r
                (indexedChain ι r (fun i => hyb j.val i t)) -
              wightmanIndexedVec D.wightman.WData r
                (indexedChain ι r (fun i => hyb (j.val + 1) i t))‖ * (1 + |t|) ^ N
            = ‖η ^ (p - j.val) •
                  wightmanIndexedVec D.wightman.WData r (indexedChain ι r (diff_j ∘ σ))‖ *
                (1 + |t|) ^ N := by
              rw [h_diff_eq, h_mv]
          _ = ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => tail_diff i t))‖ *
                (1 + |t|) ^ N := by
              rw [norm_smul, h_η_norm, one_mul, h_eq_tail, norm_neg]
          _ ≤ C_large := hCl t
          _ ≤ max C_small C_large := le_max_right _ _
    choose C_j hCj_nn hCj_bd using h_slot
    let C_core : ℝ := ∑ j : Fin r, C_j j
    refine ⟨C_diff1 + C_core + C_diff2,
      add_nonneg (add_nonneg hCd1_nn (Finset.sum_nonneg fun j _ => hCj_nn j)) hCd2_nn,
      fun t => ?_⟩
    have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
    have h0 : (fun i => hyb 0 i t) = fun i => Ψ_core i t := by
      ext i α x; simp [hyb]
    have hr_end : (fun i => hyb r i t) = fun i => Φ_core i t := by
      ext i α x; simp [hyb, i.isLt]
    have h_tel :
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t)) =
        ∑ m ∈ Finset.range r,
          (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => hyb m i t)) -
            wightmanIndexedVec D.wightman.WData r
              (indexedChain ι r (fun i => hyb (m + 1) i t))) := by
      rw [Finset.sum_range_sub', h0, hr_end]
    have h_core_bd :
        ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖ *
          (1 + |t|) ^ N ≤ C_core := by
      rw [h_tel]
      calc ‖∑ m ∈ Finset.range r,
              (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => hyb m i t)) -
                wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb (m + 1) i t)))‖ * (1 + |t|) ^ N
          ≤ (∑ m ∈ Finset.range r,
              ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => hyb m i t)) -
                wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb (m + 1) i t))‖) * (1 + |t|) ^ N :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) ht_nn
        _ = ∑ j : Fin r,
              ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => hyb j.val i t)) -
                wightmanIndexedVec D.wightman.WData r
                  (indexedChain ι r (fun i => hyb (j.val + 1) i t))‖ * (1 + |t|) ^ N := by
            rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
        _ ≤ C_core := Finset.sum_le_sum fun j _ => hCj_bd j t
    have h_split :
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) =
        (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t))) +
        (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))) -
        (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))) := by
      abel
    have h_tri :
        ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))‖ ≤
        ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t))‖ +
        ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖ +
        ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖ := by
      rw [h_split]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))‖ *
            (1 + |t|) ^ N
        ≤ (‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t))‖ +
            ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖ +
            ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖) *
            (1 + |t|) ^ N := mul_le_mul_of_nonneg_right h_tri ht_nn
      _ = ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t))‖ *
              (1 + |t|) ^ N +
            ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_core i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖ *
              (1 + |t|) ^ N +
            ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_core i t))‖ *
              (1 + |t|) ^ N := by ring
      _ ≤ C_diff1 + C_core + C_diff2 := add_le_add (add_le_add (hCd1 t) h_core_bd) (hCd2 t)

lemma tendsto_indexedChain_sub_zero_of_oneParticle_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (Ψ Φ Ψ_core Φ_core : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i))
    (hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ i))
    (hΨc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ_core i))
    (hΦc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ_core i))
    (hΨ_tail : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Ψ i t α - Ψ_core i t α))
    (hΦ_tail : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Φ i t α - Φ_core i t α))
    (hsp : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ∀ (j k : Fin r), j.val < k.val → ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        (x₁ ∈ tsupport (Ψ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
          x₁ ∈ tsupport (Φ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ)) →
        x₂ ∈ tsupport (Ψ_core k t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0))
    (hone : ∀ (j : Fin r) (t : ℝ),
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ j t)) =
        wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Φ j t)))
    {F : Filter ℝ} (hF : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0)) :
    Tendsto (fun t : ℝ =>
      wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))) F (𝓝 0) := by
  obtain ⟨C, _, hC_bd⟩ := norm_indexedChain_sub_rapid_decay_of_oneParticle_eq D r Ψ Φ
    Ψ_core Φ_core hΨ_poly hΦ_poly hΨc_poly hΦc_poly hΨ_tail hΦ_tail hsp hone 1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hF.const_mul C)
    (fun t => norm_nonneg _) (fun t => ?_))
  have ht_pos : 0 < 1 + |t| := by positivity
  exact (le_mul_inv_iff₀ ht_pos).mpr (by simpa [pow_one] using hC_bd t)

omit [Fintype ι] [DecidableEq ι] in
lemma is_spacelike_of_cone_bounds
    {V₁ V₂ : Set (Fin 3 → ℝ)} {d_sep R₁ R₂ t : ℝ}
    (ht : 1 ≤ |t|) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hgap : R₁ + R₂ < d_sep - (R₁ + R₂))
    (h_sep : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, d_sep ≤ ‖v₁ - v₂‖)
    {x₁ x₂ : Fin 4 → ℝ}
    (hx₁t : |x₁ 0 - t| ≤ R₁ * |t|)
    (hx₁s : ∃ v₁ ∈ V₁, ‖spatialPart x₁ - t • v₁‖ ≤ R₁ * |t|)
    (hx₂t : |x₂ 0 - t| ≤ R₂ * |t|)
    (hx₂s : ∃ v₂ ∈ V₂, ‖spatialPart x₂ - t • v₂‖ ≤ R₂ * |t|) :
    is_spacelike (x₁ - x₂) := by
  rcases hx₁s with ⟨v₁, hv₁, hx₁sp⟩
  rcases hx₂s with ⟨v₂, hv₂, hx₂sp⟩
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have h_time_le : |x₁ 0 - x₂ 0| ≤ (R₁ + R₂) * |t| := by
    have htri : |x₁ 0 - x₂ 0| ≤ |x₁ 0 - t| + |x₂ 0 - t| := by
      have heq : x₁ 0 - x₂ 0 = (x₁ 0 - t) - (x₂ 0 - t) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  have h_sp_ge : (d_sep - (R₁ + R₂)) * |t| ≤ ‖spatialPart x₁ - spatialPart x₂‖ := by
    have hv := h_sep v₁ hv₁ v₂ hv₂
    have htv : d_sep * |t| ≤ ‖t • v₁ - t • v₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      calc d_sep * |t| = |t| * d_sep := mul_comm _ _
        _ ≤ |t| * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_left hv ht_pos.le
    have htri : ‖t • v₁ - t • v₂‖ ≤
        ‖spatialPart x₁ - t • v₁‖ + ‖spatialPart x₁ - spatialPart x₂‖ +
          ‖spatialPart x₂ - t • v₂‖ := by
      have heq : t • v₁ - t • v₂ =
          -(spatialPart x₁ - t • v₁) + (spatialPart x₁ - spatialPart x₂) +
            (spatialPart x₂ - t • v₂) := by abel
      rw [heq]
      calc ‖-(spatialPart x₁ - t • v₁) + (spatialPart x₁ - spatialPart x₂) +
              (spatialPart x₂ - t • v₂)‖
          ≤ ‖-(spatialPart x₁ - t • v₁) + (spatialPart x₁ - spatialPart x₂)‖ +
              ‖spatialPart x₂ - t • v₂‖ := norm_add_le _ _
        _ ≤ (‖-(spatialPart x₁ - t • v₁)‖ + ‖spatialPart x₁ - spatialPart x₂‖) +
              ‖spatialPart x₂ - t • v₂‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by rw [norm_neg]
    linarith
  have h_gap_t : (R₁ + R₂) * |t| < (d_sep - (R₁ + R₂)) * |t| :=
    mul_lt_mul_of_pos_right hgap ht_pos
  have h_time_sq : (x₁ 0 - x₂ 0) ^ 2 ≤ ((R₁ + R₂) * |t|) ^ 2 := by
    rw [← sq_abs (x₁ 0 - x₂ 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h_time_le 2
  have h_strict_sq : ((R₁ + R₂) * |t|) ^ 2 < ((d_sep - (R₁ + R₂)) * |t|) ^ 2 := by
    have h_nn : 0 ≤ (R₁ + R₂) * |t| := mul_nonneg (add_nonneg hR₁ hR₂) ht_pos.le
    nlinarith
  have h_sp_sq : ((d_sep - (R₁ + R₂)) * |t|) ^ 2 ≤ ‖spatialPart (x₁ - x₂)‖ ^ 2 := by
    have h_eq : spatialPart (x₁ - x₂) = spatialPart x₁ - spatialPart x₂ := by
      ext j; simp [spatialPart]
    rw [h_eq]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) ht_pos.le) h_sp_ge 2
  have h_eucl := sum_sq_fin3_ge_pi_norm_sq (spatialPart (x₁ - x₂))
  have hm_eq : minkowskiInner (x₁ - x₂) (x₁ - x₂) =
      (x₁ 0 - x₂ 0) ^ 2 -
        (spatialPart (x₁ - x₂) 0 ^ 2 + spatialPart (x₁ - x₂) 1 ^ 2 +
          spatialPart (x₁ - x₂) 2 ^ 2) := by
    rw [minkowskiInner_explicit]
    simp [spatialPart]
    ring
  unfold is_spacelike
  rw [hm_eq]
  linarith

end QuasiLocalChainEquivalence

section WaveOperatorIntertwining

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma exists_mem_tsupport_of_mem_tsupport_finsetSum
    {κ E : Type*} [Fintype κ] [TopologicalSpace E]
    (f : κ → E → ℂ) {x : E}
    (hx : x ∈ tsupport (fun y : E => ∑ a : κ, f a y)) :
    ∃ a : κ, x ∈ tsupport (f a) := by
  by_contra h_none
  push Not at h_none
  let K : Set E := ⋃ a : κ, tsupport (f a)
  have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun a => isClosed_tsupport (f a)
  have h_sub : Function.support (fun y : E => ∑ a : κ, f a y) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    refine Finset.sum_eq_zero fun a _ => ?_
    refine image_eq_zero_of_notMem_tsupport fun hmem => hyK ?_
    exact Set.mem_iUnion.mpr ⟨a, hmem⟩
  have hxK : x ∈ K := closure_minimal h_sub hK_closed hx
  rw [Set.mem_iUnion] at hxK
  obtain ⟨a, ha⟩ := hxK
  exact h_none a ha

lemma tsupport_lorentzIndexedTest_subset
    (R : HolomorphicLorentzRep ι) (A : SL2C)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (γ : ι) {x : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ tsupport (lorentzIndexedTest R A Ψ γ : (Fin 1 → Fin 4 → ℝ) → ℂ)) :
    ∃ α : ι, lorentzEquiv 1 A⁻¹ x ∈ tsupport (Ψ α : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
  by_contra h_none
  push Not at h_none
  let K : Set (Fin 1 → Fin 4 → ℝ) :=
    ⋃ α : ι, (lorentzEquiv 1 A⁻¹) ⁻¹' tsupport (Ψ α : (Fin 1 → Fin 4 → ℝ) → ℂ)
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun α =>
      (isClosed_tsupport _).preimage (lorentzEquiv 1 A⁻¹).continuous
  have h_sub : Function.support
      (lorentzIndexedTest R A Ψ γ : (Fin 1 → Fin 4 → ℝ) → ℂ) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    dsimp [lorentzIndexedTest]
    rw [schwartzMap_sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, schwartzLorentzCLM_apply]
    have hmem : lorentzEquiv 1 A⁻¹ y ∉ tsupport (Ψ α : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
      intro hmem
      exact hyK (Set.mem_iUnion.mpr ⟨α, hmem⟩)
    have h_arg : (fun i : Fin 1 => (lorentzOfSL2C A⁻¹).mulVec (y i)) = lorentzEquiv 1 A⁻¹ y := rfl
    rw [h_arg, image_eq_zero_of_notMem_tsupport hmem, mul_zero]
  have hxK : x ∈ K := closure_minimal h_sub hK_closed hx
  rw [Set.mem_iUnion] at hxK
  obtain ⟨α, hα⟩ := hxK
  exact h_none α hα

lemma tsupport_pctIndexedTest_subset
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (Ψ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (μ : ι) {x : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ tsupport (pctIndexedTest S Ψ μ : (Fin 1 → Fin 4 → ℝ) → ℂ)) :
    ∃ α : ι, -x ∈ tsupport (Ψ α : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
  by_contra h_none
  push Not at h_none
  let K : Set (Fin 1 → Fin 4 → ℝ) :=
    ⋃ α : ι, Neg.neg ⁻¹' tsupport (Ψ α : (Fin 1 → Fin 4 → ℝ) → ℂ)
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun α => (isClosed_tsupport _).preimage continuous_neg
  have h_sub : Function.support (pctIndexedTest S Ψ μ : (Fin 1 → Fin 4 → ℝ) → ℂ) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    dsimp [pctIndexedTest]
    rw [schwartzMap_sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, schwartzPTConj_apply]
    have hmem : -y ∉ tsupport (Ψ α : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
      intro hmem
      exact hyK (Set.mem_iUnion.mpr ⟨α, hmem⟩)
    rw [image_eq_zero_of_notMem_tsupport hmem, star_zero, mul_zero]
  have hxK : x ∈ K := closure_minimal h_sub hK_closed hx
  rw [Set.mem_iUnion] at hxK
  obtain ⟨α, hα⟩ := hxK
  exact h_none α hα

omit [Fintype ι] [DecidableEq ι] in
lemma exists_pairwise_velocitySep {m : ℝ} (hm : 0 < m)
    {r : ℕ} (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    ∃ d_sep : ℝ, 0 < d_sep ∧
      ∀ (i j : Fin r), i ≠ j →
        ∀ v₁ ∈ velocitySupport m (f i), ∀ v₂ ∈ velocitySupport m (f j), d_sep ≤ ‖v₁ - v₂‖ := by
  rcases r with _ | k
  · exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  · let d_of : Fin (k + 1) × Fin (k + 1) → ℝ := fun ij =>
      if hij : ij.1 ≠ ij.2 then (exists_pos_sep_of_velocityDisjoint hm (hf hij)).choose else 1
    have hd_pos : ∀ ij : Fin (k + 1) × Fin (k + 1), 0 < d_of ij := fun ij => by
      dsimp [d_of]
      by_cases hij : ij.1 ≠ ij.2
      · rw [dite_eq_left hij]
        exact (exists_pos_sep_of_velocityDisjoint hm (hf hij)).choose_spec.1
      · rw [dite_eq_right hij]
        exact zero_lt_one
    let d_sep : ℝ := Finset.univ.inf' Finset.univ_nonempty d_of
    refine ⟨d_sep, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ => hd_pos ij, ?_⟩
    intro i j hij v₁ hv₁ v₂ hv₂
    have h1 : d_sep ≤ d_of (i, j) := Finset.inf'_le d_of (Finset.mem_univ _)
    have h_eq : d_of (i, j) = (exists_pos_sep_of_velocityDisjoint hm (hf hij)).choose := by
      dsimp [d_of]
      exact dite_eq_left hij
    rw [h_eq] at h1
    exact h1.trans
      ((exists_pos_sep_of_velocityDisjoint hm (hf hij)).choose_spec.2 v₁ hv₁ v₂ hv₂)

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_velocityVec {m : ℝ} (hm : 0 < m) : Continuous (velocityVec m) := by
  have h_inv : Continuous (fun p : Fin 3 → ℝ => (massShellEnergy m p)⁻¹) :=
    (continuous_massShellEnergy m).inv₀ fun p => (massShellEnergy_pos hm p).ne'
  exact h_inv.smul continuous_id

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_massShellBoost_prod (m : ℝ) :
    Continuous (fun q : SL2C × (Fin 3 → ℝ) => massShellBoost m q.1 q.2) := by
  refine continuous_pi fun j => ?_
  dsimp [massShellBoost, Matrix.mulVec, dotProduct]
  refine continuous_finsetSum Finset.univ fun ν _ => ?_
  exact ((continuous_lorentzOfSL2C_entry j.succ ν).comp continuous_fst).mul
    ((continuous_apply ν).comp ((continuous_massShellVec m).comp continuous_snd))

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_massShellBoost_comp {α : Type*} [TopologicalSpace α]
    {m : ℝ} {g : α → SL2C} {p : α → Fin 3 → ℝ}
    (hg : Continuous g) (hp : Continuous p) :
    Continuous (fun a : α => massShellBoost m (g a) (p a)) := by
  refine continuous_pi fun j => ?_
  dsimp [massShellBoost, Matrix.mulVec, dotProduct]
  refine continuous_finsetSum Finset.univ fun ν _ => ?_
  exact ((continuous_lorentzOfSL2C_entry j.succ ν).comp hg).mul
    ((continuous_apply ν).comp ((continuous_massShellVec m).comp hp))

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_sl2cUpper : Continuous (fun z : ℂ => (⟨!![1, z; (0 : ℂ), 1],
    sl2c_upper_det_u z⟩ : SL2C)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_sl2cLower : Continuous (fun z : ℂ => (⟨!![1, (0 : ℂ); z, 1],
    sl2c_lower_det_l z⟩ : SL2C)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

lemma wightmanIndexedVec_one_pct_eq_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (s : Fin P.mode.ν) (f : SmoothWavepacket) (t t' : ℝ) :
    wightmanIndexedVec P.wightman.WData 1
        (indexedChain ι 1 (fun _ =>
          pctIndexedTest S (haagRuelleIndexedTest P.toIsolatedMassShellData s f t))) =
      wightmanIndexedVec P.wightman.WData 1
        (indexedChain ι 1 (fun _ γ => ∑ s' : Fin P.mode.ν,
          haagRuelleIndexedTest P.toIsolatedMassShellData s'
            (pctModeWavepacket P.modeData s' s f) t' γ)) := by
  let D := P.toIsolatedMassShellData
  have hL : P.pctEquiv hε (haagRuelleVacCreate D s f t) =
      wightmanIndexedVec D.wightman.WData 1
        (indexedChain ι 1 (fun _ => pctIndexedTest S (haagRuelleIndexedTest D s f t))) := by
    have h_vac_eq : haagRuelleVacCreate D s f t =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ => haagRuelleIndexedTest D s f t)) := rfl
    rw [h_vac_eq]
    have h_pct := wightmanPCTEquiv_indexedChain D.wightman.WData D.wightman.poincare
      D.wightman.toWightmanAxioms.wightmanPCT hε 1 (fun _ => haagRuelleIndexedTest D s f t)
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul] at h_pct
    exact h_pct
  have hR : (∑ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (pctModeWavepacket P.modeData s' s f) t') =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ γ =>
        ∑ s' : Fin P.mode.ν, haagRuelleIndexedTest D s'
          (pctModeWavepacket P.modeData s' s f) t' γ)) := by
    have h_each : ∀ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (pctModeWavepacket P.modeData s' s f) t' =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ =>
            haagRuelleIndexedTest D s' (pctModeWavepacket P.modeData s' s f) t')) := fun _ => rfl
    simp_rw [h_each, wightmanIndexedVec_one_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← map_sum]
  rw [← hL, ← hR]
  exact pct_haagRuelleVacCreate P hε s f t t'

lemma wightmanIndexedVec_one_lorentz_eq_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (s : Fin P.mode.ν) (f : SmoothWavepacket) (t t' : ℝ) :
    wightmanIndexedVec P.wightman.WData 1
        (indexedChain ι 1 (fun _ =>
          lorentzIndexedTest R A (haagRuelleIndexedTest P.toIsolatedMassShellData s f t))) =
      wightmanIndexedVec P.wightman.WData 1
        (indexedChain ι 1 (fun _ γ => ∑ s' : Fin P.mode.ν,
          haagRuelleIndexedTest P.toIsolatedMassShellData s'
            (lorentzModeWavepacket P.modeData A s' s f) t' γ)) := by
  let D := P.toIsolatedMassShellData
  have hL : P.lorentzEquiv A (haagRuelleVacCreate D s f t) =
      wightmanIndexedVec D.wightman.WData 1
        (indexedChain ι 1 (fun _ =>
          lorentzIndexedTest R A (haagRuelleIndexedTest D s f t))) := by
    have h_vac_eq : haagRuelleVacCreate D s f t =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ => haagRuelleIndexedTest D s f t)) := rfl
    rw [h_vac_eq]
    exact wightmanSpinorLorentz_indexedChain D.wightman.WData D.wightman.poincare A 1
      (fun _ => haagRuelleIndexedTest D s f t)
  have hR : (∑ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (lorentzModeWavepacket P.modeData A s' s f) t') =
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ γ =>
        ∑ s' : Fin P.mode.ν, haagRuelleIndexedTest D s'
          (lorentzModeWavepacket P.modeData A s' s f) t' γ)) := by
    have h_each : ∀ s' : Fin P.mode.ν,
        haagRuelleVacCreate D s' (lorentzModeWavepacket P.modeData A s' s f) t' =
        wightmanIndexedVec D.wightman.WData 1
          (indexedChain ι 1 (fun _ =>
            haagRuelleIndexedTest D s' (lorentzModeWavepacket P.modeData A s' s f) t')) :=
      fun _ => rfl
    simp_rw [h_each, wightmanIndexedVec_one_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← map_sum]
  rw [← hL, ← hR]
  exact lorentz_haagRuelleVacCreate P A s f t t'

lemma pct_haagRuelleLimit
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η)
    {F_src F_dst : Filter ℝ} [F_src.NeBot]
    (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F_src (𝓝 0))
    (h_neg : Tendsto Neg.neg F_src F_dst)
    (L_src L_dst : ∀ (r : ℕ), (Fin r → Fin P.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → P.Hilbert)
    (hL_src : ∀ r s f hf, Tendsto (haagRuelleChainVec P.toIsolatedMassShellData r s f)
      F_src (𝓝 (L_src r s f hf)))
    (hL_dst : ∀ r s f hf, Tendsto (haagRuelleChainVec P.toIsolatedMassShellData r s f)
      F_dst (𝓝 (L_dst r s f hf)))
    (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    P.pctEquiv hε (L_src r s f hf) =
      (η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin P.mode.ν,
          L_dst r s' (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i))
            (fun _ _ hij => velocityDisjoint_pctModeWavepacket P.modeData _ _ _ _ (hf hij)) := by
  let D := P.toIsolatedMassShellData
  obtain ⟨d_sep, hd_pos, h_sep⟩ := exists_pairwise_velocitySep D.hm f hf
  let r_cone : ℝ := d_sep / 6
  have hr_cone : 0 < r_cone := by positivity
  let Ψ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun i t => pctIndexedTest S (haagRuelleIndexedTest D (s i) (f i) t)
  let Ψ_core : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun i t => pctIndexedTest S (haagRuelleCoreIndexedTest D (s i) (f i) r_cone hr_cone t)
  let Φ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t γ =>
    ∑ b : Fin P.mode.ν, haagRuelleIndexedTest D b
      (pctModeWavepacket P.modeData b (s i) (f i)) (-t) γ
  let Φ_core : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t γ =>
    ∑ b : Fin P.mode.ν, haagRuelleCoreIndexedTest D b
      (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t) γ
  have hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i) := fun i =>
    indexedTestPolyGrowth_pctIndexedTest S (indexedTestPolyGrowth_haagRuelle D (s i) (f i))
  have hΨc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ_core i) := fun i =>
    indexedTestPolyGrowth_pctIndexedTest S
      (indexedTestPolyGrowth_haagRuelleCore D (s i) (f i) r_cone hr_cone)
  have hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ i) := fun i =>
    indexedTestPolyGrowth_finsetSum (fun b t => haagRuelleIndexedTest D b
      (pctModeWavepacket P.modeData b (s i) (f i)) (-t))
      fun b => indexedTestPolyGrowth_comp_neg
        (indexedTestPolyGrowth_haagRuelle D b (pctModeWavepacket P.modeData b (s i) (f i)))
  have hΦc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ_core i) := fun i =>
    indexedTestPolyGrowth_finsetSum (fun b t => haagRuelleCoreIndexedTest D b
      (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t))
      fun b => indexedTestPolyGrowth_comp_neg
        (indexedTestPolyGrowth_haagRuelleCore D b
          (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone)
  have hΨ_tail : ∀ i : Fin r,
      IndexedTestRapidDecay (fun t α => Ψ i t α - Ψ_core i t α) := fun i => by
    have h_eq : (fun t α => Ψ i t α - Ψ_core i t α) = fun t =>
        pctIndexedTest S (haagRuelleTailIndexedTest D (s i) (f i) r_cone hr_cone t) := by
      ext t α x
      dsimp [Ψ, Ψ_core]
      rw [pctIndexedTest_sub]
      congr 1
    rw [h_eq]
    exact indexedTestRapidDecay_pctIndexedTest S
      (indexedTestRapidDecay_haagRuelleTail D (s i) (f i) r_cone hr_cone)
  have hΦ_tail : ∀ i : Fin r,
      IndexedTestRapidDecay (fun t α => Φ i t α - Φ_core i t α) := fun i => by
    have h_eq : (fun t α => Φ i t α - Φ_core i t α) = fun t γ =>
        ∑ b : Fin P.mode.ν, haagRuelleTailIndexedTest D b
          (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t) γ := by
      ext t γ x
      dsimp [Φ, Φ_core]
      rw [schwartzMap_sum_apply, _root_.sub_apply, schwartzMap_sum_apply, schwartzMap_sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← _root_.sub_apply, haagRuelleIndexedTest_sub_core]
    rw [h_eq]
    exact indexedTestRapidDecay_finsetSum (fun b t => haagRuelleTailIndexedTest D b
      (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t))
      fun b => indexedTestRapidDecay_comp_neg (indexedTestRapidDecay_haagRuelleTail D b
        (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone)
  have h_cone_pct : ∀ (i : Fin r) (t : ℝ), 1 ≤ |t| → ∀ (α : ι) (x : Fin 1 → Fin 4 → ℝ),
      (x ∈ tsupport (Ψ_core i t α : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
        x ∈ tsupport (Φ_core i t α : (Fin 1 → Fin 4 → ℝ) → ℂ)) →
      |x 0 0 - (-t)| ≤ r_cone * |-t| ∧
        ∃ v ∈ velocitySupport m (f i), ‖spatialPart (x 0) - (-t) • v‖ ≤ r_cone * |-t| := by
    intro i t ht α x hx
    rcases hx with hxΨ | hxΦ
    · obtain ⟨β, hβ⟩ := tsupport_pctIndexedTest_subset S _ α hxΨ
      have hcore := tsupport_timeModCoreTestFn_subset D.hm
        (dualModeWavepacket D (s i) β (f i)) _ _ _ r_cone hr_cone t hβ
      obtain ⟨ht_bd, v, hv, hsp_bd⟩ := tsupport_velocityConeCutoff_large_time D.hm
        (dualModeWavepacket D (s i) β (f i)) r_cone hr_cone ht hcore
      have h_t_neg : |x 0 0 - (-t)| ≤ r_cone * |-t| := by
        rw [abs_neg t]
        have h_eq : x 0 0 - (-t) = -((-x) 0 0 - t) := by
          simp only [Pi.neg_apply]
          ring
        rw [h_eq, abs_neg]
        exact ht_bd
      have h_sp_neg : ‖spatialPart (x 0) - (-t) • v‖ ≤ r_cone * |-t| := by
        rw [abs_neg t]
        have h_eq : spatialPart (x 0) - (-t) • v = -(spatialPart ((-x) 0) - t • v) := by
          ext j
          simp [spatialPart]
          ring
        rw [h_eq, norm_neg]
        exact hsp_bd
      exact ⟨h_t_neg, v, velocitySupport_dualModeWavepacket_subset D (s i) β (f i) hv, h_sp_neg⟩
    · have h_sum_fn :
          (⇑(∑ b : Fin P.mode.ν, haagRuelleCoreIndexedTest D b
              (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t) α) :
            (Fin 1 → Fin 4 → ℝ) → ℂ) =
          fun y : Fin 1 → Fin 4 → ℝ => ∑ b : Fin P.mode.ν,
            (haagRuelleCoreIndexedTest D b
              (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t) α :
              (Fin 1 → Fin 4 → ℝ) → ℂ) y := by
        ext y
        rw [schwartzMap_sum_apply]
      have h_sum : x ∈ tsupport (fun y : Fin 1 → Fin 4 → ℝ => ∑ b : Fin P.mode.ν,
          (haagRuelleCoreIndexedTest D b
            (pctModeWavepacket P.modeData b (s i) (f i)) r_cone hr_cone (-t) α :
            (Fin 1 → Fin 4 → ℝ) → ℂ) y) := by
        dsimp [Φ_core] at hxΦ
        rwa [h_sum_fn] at hxΦ
      obtain ⟨b, hb⟩ := exists_mem_tsupport_of_mem_tsupport_finsetSum _ h_sum
      have hcore := tsupport_timeModCoreTestFn_subset D.hm
        (dualModeWavepacket D b α (pctModeWavepacket P.modeData b (s i) (f i)))
        _ _ _ r_cone hr_cone (-t) hb
      have ht_neg : 1 ≤ |-t| := by rwa [abs_neg]
      obtain ⟨ht_bd, v, hv, hsp_bd⟩ := tsupport_velocityConeCutoff_large_time D.hm
        (dualModeWavepacket D b α (pctModeWavepacket P.modeData b (s i) (f i)))
        r_cone hr_cone ht_neg hcore
      have hv_pct := velocitySupport_dualModeWavepacket_subset D b α
        (pctModeWavepacket P.modeData b (s i) (f i)) hv
      obtain ⟨p, hp, rfl⟩ := hv_pct
      exact ⟨ht_bd, velocityVec m p,
        ⟨p, tsupport_pctModeWavepacket_subset P.modeData b (s i) (f i) hp, rfl⟩, hsp_bd⟩
  have hsp : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ∀ (j k : Fin r), j.val < k.val → ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        (x₁ ∈ tsupport (Ψ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
          x₁ ∈ tsupport (Φ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ)) →
        x₂ ∈ tsupport (Ψ_core k t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0) := by
    refine ⟨1, zero_lt_one, fun t ht j k hjk α₁ α₂ x₁ x₂ hx₁ hx₂ => ?_⟩
    obtain ⟨hx₁t, hx₁s⟩ := h_cone_pct j t ht α₁ x₁ hx₁
    obtain ⟨hx₂t, hx₂s⟩ := h_cone_pct k t ht α₂ x₂ (Or.inl hx₂)
    have hgap : r_cone + r_cone < d_sep - (r_cone + r_cone) := by
      dsimp [r_cone]
      linarith
    have hjk_ne : j ≠ k := Fin.ne_of_lt hjk
    have ht_neg : 1 ≤ |-t| := by rwa [abs_neg]
    exact is_spacelike_of_cone_bounds ht_neg hr_cone.le hr_cone.le hgap
      (fun v₁ hv₁ v₂ hv₂ => h_sep j k hjk_ne v₁ hv₁ v₂ hv₂) hx₁t hx₁s hx₂t hx₂s
  have hone : ∀ (j : Fin r) (t : ℝ),
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ j t)) =
        wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Φ j t)) :=
    fun j t => wightmanIndexedVec_one_pct_eq_sum P hε (s j) (f j) t (-t)
  have h_zero_diff := tendsto_indexedChain_sub_zero_of_oneParticle_eq D r Ψ Φ Ψ_core Φ_core
    hΨ_poly hΦ_poly hΨc_poly hΦc_poly hΨ_tail hΦ_tail hsp hone hF_inv
  have h_zero_smul := h_zero_diff.const_smul (η ^ (r * (r - 1) / 2))
  have h_lhs_tend : Tendsto
      (fun t : ℝ => (η ^ (r * (r - 1) / 2)) •
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)))
      F_src (𝓝 (P.pctEquiv hε (L_src r s f hf))) := by
    have h_pct_eq :
        (fun t : ℝ => (η ^ (r * (r - 1) / 2)) •
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t))) =
        fun t => P.pctEquiv hε (haagRuelleChainVec D r s f t) := by
      funext t
      exact (wightmanPCTEquiv_indexedChain D.wightman.WData D.wightman.poincare
        D.wightman.toWightmanAxioms.wightmanPCT hε r _).symm
    rw [h_pct_eq]
    exact (P.pctEquiv hε).isometry.continuous.tendsto _ |>.comp (hL_src r s f hf)
  have h_rhs_tend : Tendsto
      (fun t : ℝ => (η ^ (r * (r - 1) / 2)) •
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)))
      F_src (𝓝 ((η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin P.mode.ν,
          L_dst r s' (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i))
            (fun _ _ hij => velocityDisjoint_pctModeWavepacket P.modeData _ _ _ _ (hf hij)))) := by
    have h_sum_eq : ∀ t : ℝ,
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) =
        ∑ s' : Fin r → Fin P.mode.ν, haagRuelleChainVec D r s'
          (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i)) (-t) := by
      intro t
      have hΦ_pi : (fun i : Fin r => Φ i t) =
          fun i => ∑ b : Fin P.mode.ν,
            haagRuelleIndexedTest D b (pctModeWavepacket P.modeData b (s i) (f i)) (-t) := by
        ext i γ x
        dsimp [Φ]
        rw [Finset.sum_apply, schwartzMap_sum_apply]
      rw [hΦ_pi]
      exact wightmanIndexedVec_indexedChain_finsetSum_pi D.wightman.WData r _
    simp_rw [h_sum_eq]
    refine (tendsto_finsetSum Finset.univ fun s' _ =>
      (hL_dst r s' (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i))
        (fun _ _ hij =>
          velocityDisjoint_pctModeWavepacket P.modeData _ _ _ _ (hf hij))).comp h_neg).const_smul
      (η ^ (r * (r - 1) / 2))
  have h_sub_tend : Tendsto
      (fun t : ℝ => (η ^ (r * (r - 1) / 2)) •
        (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))))
      F_src (𝓝 (P.pctEquiv hε (L_src r s f hf) - (η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin P.mode.ν,
          L_dst r s' (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i))
            (fun _ _ hij =>
              velocityDisjoint_pctModeWavepacket P.modeData _ _ _ _ (hf hij)))) := by
    simpa [smul_sub] using h_lhs_tend.sub h_rhs_tend
  rw [smul_zero] at h_zero_smul
  exact sub_eq_zero.mp (tendsto_nhds_unique h_sub_tend h_zero_smul)

theorem pct_haagRuelleOutVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η)
    (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    P.pctEquiv hε (haagRuelleOutVec P.toIsolatedMassShellData r s f hf) =
      (η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin P.mode.ν,
          haagRuelleInVec P.toIsolatedMassShellData r s'
            (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i))
            (fun _ _ hij => velocityDisjoint_pctModeWavepacket P.modeData _ _ _ _ (hf hij)) :=
  pct_haagRuelleLimit P hε tendsto_inv_one_add_abs_atTop Filter.tendsto_neg_atTop_atBot
    (haagRuelleOutVec P.toIsolatedMassShellData) (haagRuelleInVec P.toIsolatedMassShellData)
    (tendsto_haagRuelleChainVec_atTop P.toIsolatedMassShellData)
    (tendsto_haagRuelleChainVec_atBot P.toIsolatedMassShellData) r s f hf

theorem pct_haagRuelleInVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η)
    (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    P.pctEquiv hε (haagRuelleInVec P.toIsolatedMassShellData r s f hf) =
      (η ^ (r * (r - 1) / 2)) •
        ∑ s' : Fin r → Fin P.mode.ν,
          haagRuelleOutVec P.toIsolatedMassShellData r s'
            (fun i => pctModeWavepacket P.modeData (s' i) (s i) (f i))
            (fun _ _ hij => velocityDisjoint_pctModeWavepacket P.modeData _ _ _ _ (hf hij)) :=
  pct_haagRuelleLimit P hε tendsto_inv_one_add_abs_atBot Filter.tendsto_neg_atBot_atTop
    (haagRuelleInVec P.toIsolatedMassShellData) (haagRuelleOutVec P.toIsolatedMassShellData)
    (tendsto_haagRuelleChainVec_atBot P.toIsolatedMassShellData)
    (tendsto_haagRuelleChainVec_atTop P.toIsolatedMassShellData) r s f hf

theorem pct_mollerWaveOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell)
    (Ψ : SymmFockHilbert P.mode.ν η) :
    P.pctEquiv hε (mollerWaveOut P.toIsolatedMassShellData Ψ) =
      mollerWaveIn P.toIsolatedMassShellData (P.fockPCTEquiv hε hC_pct Ψ) := by
  let D := P.toIsolatedMassShellData
  let S_gen : Submodule ℂ (SymmFockHilbert D.mode.ν η) :=
    Submodule.span ℂ (Set.range (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1))
  have h_dense : Dense (S_gen : Set (SymmFockHilbert D.mode.ν η)) :=
    dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη
  have h_on_span : ∀ v ∈ S_gen, P.pctEquiv hε (mollerWaveOut D v) =
      mollerWaveIn D (P.fockPCTEquiv hε hC_pct v) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨r, s, f, hf⟩, rfl⟩
      dsimp only
      rw [mollerWaveOut_symmFockMultiParticleVec D r s f hf, pct_haagRuelleOutVec P hε r s f hf,
        PoincareIsolatedMassShellData.fockPCTEquiv,
        symmFockPCTEquiv_multiParticleVec P.modeData hε hC_pct r s f, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      exact (mollerWaveIn_symmFockMultiParticleVec D r s' _ _).symm
    · simp
    · intro u w _ _ hu hw
      rw [map_add, map_add, map_add, map_add, hu, hw]
    · intro c u _ hu
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hu]
  have hL_cont : Continuous (fun v => P.pctEquiv hε (mollerWaveOut D v)) :=
    (P.pctEquiv hε).isometry.continuous.comp (mollerWaveOut D).continuous
  have hR_cont : Continuous (fun v => mollerWaveIn D (P.fockPCTEquiv hε hC_pct v)) :=
    (mollerWaveIn D).continuous.comp (P.fockPCTEquiv hε hC_pct).isometry.continuous
  exact h_dense.induction h_on_span (isClosed_eq hL_cont hR_cont) Ψ


end WaveOperatorIntertwining

end

end QFT
