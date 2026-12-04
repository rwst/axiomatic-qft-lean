import QFT.OS.Bridge
import QFT.FreeField.Fock
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Extend
import QFT.Scattering.HaagRuelle.Convergence

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace FourierTransform
open scoped ContDiff
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_haagRuelleOutState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    ∃ Φ_out : D.Hilbert,
      Tendsto (haagRuelleChainVec D r s f) atTop (𝓝 Φ_out) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
          ‖haagRuelleChainVec D r s f t - Φ_out‖ ≤ C * (1 + t)⁻¹ := by
  obtain ⟨C, hC_nn, hC_bd⟩ := norm_deriv_haagRuelleChainVec_rapid_decay D r s f hf 0
  have h_all : ∀ t : ℝ, ‖deriv (haagRuelleChainVec D r s f) t‖ ≤ C * (1 + |t|)⁻¹ ^ 2 := by
    intro t
    have hpow : 0 < (1 + |t|) ^ 2 := pow_pos (by positivity) 2
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow]
    simpa using hC_bd t
  have h_deriv : ∀ t : ℝ, HasDerivAt (haagRuelleChainVec D r s f)
      (deriv (haagRuelleChainVec D r s f) t) t :=
    fun t => (hasDerivAt_haagRuelleChainVec D r s f t).differentiableAt.hasDerivAt
  obtain ⟨⟨Φ_out, h_out, h_bd⟩, _⟩ :=
    exists_tendsto_atTop_atBot_of_hasDerivAt_inv_sq
      (haagRuelleChainVec D r s f) (deriv (haagRuelleChainVec D r s f)) h_deriv hC_nn h_all
  exact ⟨Φ_out, h_out, C, hC_nn, h_bd⟩

theorem exists_haagRuelleInState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    ∃ Φ_in : D.Hilbert,
      Tendsto (haagRuelleChainVec D r s f) atBot (𝓝 Φ_in) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ 0 →
          ‖haagRuelleChainVec D r s f t - Φ_in‖ ≤ C * (1 - t)⁻¹ := by
  obtain ⟨C, hC_nn, hC_bd⟩ := norm_deriv_haagRuelleChainVec_rapid_decay D r s f hf 0
  have h_all : ∀ t : ℝ, ‖deriv (haagRuelleChainVec D r s f) t‖ ≤ C * (1 + |t|)⁻¹ ^ 2 := by
    intro t
    have hpow : 0 < (1 + |t|) ^ 2 := pow_pos (by positivity) 2
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow]
    simpa using hC_bd t
  have h_deriv : ∀ t : ℝ, HasDerivAt (haagRuelleChainVec D r s f)
      (deriv (haagRuelleChainVec D r s f) t) t :=
    fun t => (hasDerivAt_haagRuelleChainVec D r s f t).differentiableAt.hasDerivAt
  obtain ⟨_, ⟨Φ_in, h_in, h_bd⟩⟩ :=
    exists_tendsto_atTop_atBot_of_hasDerivAt_inv_sq
      (haagRuelleChainVec D r s f) (deriv (haagRuelleChainVec D r s f)) h_deriv hC_nn h_all
  exact ⟨Φ_in, h_in, C, hC_nn, h_bd⟩

def haagRuelleOutVec {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) : D.Hilbert :=
  (exists_haagRuelleOutState D r s f hf).choose

def haagRuelleInVec {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) : D.Hilbert :=
  (exists_haagRuelleInState D r s f hf).choose

theorem tendsto_haagRuelleChainVec_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    Tendsto (haagRuelleChainVec D r s f) atTop (𝓝 (haagRuelleOutVec D r s f hf)) :=
  (exists_haagRuelleOutState D r s f hf).choose_spec.1

theorem tendsto_haagRuelleChainVec_atBot
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    Tendsto (haagRuelleChainVec D r s f) atBot (𝓝 (haagRuelleInVec D r s f hf)) :=
  (exists_haagRuelleInState D r s f hf).choose_spec.1

theorem norm_haagRuelleChainVec_sub_outVec_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖haagRuelleChainVec D r s f t - haagRuelleOutVec D r s f hf‖ ≤ C * (1 + t)⁻¹ :=
  (exists_haagRuelleOutState D r s f hf).choose_spec.2

theorem norm_haagRuelleChainVec_sub_inVec_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ 0 →
      ‖haagRuelleChainVec D r s f t - haagRuelleInVec D r s f hf‖ ≤ C * (1 - t)⁻¹ :=
  (exists_haagRuelleInState D r s f hf).choose_spec.2

@[simp]
lemma haagRuelleChainVec_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 0 → Fin D.mode.ν) (f : Fin 0 → SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D 0 s f t = D.vacuum :=
  wightmanIndexedVec_vacuum D.wightman.WData

@[simp]
lemma haagRuelleChainVec_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 1 → Fin D.mode.ν) (f : Fin 1 → SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D 1 s f t = haagRuelleVacCreate D (s 0) (f 0) 0 := by
  rw [← haagRuelleVacCreate_time_indep D (s 0) (f 0) t]
  rfl

@[simp]
theorem haagRuelleOutVec_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 0 → Fin D.mode.ν) (f : Fin 0 → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin 0 => VelocityDisjoint m (f i) (f j)) :
    haagRuelleOutVec D 0 s f hf = D.vacuum := by
  have h1 := tendsto_haagRuelleChainVec_atTop D 0 s f hf
  have h_eq : haagRuelleChainVec D 0 s f = fun _ => D.vacuum :=
    funext fun t => haagRuelleChainVec_zero D s f t
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

@[simp]
theorem haagRuelleInVec_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 0 → Fin D.mode.ν) (f : Fin 0 → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin 0 => VelocityDisjoint m (f i) (f j)) :
    haagRuelleInVec D 0 s f hf = D.vacuum := by
  have h1 := tendsto_haagRuelleChainVec_atBot D 0 s f hf
  have h_eq : haagRuelleChainVec D 0 s f = fun _ => D.vacuum :=
    funext fun t => haagRuelleChainVec_zero D s f t
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

@[simp]
theorem haagRuelleOutVec_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 1 → Fin D.mode.ν) (f : Fin 1 → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin 1 => VelocityDisjoint m (f i) (f j)) :
    haagRuelleOutVec D 1 s f hf = haagRuelleVacCreate D (s 0) (f 0) 0 := by
  have h1 := tendsto_haagRuelleChainVec_atTop D 1 s f hf
  have h_eq : haagRuelleChainVec D 1 s f = fun _ => haagRuelleVacCreate D (s 0) (f 0) 0 :=
    funext fun t => haagRuelleChainVec_one D s f t
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

@[simp]
theorem haagRuelleInVec_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 1 → Fin D.mode.ν) (f : Fin 1 → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin 1 => VelocityDisjoint m (f i) (f j)) :
    haagRuelleInVec D 1 s f hf = haagRuelleVacCreate D (s 0) (f 0) 0 := by
  have h1 := tendsto_haagRuelleChainVec_atBot D 1 s f hf
  have h_eq : haagRuelleChainVec D 1 s f = fun _ => haagRuelleVacCreate D (s 0) (f 0) 0 :=
    funext fun t => haagRuelleChainVec_one D s f t
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem haagRuelleInVec_one_eq_outVec_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin 1 → Fin D.mode.ν) (f : Fin 1 → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin 1 => VelocityDisjoint m (f i) (f j)) :
    haagRuelleInVec D 1 s f hf = haagRuelleOutVec D 1 s f hf := by
  rw [haagRuelleInVec_one, haagRuelleOutVec_one]

omit [Fintype ι] [DecidableEq ι] in
lemma SmoothWavepacket.ext {f g : SmoothWavepacket} (h : f.amp = g.amp) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_massShellVec {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ (⊤ : ℕ∞) (massShellVec m) := by
  refine contDiff_pi.mpr fun μ => ?_
  fin_cases μ
  · exact contDiff_massShellEnergy hm
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_fockMinkowskiPhase (b : Fin 4 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fockMinkowskiPhase b) := by
  have h_lin : ContDiff ℝ (⊤ : ℕ∞) (fun P : Fin 4 → ℝ => minkowskiInner P b) := by
    simp only [minkowskiInner_explicit]
    have hp : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun P : Fin 4 → ℝ => P μ * b μ) :=
      fun μ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).mul
        contDiff_const
    exact (((hp 0).sub (hp 1)).sub (hp 2)).sub (hp 3)
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h_lin))

omit [Fintype ι] [DecidableEq ι] in
def translateWavepacket (m : ℝ) (hm : 0 < m) (a : Fin 4 → ℝ) (f : SmoothWavepacket) :
    SmoothWavepacket where
  amp p := fockMinkowskiPhase a (massShellVec m p) * f.amp p
  smooth := ((contDiff_fockMinkowskiPhase a).comp (contDiff_massShellVec hm)).mul f.smooth
  compactSupport := f.compactSupport.mul_left

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma translateWavepacket_apply (m : ℝ) (hm : 0 < m) (a : Fin 4 → ℝ)
    (f : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (translateWavepacket m hm a f).amp p =
      fockMinkowskiPhase a (massShellVec m p) * f.amp p := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma tsupport_translateWavepacket_eq (m : ℝ) (hm : 0 < m) (a : Fin 4 → ℝ)
    (f : SmoothWavepacket) :
    tsupport (translateWavepacket m hm a f).amp = tsupport f.amp := by
  apply congrArg closure
  ext p
  simp only [Function.mem_support, translateWavepacket_apply, ne_eq, mul_eq_zero]
  refine ⟨fun h hf => h (Or.inr hf), fun h hor => hor.elim (fun hp => ?_) h⟩
  exact norm_ne_zero_iff.mp (by rw [norm_fockMinkowskiPhase]; exact one_ne_zero) hp

omit [Fintype ι] [DecidableEq ι] in
lemma velocitySupport_translateWavepacket_eq (m : ℝ) (hm : 0 < m) (a : Fin 4 → ℝ)
    (f : SmoothWavepacket) :
    velocitySupport m (translateWavepacket m hm a f) = velocitySupport m f := by
  unfold velocitySupport
  rw [tsupport_translateWavepacket_eq]

omit [Fintype ι] [DecidableEq ι] in
lemma velocityDisjoint_translateWavepacket_iff {m : ℝ} (hm : 0 < m) (a : Fin 4 → ℝ)
    {f₁ f₂ : SmoothWavepacket} :
    VelocityDisjoint m (translateWavepacket m hm a f₁) (translateWavepacket m hm a f₂) ↔
      VelocityDisjoint m f₁ f₂ := by
  unfold VelocityDisjoint
  rw [velocitySupport_translateWavepacket_eq, velocitySupport_translateWavepacket_eq]

lemma dualModeWavepacket_translateWavepacket
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (s : Fin D.mode.ν) (α : ι) (f : SmoothWavepacket) :
    dualModeWavepacket D s α (translateWavepacket m D.hm a f) =
      translateWavepacket m D.hm a (dualModeWavepacket D s α f) := by
  apply SmoothWavepacket.ext
  funext p
  simp only [dualModeWavepacket_apply, translateWavepacket_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzDiagTranslateN_one_haagRuelleTestFn
    (m M : ℝ) (hm : 0 < m) (hM : m < M) (a : Fin 4 → ℝ)
    (f : SmoothWavepacket) (t : ℝ) :
    schwartzDiagTranslateN 1 a (haagRuelleTestFn m M hm hM f t) =
      haagRuelleTestFn m M hm hM (translateWavepacket m hm a f) (t + a 0) := by
  apply minkowskiFourier_injective
  intro p
  let q : Fin 4 → ℝ := -(p 0)
  have hp : p = fun _ : Fin 1 => -q := by
    ext i μ
    rw [Subsingleton.elim i 0]
    simp [q]
  rw [hp, minkowskiFourier_schwartzDiagTranslateN, Fin.sum_univ_one]
  rw [minkowskiFourier_haagRuelleTestFn, minkowskiFourier_haagRuelleTestFn]
  unfold timeModMomAmp haagRuelleBaseAmp
  simp only [translateWavepacket_apply]
  unfold fockMinkowskiPhase
  have h_mink : minkowskiInner (-q) a = -minkowskiInner q a := by
    simp only [minkowskiInner_explicit, Pi.neg_apply, neg_mul]
    ring
  have h_diff : minkowskiInner q a - minkowskiInner (massShellVec m (spatialPart q)) a =
      (q 0 - massShellEnergy m (spatialPart q)) * a 0 := by
    have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
    have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    simp only [minkowskiInner_explicit, massShellVec, spatialPart, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h1, h2, h3]
    ring
  rw [h_mink, Complex.ofReal_neg, mul_neg, neg_neg]
  calc Complex.exp (Complex.I * (minkowskiInner q a : ℂ)) *
        (f.amp (spatialPart q) * (massShellCutoff m M hm hM q : ℂ) *
          Complex.exp (Complex.I * (((q 0 - massShellEnergy m (spatialPart q)) * t : ℝ) : ℂ)))
      = f.amp (spatialPart q) * (massShellCutoff m M hm hM q : ℂ) *
          (Complex.exp (Complex.I * (minkowskiInner q a : ℂ)) *
            Complex.exp
              (Complex.I * (((q 0 - massShellEnergy m (spatialPart q)) * t : ℝ) : ℂ))) := by
        ring
    _ = f.amp (spatialPart q) * (massShellCutoff m M hm hM q : ℂ) *
          (Complex.exp (Complex.I * (minkowskiInner (massShellVec m (spatialPart q)) a : ℂ)) *
            Complex.exp (Complex.I *
              (((q 0 - massShellEnergy m (spatialPart q)) * (t + a 0) : ℝ) : ℂ))) := by
        have h_diff_c :
            (minkowskiInner q a : ℂ) -
              (minkowskiInner (massShellVec m (spatialPart q)) a : ℂ) =
                ((q 0 : ℂ) - (massShellEnergy m (spatialPart q) : ℂ)) * (a 0 : ℂ) := by
          exact_mod_cast h_diff
        refine congrArg
          (f.amp (spatialPart q) * (massShellCutoff m M hm hM q : ℂ) * ·) ?_
        rw [← Complex.exp_add, ← Complex.exp_add]
        refine congrArg Complex.exp ?_
        push_cast
        linear_combination Complex.I * h_diff_c
    _ = Complex.exp (Complex.I * (minkowskiInner (massShellVec m (spatialPart q)) a : ℂ)) *
          f.amp (spatialPart q) * (massShellCutoff m M hm hM q : ℂ) *
          Complex.exp
            (Complex.I * (((q 0 - massShellEnergy m (spatialPart q)) * (t + a 0) : ℝ) : ℂ)) := by
        ring

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzDiagTranslateN_schwartzPrepend (k : ℕ) (a : Fin 4 → ℝ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzDiagTranslateN (k + 1) a (schwartzPrepend k ψ F) =
      schwartzPrepend k (schwartzDiagTranslateN 1 a ψ) (schwartzDiagTranslateN k a F) := by
  ext x
  simp only [schwartzDiagTranslateN_apply, schwartzPrepend_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzDiagTranslateN_schwartzChain (r : ℕ) (a : Fin 4 → ℝ)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzDiagTranslateN r a (schwartzChain r ψ) =
      schwartzChain r (fun i => schwartzDiagTranslateN 1 a (ψ i)) := by
  induction r with
  | zero =>
    dsimp [schwartzChain]
    exact schwartzDiagTranslateN_fin0 a (momentumWavepacketSchwartz 0 0)
  | succ k ih =>
    dsimp [schwartzChain]
    rw [schwartzDiagTranslateN_schwartzPrepend, ih]
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma translateIndexedSchwartz_indexedChain (r : ℕ) (a : Fin 4 → ℝ)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    translateIndexedSchwartz r a (indexedChain ι r Ψ) =
      indexedChain ι r (fun i α => schwartzDiagTranslateN 1 a (Ψ i α)) := by
  funext γ
  dsimp [translateIndexedSchwartz]
  rw [indexedChain_apply, indexedChain_apply, schwartzDiagTranslateN_schwartzChain]

theorem translate_haagRuelleChainVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (r : ℕ) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (t : ℝ) :
    D.translate a (haagRuelleChainVec D r s f t) =
      haagRuelleChainVec D r s (fun i => translateWavepacket m D.hm a (f i)) (t + a 0) := by
  unfold haagRuelleChainVec haagRuelleChain
  dsimp [IsolatedMassShellData.translate]
  rw [wightmanTranslate_wightmanIndexedVec, translateIndexedSchwartz_indexedChain]
  refine congrArg (fun Ψ => wightmanIndexedVec D.wightman.WData r (indexedChain ι r Ψ)) ?_
  funext i α
  dsimp [haagRuelleIndexedTest]
  rw [schwartzDiagTranslateN_one_haagRuelleTestFn, dualModeWavepacket_translateWavepacket]

theorem translate_haagRuelleOutVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    D.translate a (haagRuelleOutVec D r s f hf) =
      haagRuelleOutVec D r s (fun i => translateWavepacket m D.hm a (f i))
        (fun _ _ hij => (velocityDisjoint_translateWavepacket_iff D.hm a).mpr (hf hij)) := by
  have h1 := ((D.translate a).continuous.tendsto _).comp
    (tendsto_haagRuelleChainVec_atTop D r s f hf)
  have h_shift : Tendsto (fun t : ℝ => t + a 0) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b =>
      Filter.eventually_atTop.mpr ⟨b - a 0, fun t ht => by linarith⟩
  have h2 := (tendsto_haagRuelleChainVec_atTop D r s
    (fun i => translateWavepacket m D.hm a (f i))
    (fun _ _ hij => (velocityDisjoint_translateWavepacket_iff D.hm a).mpr (hf hij))).comp h_shift
  have h_eq : (fun t : ℝ => D.translate a (haagRuelleChainVec D r s f t)) =
      fun t : ℝ => haagRuelleChainVec D r s
        (fun i => translateWavepacket m D.hm a (f i)) (t + a 0) :=
    funext fun t => translate_haagRuelleChainVec D a r s f t
  change Tendsto (fun t : ℝ => D.translate a (haagRuelleChainVec D r s f t)) atTop
    (𝓝 (D.translate a (haagRuelleOutVec D r s f hf))) at h1
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 h2

theorem translate_haagRuelleInVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    D.translate a (haagRuelleInVec D r s f hf) =
      haagRuelleInVec D r s (fun i => translateWavepacket m D.hm a (f i))
        (fun _ _ hij => (velocityDisjoint_translateWavepacket_iff D.hm a).mpr (hf hij)) := by
  have h1 := ((D.translate a).continuous.tendsto _).comp
    (tendsto_haagRuelleChainVec_atBot D r s f hf)
  have h_shift : Tendsto (fun t : ℝ => t + a 0) atBot atBot :=
    Filter.tendsto_atBot.mpr fun b =>
      Filter.eventually_atBot.mpr ⟨b - a 0, fun t ht => by linarith⟩
  have h2 := (tendsto_haagRuelleChainVec_atBot D r s
    (fun i => translateWavepacket m D.hm a (f i))
    (fun _ _ hij => (velocityDisjoint_translateWavepacket_iff D.hm a).mpr (hf hij))).comp h_shift
  have h_eq : (fun t : ℝ => D.translate a (haagRuelleChainVec D r s f t)) =
      fun t : ℝ => haagRuelleChainVec D r s
        (fun i => translateWavepacket m D.hm a (f i)) (t + a 0) :=
    funext fun t => translate_haagRuelleChainVec D a r s f t
  change Tendsto (fun t : ℝ => D.translate a (haagRuelleChainVec D r s f t)) atBot
    (𝓝 (D.translate a (haagRuelleInVec D r s f hf))) at h1
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 h2

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_inv_one_add_abs_atTop :
    Tendsto (fun t : ℝ => (1 + |t|)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹, fun t ht => ?_⟩
  have ht0 : 0 < ε⁻¹ := inv_pos.mpr hε
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
  have h_den : ε⁻¹ < 1 + |t| := by
    rw [abs_of_pos ht_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by
    calc 1 = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ < (1 + |t|) * ε := mul_lt_mul_of_pos_right h_den hε
      _ = ε * (1 + |t|) := mul_comm _ _)

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_inv_one_add_abs_atBot :
    Tendsto (fun t : ℝ => (1 + |t|)⁻¹) atBot (𝓝 0) := by
  have h := tendsto_inv_one_add_abs_atTop.comp Filter.tendsto_neg_atBot_atTop
  refine h.congr fun t => ?_
  dsimp only [Function.comp_def]
  rw [abs_neg]

lemma norm_haagRuelleChainVec_sub_perm_decay
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (σ : Equiv.Perm (Fin r)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖haagRuelleChainVec D r s f t -
        η ^ permInversions σ • haagRuelleChainVec D r (s ∘ σ) (f ∘ σ) t‖ * (1 + |t|) ^ N ≤ C := by
  rcases r with _ | _ | r'
  · have hσ : σ = 1 := by ext i; exact i.elim0
    subst hσ
    refine ⟨0, le_rfl, fun t => ?_⟩
    simp [permInversions_one]
  · have hσ : σ = 1 := by
      apply Equiv.ext
      intro i
      exact (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
    subst hσ
    refine ⟨0, le_rfl, fun t => ?_⟩
    simp [permInversions_one]
  · let r := r' + 2
    let d_of : Fin r × Fin r → ℝ := fun ij =>
      if hij : ij.1 ≠ ij.2 then (exists_pos_sep_of_velocityDisjoint D.hm (hf hij)).choose else 1
    have hd_pos : ∀ ij : Fin r × Fin r, 0 < d_of ij := fun ij => by
      dsimp [d_of]
      by_cases hij : ij.1 ≠ ij.2
      · rw [dite_eq_left hij]
        exact (exists_pos_sep_of_velocityDisjoint D.hm (hf hij)).choose_spec.1
      · rw [dite_eq_right hij]
        exact zero_lt_one
    let d_min : ℝ := Finset.univ.inf' ⟨(0, 0), Finset.mem_univ _⟩ d_of
    have hdmin_pos : 0 < d_min :=
      (Finset.lt_inf'_iff (Finset.univ_nonempty)).mpr fun ij _ => hd_pos ij
    let r_cone : ℝ := d_min / 6
    have hr_cone : 0 < r_cone := by positivity
    let Ψ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
      fun i t => haagRuelleIndexedTest D (s i) (f i) t
    let Φ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
      fun i t => haagRuelleCoreIndexedTest D (s i) (f i) r_cone hr_cone t
    have hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i) :=
      fun i => indexedTestPolyGrowth_haagRuelle D (s i) (f i)
    have hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ i) :=
      fun i => indexedTestPolyGrowth_haagRuelleCore D (s i) (f i) r_cone hr_cone
    have h_diff_dec : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Ψ i t α - Φ i t α) :=
      fun i => by
        have h_sub : (fun t α => Ψ i t α - Φ i t α) =
            fun t => haagRuelleTailIndexedTest D (s i) (f i) r_cone hr_cone t := by
          ext t α x
          simp only [Ψ, Φ]
          rw [← haagRuelleIndexedTest_sub_core D (s i) (f i) r_cone hr_cone t α]
        rw [h_sub]
        exact indexedTestRapidDecay_haagRuelleTail D (s i) (f i) r_cone hr_cone
    obtain ⟨C1, hC1_nn, hC1_bd⟩ := norm_indexedChain_sub_rapid_decay D.wightman.WData r Ψ Φ
      hΨ_poly hΦ_poly h_diff_dec N
    obtain ⟨C2, hC2_nn, hC2_bd⟩ := norm_indexedChain_sub_rapid_decay D.wightman.WData r
      (fun i t => Ψ (σ i) t) (fun i t => Φ (σ i) t)
      (fun i => hΨ_poly (σ i)) (fun i => hΦ_poly (σ i)) (fun i => h_diff_dec (σ i)) N
    obtain ⟨deg_p, C_p, hCp_nn, hCp_bd⟩ :=
      norm_indexedChain_poly_growth D.wightman.WData r Ψ hΨ_poly
    obtain ⟨deg_q, C_q, hCq_nn, hCq_bd⟩ :=
      norm_indexedChain_poly_growth D.wightman.WData r (fun i t => Ψ (σ i) t)
        (fun i => hΨ_poly (σ i))
    have h_η_norm : ‖η ^ permInversions σ‖ = 1 := by
      rw [norm_pow]
      rcases D.mode.hη with h1 | h1 <;> simp [h1]
    let C_small : ℝ := C_p * 2 ^ (deg_p + N) + C_q * 2 ^ (deg_q + N)
    let C_large : ℝ := C1 + C2
    refine ⟨max C_small C_large, le_trans (by positivity) (le_max_left _ _), fun t => ?_⟩
    have h_lhs : haagRuelleChainVec D r s f t =
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) := rfl
    have h_rhs : haagRuelleChainVec D r (s ∘ σ) (f ∘ σ) t =
        wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t)) := rfl
    rw [h_lhs, h_rhs]
    have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
    by_cases ht1 : |t| < 1
    · have ht2 : 1 + |t| ≤ 2 := by linarith
      have ht_ge0 : 0 ≤ 1 + |t| := by positivity
      calc ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
              η ^ permInversions σ •
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t))‖ *
              (1 + |t|) ^ N
          ≤ (‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t))‖ +
                ‖η ^ permInversions σ •
                  wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t))‖) *
              (1 + |t|) ^ N := mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht_nn
        _ = ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t))‖ *
                (1 + |t|) ^ N +
              ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t))‖ *
                (1 + |t|) ^ N := by
            rw [norm_smul, h_η_norm, one_mul, add_mul]
        _ ≤ C_p * (1 + |t|) ^ deg_p * (1 + |t|) ^ N +
              C_q * (1 + |t|) ^ deg_q * (1 + |t|) ^ N :=
            add_le_add (mul_le_mul_of_nonneg_right (hCp_bd t) ht_nn)
              (mul_le_mul_of_nonneg_right (hCq_bd t) ht_nn)
        _ ≤ C_p * 2 ^ (deg_p + N) + C_q * 2 ^ (deg_q + N) := by
            refine add_le_add ?_ ?_
            · calc C_p * (1 + |t|) ^ deg_p * (1 + |t|) ^ N
                  ≤ C_p * 2 ^ deg_p * 2 ^ N := mul_le_mul
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_ge0 ht2 _) hCp_nn)
                      (pow_le_pow_left₀ ht_ge0 ht2 _) ht_nn (by positivity)
                _ = C_p * 2 ^ (deg_p + N) := by rw [pow_add]; ring
            · calc C_q * (1 + |t|) ^ deg_q * (1 + |t|) ^ N
                  ≤ C_q * 2 ^ deg_q * 2 ^ N := mul_le_mul
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_ge0 ht2 _) hCq_nn)
                      (pow_le_pow_left₀ ht_ge0 ht2 _) ht_nn (by positivity)
                _ = C_q * 2 ^ (deg_q + N) := by rw [pow_add]; ring
        _ = C_small := rfl
        _ ≤ max C_small C_large := le_max_left _ _
    · have ht_ge : 1 ≤ |t| := not_lt.mp ht1
      have hsp : Pairwise fun i j : Fin r => ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
          x₁ ∈ tsupport (Φ i t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          x₂ ∈ tsupport (Φ j t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          is_spacelike (x₁ 0 - x₂ 0) := fun i j hij α₁ α₂ x₁ x₂ hx₁ hx₂ => by
        have hx₁' : x₁ ∈ tsupport (velocityConeCutoff m D.hm
            (dualModeWavepacket D (s i) α₁ (f i)) r_cone hr_cone t) :=
          tsupport_timeModCoreTestFn_subset D.hm
            (dualModeWavepacket D (s i) α₁ (f i)) _ _ _ r_cone hr_cone t hx₁
        have hx₂' : x₂ ∈ tsupport (velocityConeCutoff m D.hm
            (dualModeWavepacket D (s j) α₂ (f j)) r_cone hr_cone t) :=
          tsupport_timeModCoreTestFn_subset D.hm
            (dualModeWavepacket D (s j) α₂ (f j)) _ _ _ r_cone hr_cone t hx₂
        have hd_le : 5 * r_cone ≤ d_of (i, j) := by
          have h1 : d_min ≤ d_of (i, j) := Finset.inf'_le d_of (Finset.mem_univ _)
          dsimp [r_cone]
          linarith
        have h_sep_orig := (exists_pos_sep_of_velocityDisjoint D.hm (hf hij)).choose_spec.2
        have h_sep_d : ∀ v₁ ∈ velocitySupport m (dualModeWavepacket D (s i) α₁ (f i)),
            ∀ v₂ ∈ velocitySupport m (dualModeWavepacket D (s j) α₂ (f j)),
            d_of (i, j) ≤ ‖v₁ - v₂‖ := fun v₁ hv₁ v₂ hv₂ => by
          have h_eq_d : d_of (i, j) =
              (exists_pos_sep_of_velocityDisjoint D.hm (hf hij)).choose := by
            dsimp [d_of]
            exact dite_eq_left hij
          rw [h_eq_d]
          exact h_sep_orig v₁ (velocitySupport_dualModeWavepacket_subset D (s i) α₁ (f i) hv₁)
            v₂ (velocitySupport_dualModeWavepacket_subset D (s j) α₂ (f j) hv₂)
        exact spacelike_velocityConeCutoffs_of_radius D.hm hr_cone hd_le h_sep_d ht_ge hx₁' hx₂'
      have h_perm_core := wightmanIndexedVec_indexedChain_perm_of_pairwise_spacelike
        D.wightman.WData D.locality r (fun i => Φ i t) hsp σ
      change wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)) =
        η ^ permInversions σ •
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ (σ i) t))
        at h_perm_core
      have h_split :
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
            η ^ permInversions σ •
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t)) =
          (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))) -
            η ^ permInversions σ •
              (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t)) -
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ (σ i) t))) := by
        rw [smul_sub, h_perm_core]
        abel
      calc ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
              η ^ permInversions σ •
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t))‖ *
              (1 + |t|) ^ N
          ≤ (‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
                  wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))‖ +
                ‖η ^ permInversions σ •
                  (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t)) -
                    wightmanIndexedVec D.wightman.WData r
                      (indexedChain ι r (fun i => Φ (σ i) t)))‖) *
              (1 + |t|) ^ N := by
            rw [h_split]
            exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht_nn
        _ = ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)) -
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t))‖ *
                (1 + |t|) ^ N +
              ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ (σ i) t)) -
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ (σ i) t))‖ *
                (1 + |t|) ^ N := by
            rw [norm_smul, h_η_norm, one_mul, add_mul]
        _ ≤ C1 + C2 := add_le_add (hC1_bd t) (hC2_bd t)
        _ = C_large := rfl
        _ ≤ max C_small C_large := le_max_right _ _

lemma haagRuelleLimit_perm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot] (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0))
    (L : ∀ (r : ℕ), (Fin r → Fin D.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → D.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec D r s f) F (𝓝 (L r s f hf)))
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (σ : Equiv.Perm (Fin r)) :
    L r s f hf =
      η ^ permInversions σ •
        L r (s ∘ σ) (f ∘ σ) (fun _ _ hij => hf (σ.injective.ne hij)) := by
  have h_lim_sub : Tendsto
      (fun t : ℝ => haagRuelleChainVec D r s f t -
        η ^ permInversions σ • haagRuelleChainVec D r (s ∘ σ) (f ∘ σ) t) F
      (𝓝 (L r s f hf - η ^ permInversions σ •
        L r (s ∘ σ) (f ∘ σ) (fun _ _ hij => hf (σ.injective.ne hij)))) :=
    (hL r s f hf).sub ((hL r (s ∘ σ) (f ∘ σ) (fun _ _ hij => hf (σ.injective.ne hij))).const_smul _)
  obtain ⟨C, hC_nn, hC_bd⟩ := norm_haagRuelleChainVec_sub_perm_decay D r s f hf σ 1
  have h_zero : Tendsto
      (fun t : ℝ => haagRuelleChainVec D r s f t -
        η ^ permInversions σ • haagRuelleChainVec D r (s ∘ σ) (f ∘ σ) t) F (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hF_inv.const_mul C)
      (fun t => norm_nonneg _) (fun t => ?_))
    have ht_pos : 0 < 1 + |t| := by positivity
    exact (le_mul_inv_iff₀ ht_pos).mpr (by simpa [pow_one] using hC_bd t)
  exact sub_eq_zero.mp (tendsto_nhds_unique h_lim_sub h_zero)

theorem haagRuelleOutVec_perm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (σ : Equiv.Perm (Fin r)) :
    haagRuelleOutVec D r s f hf = η ^ permInversions σ •
      haagRuelleOutVec D r (s ∘ σ) (f ∘ σ) (fun _ _ hij => hf (σ.injective.ne hij)) :=
  haagRuelleLimit_perm D tendsto_inv_one_add_abs_atTop (haagRuelleOutVec D)
    (tendsto_haagRuelleChainVec_atTop D) r s f hf σ

theorem haagRuelleInVec_perm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (σ : Equiv.Perm (Fin r)) :
    haagRuelleInVec D r s f hf = η ^ permInversions σ •
      haagRuelleInVec D r (s ∘ σ) (f ∘ σ) (fun _ _ hij => hf (σ.injective.ne hij)) :=
  haagRuelleLimit_perm D tendsto_inv_one_add_abs_atBot (haagRuelleInVec D)
    (tendsto_haagRuelleChainVec_atBot D) r s f hf σ

lemma inner_haagRuelleChainVec_vacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s : Fin (k + 1) → Fin D.mode.ν)
    (f : Fin (k + 1) → SmoothWavepacket) (t : ℝ) :
    ⟪haagRuelleChainVec D (k + 1) s f t, D.vacuum⟫_ℂ = 0 := by
  have h_chain : haagRuelleChain D (k + 1) s f t =
      haagRuelleApply D (s 0) (f 0) t k (haagRuelleChain D k (s ∘ Fin.succ) (f ∘ Fin.succ) t) :=
    rfl
  have h_vac0 : D.vacuum = wightmanIndexedVec D.wightman.WData 0 (vacuumIndexedSchwartz ι) :=
    (wightmanIndexedVec_vacuum D.wightman.WData).symm
  dsimp [haagRuelleChainVec]
  rw [h_chain, h_vac0, inner_haagRuelleApply_eq_adj]
  change ⟪wightmanIndexedVec D.wightman.WData k _, haagRuelleAdjVacCreate D (s 0) (f 0) t⟫_ℂ = 0
  rw [haagRuelleAdjVacCreate_eq_zero, inner_zero_right]

lemma inner_haagRuelleLimit_vacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot]
    (L : ∀ (r : ℕ), (Fin r → Fin D.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → D.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec D r s f) F (𝓝 (L r s f hf)))
    (k : ℕ) (s : Fin (k + 1) → Fin D.mode.ν) (f : Fin (k + 1) → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (f i) (f j)) :
    ⟪L (k + 1) s f hf, D.vacuum⟫_ℂ = 0 := by
  have h_inn := Filter.Tendsto.inner (𝕜 := ℂ)
    (hL (k + 1) s f hf) (tendsto_const_nhds (x := D.vacuum))
  have h_z : (fun t : ℝ => ⟪haagRuelleChainVec D (k + 1) s f t, D.vacuum⟫_ℂ) = fun _ => 0 :=
    funext fun t => inner_haagRuelleChainVec_vacuum_eq_zero D k s f t
  rw [h_z] at h_inn
  exact tendsto_nhds_unique h_inn tendsto_const_nhds

theorem inner_haagRuelleOutVec_vacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s : Fin (k + 1) → Fin D.mode.ν) (f : Fin (k + 1) → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (f i) (f j)) :
    ⟪haagRuelleOutVec D (k + 1) s f hf, D.vacuum⟫_ℂ = 0 :=
  inner_haagRuelleLimit_vacuum_eq_zero D (haagRuelleOutVec D)
    (tendsto_haagRuelleChainVec_atTop D) k s f hf

theorem inner_vacuum_haagRuelleOutVec_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s : Fin (k + 1) → Fin D.mode.ν) (f : Fin (k + 1) → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (f i) (f j)) :
    ⟪D.vacuum, haagRuelleOutVec D (k + 1) s f hf⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_haagRuelleOutVec_vacuum_eq_zero, map_zero]

theorem inner_haagRuelleInVec_vacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s : Fin (k + 1) → Fin D.mode.ν) (f : Fin (k + 1) → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (f i) (f j)) :
    ⟪haagRuelleInVec D (k + 1) s f hf, D.vacuum⟫_ℂ = 0 :=
  inner_haagRuelleLimit_vacuum_eq_zero D (haagRuelleInVec D)
    (tendsto_haagRuelleChainVec_atBot D) k s f hf

theorem inner_vacuum_haagRuelleInVec_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s : Fin (k + 1) → Fin D.mode.ν) (f : Fin (k + 1) → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (f i) (f j)) :
    ⟪D.vacuum, haagRuelleInVec D (k + 1) s f hf⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_haagRuelleInVec_vacuum_eq_zero, map_zero]

omit [Fintype ι] [DecidableEq ι] in
def zeroWavepacket : SmoothWavepacket where
  amp _ := 0
  smooth := contDiff_const
  compactSupport := HasCompactSupport.zero

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma zeroWavepacket_apply (p : Fin 3 → ℝ) : zeroWavepacket.amp p = 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma tsupport_zeroWavepacket : tsupport zeroWavepacket.amp = ∅ := by
  have h : zeroWavepacket.amp = 0 := rfl
  simp [h]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma velocitySupport_zeroWavepacket (m : ℝ) : velocitySupport m zeroWavepacket = ∅ := by
  unfold velocitySupport
  rw [tsupport_zeroWavepacket, Set.image_empty]

omit [Fintype ι] [DecidableEq ι] in
lemma velocityDisjoint_zeroWavepacket_left (m : ℝ) (f : SmoothWavepacket) :
    VelocityDisjoint m zeroWavepacket f := by
  unfold VelocityDisjoint
  rw [velocitySupport_zeroWavepacket]
  exact Set.empty_disjoint _

omit [Fintype ι] [DecidableEq ι] in
def addWavepacket (f₁ f₂ : SmoothWavepacket) : SmoothWavepacket where
  amp p := f₁.amp p + f₂.amp p
  smooth := f₁.smooth.add f₂.smooth
  compactSupport := f₁.compactSupport.add f₂.compactSupport

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma addWavepacket_apply (f₁ f₂ : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (addWavepacket f₁ f₂).amp p = f₁.amp p + f₂.amp p := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma tsupport_addWavepacket_subset (f₁ f₂ : SmoothWavepacket) :
    tsupport (addWavepacket f₁ f₂).amp ⊆ tsupport f₁.amp ∪ tsupport f₂.amp := by
  refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro p hp
  rw [Function.mem_support, addWavepacket_apply] at hp
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : f₁.amp p = 0 := image_eq_zero_of_notMem_tsupport hnot.1
  have h2 : f₂.amp p = 0 := image_eq_zero_of_notMem_tsupport hnot.2
  exact hp (by rw [h1, h2, add_zero])

omit [Fintype ι] [DecidableEq ι] in
def smulWavepacket (c : ℂ) (f : SmoothWavepacket) : SmoothWavepacket where
  amp p := c * f.amp p
  smooth := contDiff_const.mul f.smooth
  compactSupport := f.compactSupport.mul_left

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma smulWavepacket_apply (c : ℂ) (f : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (smulWavepacket c f).amp p = c * f.amp p := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma tsupport_smulWavepacket_subset (c : ℂ) (f : SmoothWavepacket) :
    tsupport (smulWavepacket c f).amp ⊆ tsupport f.amp :=
  tsupport_mul_subset_right

omit [Fintype ι] [DecidableEq ι] in
def finsetSumWavepacket {κ : Type*} (u : Finset κ) (g : κ → SmoothWavepacket) :
    SmoothWavepacket where
  amp p := ∑ a ∈ u, (g a).amp p
  smooth := ContDiff.sum fun a _ => (g a).smooth
  compactSupport := by
    classical
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | insert a s ha ih =>
      have h_eq : (fun p => ∑ x ∈ insert a s, (g x).amp p) =
          (g a).amp + fun p => ∑ x ∈ s, (g x).amp p := by
        ext p
        simp [Finset.sum_insert ha]
      rw [h_eq]
      exact (g a).compactSupport.add ih

omit [Fintype ι] [DecidableEq ι] in
lemma finsetSumWavepacket_empty {κ : Type*} (g : κ → SmoothWavepacket) :
    finsetSumWavepacket ∅ g = zeroWavepacket := by
  apply SmoothWavepacket.ext
  funext p
  simp [finsetSumWavepacket]

omit [Fintype ι] [DecidableEq ι] in
lemma finsetSumWavepacket_insert {κ : Type*} [DecidableEq κ] (a : κ) (u : Finset κ)
    (ha : a ∉ u) (g : κ → SmoothWavepacket) :
    finsetSumWavepacket (insert a u) g = addWavepacket (g a) (finsetSumWavepacket u g) := by
  apply SmoothWavepacket.ext
  funext p
  simp [finsetSumWavepacket, Finset.sum_insert ha]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma finsetSumWavepacket_apply {κ : Type*} (u : Finset κ)
    (g : κ → SmoothWavepacket) (p : Fin 3 → ℝ) :
    (finsetSumWavepacket u g).amp p = ∑ a ∈ u, (g a).amp p := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma fockOneParticleVec_zero (ν : ℕ) (s : Fin ν) :
    fockOneParticleVec ν s zeroWavepacket = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_fockOneParticleVec_eq, ite_eq_left rfl]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma fockOneParticleVec_add (ν : ℕ) (s : Fin ν) (f₁ f₂ : SmoothWavepacket) :
    fockOneParticleVec ν s (addWavepacket f₁ f₂) =
      fockOneParticleVec ν s f₁ + fockOneParticleVec ν s f₂ := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_fockOneParticleVec_eq, ite_true]
  have hint : ∀ u v : SmoothWavepacket,
      Integrable (fun p : Fin 3 → ℝ => star (u.amp p) * v.amp p) volume := fun u v =>
    (u.smooth.continuous.star.mul v.smooth.continuous).integrable_of_hasCompactSupport
      v.compactSupport.mul_left
  have h_l : ∀ u : SmoothWavepacket,
      (∫ p : Fin 3 → ℝ, star ((addWavepacket f₁ f₂).amp p) * u.amp p) =
      (∫ p : Fin 3 → ℝ, star (f₁.amp p) * u.amp p) +
        (∫ p : Fin 3 → ℝ, star (f₂.amp p) * u.amp p) := by
    intro u
    have h_fn : (fun p : Fin 3 → ℝ => star ((addWavepacket f₁ f₂).amp p) * u.amp p) =
        fun p => star (f₁.amp p) * u.amp p + star (f₂.amp p) * u.amp p := by
      ext p
      simp [addWavepacket_apply, add_mul]
    rw [h_fn, integral_add (hint f₁ u) (hint f₂ u)]
  have h_r : ∀ u : SmoothWavepacket,
      (∫ p : Fin 3 → ℝ, star (u.amp p) * (addWavepacket f₁ f₂).amp p) =
      (∫ p : Fin 3 → ℝ, star (u.amp p) * f₁.amp p) +
        (∫ p : Fin 3 → ℝ, star (u.amp p) * f₂.amp p) := by
    intro u
    have h_fn : (fun p : Fin 3 → ℝ => star (u.amp p) * (addWavepacket f₁ f₂).amp p) =
        fun p => star (u.amp p) * f₁.amp p + star (u.amp p) * f₂.amp p := by
      ext p
      simp [addWavepacket_apply, mul_add]
    rw [h_fn, integral_add (hint u f₁) (hint u f₂)]
  rw [h_r (addWavepacket f₁ f₂), h_l f₁, h_l f₂, h_r f₁, h_r f₂]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma fockOneParticleVec_smul (ν : ℕ) (s : Fin ν) (c : ℂ) (f : SmoothWavepacket) :
    fockOneParticleVec ν s (smulWavepacket c f) = c • fockOneParticleVec ν s f := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_fockOneParticleVec_eq, ite_true]
  have h1 : (∫ p : Fin 3 → ℝ, star ((smulWavepacket c f).amp p) * (smulWavepacket c f).amp p) =
      star c * (c * ∫ p : Fin 3 → ℝ, star (f.amp p) * f.amp p) := by
    have h_fn : (fun p : Fin 3 → ℝ =>
        star ((smulWavepacket c f).amp p) * (smulWavepacket c f).amp p) =
        fun p => (star c * c) * (star (f.amp p) * f.amp p) := by
      ext p
      simp only [smulWavepacket_apply, star_mul']
      ring
    rw [h_fn, integral_const_mul, mul_assoc]
  have h2 : (∫ p : Fin 3 → ℝ, star ((smulWavepacket c f).amp p) * f.amp p) =
      star c * ∫ p : Fin 3 → ℝ, star (f.amp p) * f.amp p := by
    have h_fn : (fun p : Fin 3 → ℝ => star ((smulWavepacket c f).amp p) * f.amp p) =
        fun p => star c * (star (f.amp p) * f.amp p) := by
      ext p
      simp only [smulWavepacket_apply, star_mul']
      ring
    rw [h_fn, integral_const_mul]
  have h3 : (∫ p : Fin 3 → ℝ, star (f.amp p) * (smulWavepacket c f).amp p) =
      c * ∫ p : Fin 3 → ℝ, star (f.amp p) * f.amp p := by
    have h_fn : (fun p : Fin 3 → ℝ => star (f.amp p) * (smulWavepacket c f).amp p) =
        fun p => c * (star (f.amp p) * f.amp p) := by
      ext p
      simp only [smulWavepacket_apply]
      ring
    rw [h_fn, integral_const_mul]
  rw [h1, h2, h3]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma fockOneParticleVec_finsetSum {κ : Type*} (ν : ℕ) (s : Fin ν)
    (u : Finset κ) (g : κ → SmoothWavepacket) :
    fockOneParticleVec ν s (finsetSumWavepacket u g) =
      ∑ a ∈ u, fockOneParticleVec ν s (g a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [finsetSumWavepacket_empty, fockOneParticleVec_zero]
  | insert a s' ha ih =>
    rw [finsetSumWavepacket_insert a s' ha, Finset.sum_insert ha, fockOneParticleVec_add, ih]

lemma dualModeWavepacket_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) :
    dualModeWavepacket D s α zeroWavepacket = zeroWavepacket := by
  apply SmoothWavepacket.ext
  funext p
  simp [dualModeWavepacket_apply]

lemma dualModeWavepacket_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) (f₁ f₂ : SmoothWavepacket) :
    dualModeWavepacket D s α (addWavepacket f₁ f₂) =
      addWavepacket (dualModeWavepacket D s α f₁) (dualModeWavepacket D s α f₂) := by
  apply SmoothWavepacket.ext
  funext p
  simp [dualModeWavepacket_apply, mul_add]

lemma dualModeWavepacket_smul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (α : ι) (c : ℂ) (f : SmoothWavepacket) :
    dualModeWavepacket D s α (smulWavepacket c f) =
      smulWavepacket c (dualModeWavepacket D s α f) := by
  apply SmoothWavepacket.ext
  funext p
  simp [dualModeWavepacket_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma haagRuelleTestFn_zero (m M : ℝ) (hm : 0 < m) (hM : m < M) (t : ℝ) :
    haagRuelleTestFn m M hm hM zeroWavepacket t = 0 := by
  apply minkowskiFourier_injective
  intro p
  let q : Fin 4 → ℝ := -(p 0)
  have hp : p = fun _ : Fin 1 => -q := by
    ext i μ
    rw [Subsingleton.elim i 0]
    simp [q]
  rw [hp, minkowskiFourier_haagRuelleTestFn, ← minkowskiFourierCLM_apply, map_zero]
  simp [timeModMomAmp, haagRuelleBaseAmp]

omit [Fintype ι] [DecidableEq ι] in
lemma haagRuelleTestFn_add (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f₁ f₂ : SmoothWavepacket) (t : ℝ) :
    haagRuelleTestFn m M hm hM (addWavepacket f₁ f₂) t =
      haagRuelleTestFn m M hm hM f₁ t + haagRuelleTestFn m M hm hM f₂ t := by
  apply minkowskiFourier_injective
  intro p
  let q : Fin 4 → ℝ := -(p 0)
  have hp : p = fun _ : Fin 1 => -q := by
    ext i μ
    rw [Subsingleton.elim i 0]
    simp [q]
  rw [hp, minkowskiFourier_haagRuelleTestFn, ← minkowskiFourierCLM_apply, map_add,
    _root_.add_apply, minkowskiFourierCLM_apply, minkowskiFourierCLM_apply,
    minkowskiFourier_haagRuelleTestFn, minkowskiFourier_haagRuelleTestFn]
  simp only [timeModMomAmp, haagRuelleBaseAmp, addWavepacket_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma haagRuelleTestFn_smul (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (c : ℂ) (f : SmoothWavepacket) (t : ℝ) :
    haagRuelleTestFn m M hm hM (smulWavepacket c f) t =
      c • haagRuelleTestFn m M hm hM f t := by
  apply minkowskiFourier_injective
  intro p
  let q : Fin 4 → ℝ := -(p 0)
  have hp : p = fun _ : Fin 1 => -q := by
    ext i μ
    rw [Subsingleton.elim i 0]
    simp [q]
  rw [hp, minkowskiFourier_haagRuelleTestFn, ← minkowskiFourierCLM_apply, map_smul,
    _root_.smul_apply, smul_eq_mul, minkowskiFourierCLM_apply,
    minkowskiFourier_haagRuelleTestFn]
  simp only [timeModMomAmp, haagRuelleBaseAmp, smulWavepacket_apply]
  ring

lemma haagRuelleChainVec_update_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D r s (Function.update f j zeroWavepacket) t = 0 := by
  unfold haagRuelleChainVec haagRuelleChain
  have h_eq : (fun i => haagRuelleIndexedTest D (s i) (Function.update f j zeroWavepacket i) t) =
      Function.update (fun i => haagRuelleIndexedTest D (s i) (f i) t) j 0 := by
    ext i α x
    by_cases hi : i = j
    · subst hi
      simp [haagRuelleIndexedTest, dualModeWavepacket_zero, haagRuelleTestFn_zero]
    · simp [Function.update_of_ne hi]
  rw [h_eq, wightmanIndexedVec_indexedChain_update_zero]

lemma haagRuelleChainVec_update_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (g₁ g₂ : SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D r s (Function.update f j (addWavepacket g₁ g₂)) t =
      haagRuelleChainVec D r s (Function.update f j g₁) t +
        haagRuelleChainVec D r s (Function.update f j g₂) t := by
  unfold haagRuelleChainVec haagRuelleChain
  have h_eq :
      (fun i => haagRuelleIndexedTest D (s i) (Function.update f j (addWavepacket g₁ g₂) i) t) =
      Function.update (fun i => haagRuelleIndexedTest D (s i) (f i) t) j
        (haagRuelleIndexedTest D (s j) g₁ t + haagRuelleIndexedTest D (s j) g₂ t) := by
    ext i α x
    by_cases hi : i = j
    · subst hi
      simp [haagRuelleIndexedTest, dualModeWavepacket_add, haagRuelleTestFn_add]
    · simp [Function.update_of_ne hi]
  have h1 : (fun i => haagRuelleIndexedTest D (s i) (Function.update f j g₁ i) t) =
      Function.update (fun i => haagRuelleIndexedTest D (s i) (f i) t) j
        (haagRuelleIndexedTest D (s j) g₁ t) := by
    ext i α x
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have h2 : (fun i => haagRuelleIndexedTest D (s i) (Function.update f j g₂ i) t) =
      Function.update (fun i => haagRuelleIndexedTest D (s i) (f i) t) j
        (haagRuelleIndexedTest D (s j) g₂ t) := by
    ext i α x
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [h_eq, h1, h2, wightmanIndexedVec_indexedChain_update_add]

lemma haagRuelleChainVec_update_smul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (c : ℂ) (g : SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D r s (Function.update f j (smulWavepacket c g)) t =
      c • haagRuelleChainVec D r s (Function.update f j g) t := by
  unfold haagRuelleChainVec haagRuelleChain
  have h_eq :
      (fun i => haagRuelleIndexedTest D (s i) (Function.update f j (smulWavepacket c g) i) t) =
      Function.update (fun i => haagRuelleIndexedTest D (s i) (f i) t) j
        (c • haagRuelleIndexedTest D (s j) g t) := by
    ext i α x
    by_cases hi : i = j
    · subst hi
      simp [haagRuelleIndexedTest, dualModeWavepacket_smul, haagRuelleTestFn_smul]
    · simp [Function.update_of_ne hi]
  have h1 : (fun i => haagRuelleIndexedTest D (s i) (Function.update f j g i) t) =
      Function.update (fun i => haagRuelleIndexedTest D (s i) (f i) t) j
        (haagRuelleIndexedTest D (s j) g t) := by
    ext i α x
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [h_eq, h1, wightmanIndexedVec_indexedChain_update_smul]

lemma haagRuelleChainVec_update_finset_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {κ : Type*} (u : Finset κ)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (g : κ → SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D r s (Function.update f j (finsetSumWavepacket u g)) t =
      ∑ a ∈ u, haagRuelleChainVec D r s (Function.update f j (g a)) t := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [finsetSumWavepacket_empty, Finset.sum_empty, haagRuelleChainVec_update_zero]
  | insert a s' ha ih =>
    rw [finsetSumWavepacket_insert a s' ha, Finset.sum_insert ha,
      haagRuelleChainVec_update_add, ih]

lemma haagRuelleLimit_update_finset_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot]
    (L : ∀ (r : ℕ), (Fin r → Fin D.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → D.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec D r s f) F (𝓝 (L r s f hf)))
    {κ : Type*} (u : Finset κ)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (g : κ → SmoothWavepacket)
    (hf_sum : Pairwise fun i₁ i₂ =>
      VelocityDisjoint m (Function.update f j (finsetSumWavepacket u g) i₁)
        (Function.update f j (finsetSumWavepacket u g) i₂))
    (hf_each : ∀ a ∈ u, Pairwise fun i₁ i₂ =>
      VelocityDisjoint m (Function.update f j (g a) i₁) (Function.update f j (g a) i₂)) :
    L r s (Function.update f j (finsetSumWavepacket u g)) hf_sum =
      ∑ a ∈ u.attach, L r s (Function.update f j (g a.1)) (hf_each a.1 a.2) := by
  have h1 := hL r s (Function.update f j (finsetSumWavepacket u g)) hf_sum
  have h_sum_t : (haagRuelleChainVec D r s (Function.update f j (finsetSumWavepacket u g))) =
      fun t => ∑ a ∈ u.attach, haagRuelleChainVec D r s (Function.update f j (g a.1)) t := by
    funext t
    rw [haagRuelleChainVec_update_finset_sum]
    exact (Finset.sum_attach u fun a => haagRuelleChainVec D r s (Function.update f j (g a)) t).symm
  have h2 : Tendsto
      (fun t => ∑ a ∈ u.attach, haagRuelleChainVec D r s (Function.update f j (g a.1)) t) F
      (𝓝 (∑ a ∈ u.attach, L r s (Function.update f j (g a.1)) (hf_each a.1 a.2))) :=
    tendsto_finsetSum u.attach fun a _ => hL r s (Function.update f j (g a.1)) (hf_each a.1 a.2)
  rw [h_sum_t] at h1
  exact tendsto_nhds_unique h1 h2

theorem haagRuelleOutVec_update_finset_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {κ : Type*} (u : Finset κ)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (g : κ → SmoothWavepacket)
    (hf_sum : Pairwise fun i₁ i₂ =>
      VelocityDisjoint m (Function.update f j (finsetSumWavepacket u g) i₁)
        (Function.update f j (finsetSumWavepacket u g) i₂))
    (hf_each : ∀ a ∈ u, Pairwise fun i₁ i₂ =>
      VelocityDisjoint m (Function.update f j (g a) i₁) (Function.update f j (g a) i₂)) :
    haagRuelleOutVec D r s (Function.update f j (finsetSumWavepacket u g)) hf_sum =
      ∑ a ∈ u.attach, haagRuelleOutVec D r s (Function.update f j (g a.1)) (hf_each a.1 a.2) :=
  haagRuelleLimit_update_finset_sum D (haagRuelleOutVec D) (tendsto_haagRuelleChainVec_atTop D)
    u r j s f g hf_sum hf_each

theorem haagRuelleInVec_update_finset_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {κ : Type*} (u : Finset κ)
    (r : ℕ) (j : Fin r) (s : Fin r → Fin D.mode.ν)
    (f : Fin r → SmoothWavepacket) (g : κ → SmoothWavepacket)
    (hf_sum : Pairwise fun i₁ i₂ =>
      VelocityDisjoint m (Function.update f j (finsetSumWavepacket u g) i₁)
        (Function.update f j (finsetSumWavepacket u g) i₂))
    (hf_each : ∀ a ∈ u, Pairwise fun i₁ i₂ =>
      VelocityDisjoint m (Function.update f j (g a) i₁) (Function.update f j (g a) i₂)) :
    haagRuelleInVec D r s (Function.update f j (finsetSumWavepacket u g)) hf_sum =
      ∑ a ∈ u.attach, haagRuelleInVec D r s (Function.update f j (g a.1)) (hf_each a.1 a.2) :=
  haagRuelleLimit_update_finset_sum D (haagRuelleInVec D) (tendsto_haagRuelleChainVec_atBot D)
    u r j s f g hf_sum hf_each

omit [Fintype ι] [DecidableEq ι] in
theorem exists_smoothWavepacket_partition_diam_lt
    {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : Fin n → SmoothWavepacket),
      (finsetSumWavepacket Finset.univ g = f) ∧
      (∀ i : Fin n, tsupport (g i).amp ⊆ tsupport f.amp) ∧
      (∀ i : Fin n, ∀ v₁ ∈ velocitySupport m (g i), ∀ v₂ ∈ velocitySupport m (g i),
        ‖v₁ - v₂‖ < ε) := by
  classical
  have hr_spec : ∀ c : Fin 3 → ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ p ∈ Metric.closedBall c (2 * r), ‖velocityVec m p - velocityVec m c‖ < ε / 2 := by
    intro c
    have hcont := Metric.continuousAt_iff.mp
      ((contDiff_velocityVec hm).continuous.continuousAt (x := c)) (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont
    refine ⟨δ / 3, by positivity, fun p hp => ?_⟩
    rw [Metric.mem_closedBall] at hp
    have hlt : dist p c < δ := lt_of_le_of_lt hp (by linarith)
    simpa [dist_eq_norm] using hδ hlt
  choose r_of hr_pos hr_bd using hr_spec
  let b_of : ∀ c : Fin 3 → ℝ, ContDiffBump c :=
    fun c => ⟨r_of c, 2 * r_of c, hr_pos c, by linarith [hr_pos c]⟩
  let K : Set (Fin 3 → ℝ) := tsupport f.amp
  have hK_cov : K ⊆ ⋃ c : Fin 3 → ℝ, Metric.ball c (r_of c) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨F_centers, hF_cov⟩ := f.compactSupport.isCompact.elim_finite_subcover
    (fun c : Fin 3 → ℝ => Metric.ball c (r_of c)) (fun _ => Metric.isOpen_ball) hK_cov
  let U : Set (Fin 3 → ℝ) := ⋃ c ∈ F_centers, Metric.ball c (r_of c)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let S : (Fin 3 → ℝ) → ℝ := fun x => ∑ c ∈ F_centers, (b_of c) x
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S :=
    ContDiff.sum fun c _ => (b_of c).contDiff
  have hS_pos : ∀ x ∈ U, 1 ≤ S x := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨c₀, hc₀, hball⟩ := hx
    have h_one : (b_of c₀) x = 1 :=
      (b_of c₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
    have h_le : (b_of c₀) x ≤ ∑ c ∈ F_centers, (b_of c) x :=
      Finset.single_le_sum (fun c _ => (b_of c).nonneg) hc₀
    linarith
  let piece_amp : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ := fun c x =>
    if x ∈ U then f.amp x * (((b_of c) x / S x : ℝ) : ℂ) else 0
  have h_supp_sub : ∀ c : Fin 3 → ℝ, Function.support (piece_amp c) ⊆ tsupport f.amp := by
    intro c x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hf0 : f.amp x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    dsimp [piece_amp]
    split_ifs <;> simp [hf0]
  have h_ball_sub : ∀ c : Fin 3 → ℝ,
      Function.support (piece_amp c) ⊆ Metric.closedBall c (2 * r_of c) := by
    intro c x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Metric.mem_closedBall, not_le] at hnot
    have hb0 : (b_of c) x = 0 := (b_of c).zero_of_le_dist hnot.le
    apply hx
    dsimp [piece_amp]
    split_ifs <;> simp [hb0]
  have h_smooth : ∀ c : Fin 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (piece_amp c) := by
    intro c
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have hSx : S x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hS_pos x hxU))
      have h_raw : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y : Fin 3 → ℝ => f.amp y * (((b_of c) y / S y : ℝ) : ℂ)) x := by
        refine (f.smooth.contDiffAt).mul ?_
        refine Complex.ofRealCLM.contDiff.contDiffAt.comp x ?_
        exact (b_of c).contDiff.contDiffAt.div hS_smooth.contDiffAt hSx
      refine h_raw.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      dsimp [piece_amp]
      exact ite_eq_left hy
    · have hxK : x ∈ (tsupport f.amp)ᶜ := fun hx => hxU (hF_cov hx)
      have hKc_open : IsOpen (tsupport f.amp)ᶜ := (isClosed_tsupport _).isOpen_compl
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc_open.mem_nhds hxK] with y hy
      have hf0 : f.amp y = 0 := image_eq_zero_of_notMem_tsupport hy
      dsimp [piece_amp]
      split_ifs <;> simp [hf0]
  let piece : (Fin 3 → ℝ) → SmoothWavepacket := fun c =>
    { amp := piece_amp c
      smooth := h_smooth c
      compactSupport := HasCompactSupport.of_support_subset_isCompact
        f.compactSupport.isCompact (h_supp_sub c) }
  let e : F_centers ≃ Fin F_centers.card := F_centers.equivFin
  let g : Fin F_centers.card → SmoothWavepacket := fun i => piece (e.symm i).1
  refine ⟨F_centers.card, g, ?_, ?_, ?_⟩
  · apply SmoothWavepacket.ext
    funext x
    rw [finsetSumWavepacket_apply]
    have h_e : (∑ i : Fin F_centers.card, (g i).amp x) =
        ∑ c ∈ F_centers, (piece c).amp x := by
      rw [← Finset.sum_coe_sort F_centers fun c => (piece c).amp x]
      exact e.symm.sum_comp fun c : F_centers => (piece c.1).amp x
    rw [h_e]
    dsimp [piece, piece_amp]
    by_cases hxU : x ∈ U
    · have hSx : S x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hS_pos x hxU))
      simp only [hxU, ↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum]
      have h_sum_div : (∑ c ∈ F_centers, (b_of c) x / S x) = 1 := by
        rw [← Finset.sum_div]
        exact div_self hSx
      rw [h_sum_div]
      simp
    · have hxK : x ∉ tsupport f.amp := fun hx => hxU (hF_cov hx)
      have hf0 : f.amp x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [hxU, hf0]
  · intro i
    exact closure_minimal (h_supp_sub (e.symm i).1) (isClosed_tsupport _)
  · intro i v₁ hv₁ v₂ hv₂
    obtain ⟨p₁, hp₁, rfl⟩ := hv₁
    obtain ⟨p₂, hp₂, rfl⟩ := hv₂
    let c := (e.symm i).1
    have hsub : tsupport (g i).amp ⊆ Metric.closedBall c (2 * r_of c) :=
      closure_minimal (h_ball_sub c) Metric.isClosed_closedBall
    have h1 := hr_bd c p₁ (hsub hp₁)
    have h2 := hr_bd c p₂ (hsub hp₂)
    calc ‖velocityVec m p₁ - velocityVec m p₂‖
        = ‖(velocityVec m p₁ - velocityVec m c) + (velocityVec m c - velocityVec m p₂)‖ := by
          abel_nf
      _ ≤ ‖velocityVec m p₁ - velocityVec m c‖ + ‖velocityVec m c - velocityVec m p₂‖ :=
          norm_add_le _ _
      _ = ‖velocityVec m p₁ - velocityVec m c‖ + ‖velocityVec m p₂ - velocityVec m c‖ := by
          rw [norm_sub_rev (velocityVec m c)]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

omit [Fintype ι] [DecidableEq ι] in
lemma exists_single_overlap_slot {m : ℝ} (k : ℕ)
    (g : Fin (k + 1) → SmoothWavepacket)
    {d_g : ℝ}
    (hd_g : ∀ u v : Fin (k + 1), u ≠ v →
      ∀ v₁ ∈ velocitySupport m (g u), ∀ v₂ ∈ velocitySupport m (g v), d_g ≤ ‖v₁ - v₂‖)
    (h₀ : SmoothWavepacket)
    (h_diam : ∀ v₁ ∈ velocitySupport m h₀, ∀ v₂ ∈ velocitySupport m h₀, ‖v₁ - v₂‖ < d_g) :
    ∃ j₀ : Fin (k + 1), ∀ u : Fin (k + 1), u ≠ j₀ → VelocityDisjoint m h₀ (g u) := by
  by_cases h_all : ∀ u : Fin (k + 1), VelocityDisjoint m h₀ (g u)
  · exact ⟨0, fun u _ => h_all u⟩
  · push Not at h_all
    obtain ⟨j₀, hj₀⟩ := h_all
    refine ⟨j₀, fun u hu => ?_⟩
    unfold VelocityDisjoint at hj₀ ⊢
    rw [Set.not_disjoint_iff] at hj₀
    obtain ⟨v_shared, hv_h, hv_j0⟩ := hj₀
    rw [Set.disjoint_left]
    intro v₁ hv₁_h hv₁_u
    have h_lt := h_diam v₁ hv₁_h v_shared hv_h
    have h_ge := hd_g u j₀ hu v₁ hv₁_u v_shared hv_j0
    exact (not_le_of_gt h_lt) h_ge

lemma tsupport_haagRuelleAdjCoreIndexedTest_subset
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ)
    (β : ι) (x : Fin 1 → Fin 4 → ℝ)
    (hx : x ∈ tsupport (haagRuelleAdjCoreIndexedTest D s f r hr t β : (Fin 1 → Fin 4 → ℝ) → ℂ)) :
    ∃ α₀ : ι, x ∈
      tsupport (haagRuelleCoreIndexedTest D s f r hr t α₀ : (Fin 1 → Fin 4 → ℝ) → ℂ) := by
  by_contra h_none
  push Not at h_none
  let K : Set (Fin 1 → Fin 4 → ℝ) :=
    ⋃ α₀ : ι, tsupport (haagRuelleCoreIndexedTest D s f r hr t α₀ : (Fin 1 → Fin 4 → ℝ) → ℂ)
  have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_tsupport _
  have h_sub : Function.support
      (haagRuelleAdjCoreIndexedTest D s f r hr t β : (Fin 1 → Fin 4 → ℝ) → ℂ) ⊆ K := by
    intro y hy
    by_contra hyK
    have hy_all : ∀ α₀ : ι, haagRuelleCoreIndexedTest D s f r hr t α₀ y = 0 := by
      intro α₀
      refine image_eq_zero_of_notMem_tsupport ?_
      intro hmem
      exact hyK (Set.mem_iUnion.mpr ⟨α₀, hmem⟩)
    apply hy
    dsimp [haagRuelleAdjCoreIndexedTest, starIndexedTest]
    rw [schwartzMap_sum_apply]
    refine Finset.sum_eq_zero fun α₀ _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, schwartzConj_apply, hy_all α₀, star_zero, mul_zero]
  have hxK : x ∈ K := closure_minimal h_sub hK_closed hx
  rw [Set.mem_iUnion] at hxK
  obtain ⟨α₀, hα₀⟩ := hxK
  exact h_none α₀ hα₀

lemma norm_haagRuelleAdjApply_chain_single_overlap_sub_rapid_decay
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s₀ : Fin D.mode.ν) (h₀ : SmoothWavepacket)
    (s₂ : Fin (k + 1) → Fin D.mode.ν) (g : Fin (k + 1) → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (g i) (g j))
    (j₀ : Fin (k + 1)) (hj₀ : ∀ u : Fin (k + 1), u ≠ j₀ → VelocityDisjoint m h₀ (g u))
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖wightmanIndexedVec D.wightman.WData (k + 2)
          (haagRuelleAdjApply D s₀ h₀ t (k + 1) (haagRuelleChain D (k + 1) s₂ g t)) -
        (η ^ j₀.val * ⟪fockOneParticleVec D.mode.ν s₀ h₀,
            fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ) •
          haagRuelleChainVec D k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove) t‖ *
        (1 + |t|) ^ N ≤ C := by
  let s₂' : Fin k → Fin D.mode.ν := s₂ ∘ j₀.succAbove
  let g' : Fin k → SmoothWavepacket := g ∘ j₀.succAbove
  let w_in : Fin (k + 2) → SmoothWavepacket := Fin.cons h₀ g
  let w_disj : Fin (k + 2) → Fin (k + 2) → Prop := fun a b =>
    a ≠ b ∧ ¬ (a = 0 ∧ b = j₀.succ) ∧ ¬ (a = j₀.succ ∧ b = 0)
  have h_w_disj : ∀ a b : Fin (k + 2), w_disj a b → VelocityDisjoint m (w_in a) (w_in b) := by
    rintro a b ⟨hab, h1, h2⟩
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨va, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨vb, rfl⟩
    · exact False.elim (hab rfl)
    · have hne : vb ≠ j₀ := fun h => h1 ⟨rfl, congrArg Fin.succ h⟩
      exact hj₀ vb hne
    · have hne : va ≠ j₀ := fun h => h2 ⟨congrArg Fin.succ h, rfl⟩
      exact (hj₀ va hne).symm
    · have hne : va ≠ vb := fun h => hab (congrArg Fin.succ h)
      exact hg hne
  let d_of : Fin (k + 2) × Fin (k + 2) → ℝ := fun ab =>
    if hab : w_disj ab.1 ab.2 then
      (exists_pos_sep_of_velocityDisjoint D.hm (h_w_disj ab.1 ab.2 hab)).choose
    else 1
  have hd_pos : ∀ ab : Fin (k + 2) × Fin (k + 2), 0 < d_of ab := fun ab => by
    dsimp [d_of]
    by_cases hab : w_disj ab.1 ab.2
    · rw [dite_eq_left hab]
      exact (exists_pos_sep_of_velocityDisjoint D.hm (h_w_disj ab.1 ab.2 hab)).choose_spec.1
    · rw [dite_eq_right hab]
      exact zero_lt_one
  let d_min : ℝ := Finset.univ.inf' ⟨(0, 0), Finset.mem_univ _⟩ d_of
  have hdmin_pos : 0 < d_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ab _ => hd_pos ab
  let r_cone : ℝ := d_min / 6
  have hr_cone : 0 < r_cone := by positivity
  let Ψ : Fin (k + 2) → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    Fin.cons (haagRuelleAdjIndexedTest D s₀ h₀) (fun u t => haagRuelleIndexedTest D (s₂ u) (g u) t)
  let Φ : Fin (k + 2) → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    Fin.cons (haagRuelleAdjCoreIndexedTest D s₀ h₀ r_cone hr_cone)
      (fun u t => haagRuelleCoreIndexedTest D (s₂ u) (g u) r_cone hr_cone t)
  let Θ_full : Fin (k + 2) → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t =>
    if hi : i.val < k then haagRuelleIndexedTest D (s₂' ⟨i.val, hi⟩) (g' ⟨i.val, hi⟩) t
    else if i.val = k then haagRuelleAdjIndexedTest D s₀ h₀ t
    else haagRuelleIndexedTest D (s₂ j₀) (g j₀) t
  let Θ_core : Fin (k + 2) → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t =>
    if hi : i.val < k then
      haagRuelleCoreIndexedTest D (s₂' ⟨i.val, hi⟩) (g' ⟨i.val, hi⟩) r_cone hr_cone t
    else if i.val = k then haagRuelleAdjCoreIndexedTest D s₀ h₀ r_cone hr_cone t
    else haagRuelleCoreIndexedTest D (s₂ j₀) (g j₀) r_cone hr_cone t
  have hΨ_poly : ∀ i : Fin (k + 2), IndexedTestPolyGrowth (Ψ i) :=
    Fin.cases (indexedTestPolyGrowth_haagRuelleAdj D s₀ h₀)
      (fun u => indexedTestPolyGrowth_haagRuelle D (s₂ u) (g u))
  have hΦ_poly : ∀ i : Fin (k + 2), IndexedTestPolyGrowth (Φ i) :=
    Fin.cases (indexedTestPolyGrowth_haagRuelleAdjCore D s₀ h₀ r_cone hr_cone)
      (fun u => indexedTestPolyGrowth_haagRuelleCore D (s₂ u) (g u) r_cone hr_cone)
  have hΘ_full_poly : ∀ i : Fin (k + 2), IndexedTestPolyGrowth (Θ_full i) := fun i => by
    dsimp [Θ_full]
    split_ifs
    · exact indexedTestPolyGrowth_haagRuelle D _ _
    · exact indexedTestPolyGrowth_haagRuelleAdj D s₀ h₀
    · exact indexedTestPolyGrowth_haagRuelle D _ _
  have hΘ_core_poly : ∀ i : Fin (k + 2), IndexedTestPolyGrowth (Θ_core i) := fun i => by
    dsimp [Θ_core]
    split_ifs
    · exact indexedTestPolyGrowth_haagRuelleCore D _ _ r_cone hr_cone
    · exact indexedTestPolyGrowth_haagRuelleAdjCore D s₀ h₀ r_cone hr_cone
    · exact indexedTestPolyGrowth_haagRuelleCore D _ _ r_cone hr_cone
  have h_diff_ΨΦ : ∀ i : Fin (k + 2), IndexedTestRapidDecay (fun t α => Ψ i t α - Φ i t α) :=
    Fin.cases (by
        have h_sub : (fun t α => Ψ 0 t α - Φ 0 t α) =
            fun t => haagRuelleAdjTailIndexedTest D s₀ h₀ r_cone hr_cone t := by
          ext t α x
          simp only [Ψ, Φ, Fin.cons_zero]
          rw [← haagRuelleAdjIndexedTest_sub_core D s₀ h₀ r_cone hr_cone t α]
        rw [h_sub]
        exact indexedTestRapidDecay_haagRuelleAdjTail D s₀ h₀ r_cone hr_cone)
      (fun u => by
        have h_sub : (fun t α => Ψ u.succ t α - Φ u.succ t α) =
            fun t => haagRuelleTailIndexedTest D (s₂ u) (g u) r_cone hr_cone t := by
          ext t α x
          simp only [Ψ, Φ, Fin.cons_succ]
          rw [← haagRuelleIndexedTest_sub_core D (s₂ u) (g u) r_cone hr_cone t α]
        rw [h_sub]
        exact indexedTestRapidDecay_haagRuelleTail D (s₂ u) (g u) r_cone hr_cone)
  have h_diff_Θ : ∀ i : Fin (k + 2),
      IndexedTestRapidDecay (fun t α => Θ_core i t α - Θ_full i t α) := fun i => by
    have h_neg : (fun t α => Θ_core i t α - Θ_full i t α) =
        fun t α => -(Θ_full i t α - Θ_core i t α) := by
      ext t α x
      simp [neg_sub]
    rw [h_neg]
    refine indexedTestRapidDecay_neg ?_
    dsimp [Θ_full, Θ_core]
    by_cases hi : i.val < k
    · simp only [dite_eq_left hi]
      have h_sub : (fun t α => haagRuelleIndexedTest D (s₂' ⟨i.val, hi⟩) (g' ⟨i.val, hi⟩) t α -
          haagRuelleCoreIndexedTest D (s₂' ⟨i.val, hi⟩) (g' ⟨i.val, hi⟩) r_cone hr_cone t α) =
          fun t =>
            haagRuelleTailIndexedTest D (s₂' ⟨i.val, hi⟩) (g' ⟨i.val, hi⟩) r_cone hr_cone t := by
        ext t α x
        rw [← haagRuelleIndexedTest_sub_core]
      rw [h_sub]
      exact indexedTestRapidDecay_haagRuelleTail D _ _ r_cone hr_cone
    · by_cases hik : i.val = k
      · simp only [dite_eq_right hi, ite_eq_left hik]
        have h_sub : (fun t α => haagRuelleAdjIndexedTest D s₀ h₀ t α -
            haagRuelleAdjCoreIndexedTest D s₀ h₀ r_cone hr_cone t α) =
            fun t => haagRuelleAdjTailIndexedTest D s₀ h₀ r_cone hr_cone t := by
          ext t α x
          rw [← haagRuelleAdjIndexedTest_sub_core]
        rw [h_sub]
        exact indexedTestRapidDecay_haagRuelleAdjTail D s₀ h₀ r_cone hr_cone
      · simp only [dite_eq_right hi, ite_eq_right hik]
        have h_sub : (fun t α => haagRuelleIndexedTest D (s₂ j₀) (g j₀) t α -
            haagRuelleCoreIndexedTest D (s₂ j₀) (g j₀) r_cone hr_cone t α) =
            fun t => haagRuelleTailIndexedTest D (s₂ j₀) (g j₀) r_cone hr_cone t := by
          ext t α x
          rw [← haagRuelleIndexedTest_sub_core]
        rw [h_sub]
        exact indexedTestRapidDecay_haagRuelleTail D _ _ r_cone hr_cone
  obtain ⟨C1, hC1_nn, hC1_bd⟩ :=
    norm_indexedChain_sub_rapid_decay D.wightman.WData (k + 2) Ψ Φ hΨ_poly hΦ_poly h_diff_ΨΦ N
  obtain ⟨C2, hC2_nn, hC2_bd⟩ := norm_indexedChain_sub_rapid_decay D.wightman.WData (k + 2)
    Θ_core Θ_full hΘ_core_poly hΘ_full_poly h_diff_Θ N
  let η_pow : ℂ := η ^ j₀.val
  have h_η_norm : ‖η_pow‖ = 1 := by
    dsimp [η_pow]
    rw [norm_pow]
    rcases D.mode.hη with h1 | h1 <;> simp [h1]
  let c_vac : ℂ := ⟪fockOneParticleVec D.mode.ν s₀ h₀, fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ
  obtain ⟨deg_p, C_p, hCp_nn, hCp_bd⟩ :=
    norm_indexedChain_poly_growth D.wightman.WData (k + 2) Ψ hΨ_poly
  let Ψ_tail : Fin k → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun i t => haagRuelleIndexedTest D (s₂' i) (g' i) t
  obtain ⟨deg_q, C_q, hCq_nn, hCq_bd⟩ :=
    norm_indexedChain_poly_growth D.wightman.WData k Ψ_tail
      (fun i => indexedTestPolyGrowth_haagRuelle D (s₂' i) (g' i))
  let C_small : ℝ := C_p * 2 ^ (deg_p + N) + ‖c_vac‖ * (C_q * 2 ^ (deg_q + N))
  let C_large : ℝ := C1 + C2
  refine ⟨max C_small C_large, le_trans (by positivity) (le_max_left _ _), fun t => ?_⟩
  have h_lhs_eq : haagRuelleAdjApply D s₀ h₀ t (k + 1) (haagRuelleChain D (k + 1) s₂ g t) =
      indexedChain ι (k + 2) (fun i => Ψ i t) := by
    dsimp [haagRuelleAdjApply, haagRuelleChain, indexedChain, Ψ]
    rfl
  have h_contract : wightmanIndexedVec D.wightman.WData (k + 2)
      (indexedChain ι (k + 2) (fun i => Θ_full i t)) =
      c_vac • haagRuelleChainVec D k s₂' g' t := by
    have h_tail_eq :
        wightmanIndexedVec D.wightman.WData 2
          (indexedChain ι 2 (fun u => Θ_full (Fin.natAdd k u) t)) =
          c_vac • D.vacuum := by
      have h_pair : indexedChain ι 2 (fun u => Θ_full (Fin.natAdd k u) t) =
          haagRuelleAdjApply D s₀ h₀ t 1
            (haagRuelleApply D (s₂ j₀) (g j₀) t 0 (vacuumIndexedSchwartz ι)) := by
        dsimp [haagRuelleAdjApply, haagRuelleApply, indexedChain]
        have h0 : Θ_full (Fin.natAdd k 0) t = haagRuelleAdjIndexedTest D s₀ h₀ t := by
          dsimp [Θ_full]
          simp
        have h1 : Θ_full (Fin.natAdd k 1) t = haagRuelleIndexedTest D (s₂ j₀) (g j₀) t := by
          dsimp [Θ_full]
          rw [dite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h0]
        refine congrArg (indexedPrepend 1 (haagRuelleAdjIndexedTest D s₀ h₀ t)) ?_
        refine congrArg (fun Ψ => indexedPrepend 0 Ψ (vacuumIndexedSchwartz ι)) ?_
        have h1' : Θ_full (Fin.natAdd k (0 : Fin 1).succ) t = Θ_full (Fin.natAdd k 1) t := rfl
        exact h1'.trans h1
      rw [h_pair]
      exact haagRuelleAdjApply_haagRuelleApply_vacuum_eq_fock D s₀ (s₂ j₀) h₀ (g j₀) t t
    have h_con := wightmanIndexedVec_indexedChain_contract_right D.wightman.WData k 2
      (fun i => Θ_full i t) h_tail_eq
    rw [h_con]
    congr 1
    dsimp [haagRuelleChainVec, haagRuelleChain]
    refine congrArg (wightmanIndexedVec D.wightman.WData k ∘ indexedChain ι k) ?_
    funext i
    simp [Θ_full, Fin.castAdd, i.isLt]
  have h_rhs_eq : (η_pow * c_vac) • haagRuelleChainVec D k s₂' g' t =
      η_pow • wightmanIndexedVec D.wightman.WData (k + 2)
        (indexedChain ι (k + 2) (fun i => Θ_full i t)) := by
    rw [h_contract, smul_smul]
  rw [h_lhs_eq]
  have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
  by_cases ht1 : |t| < 1
  · have ht2 : 1 + |t| ≤ 2 := by linarith
    have ht_ge0 : 0 ≤ 1 + |t| := by positivity
    have h_tail_eq : haagRuelleChainVec D k s₂' g' t =
        wightmanIndexedVec D.wightman.WData k (indexedChain ι k (fun i => Ψ_tail i t)) := rfl
    calc ‖wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t)) -
            (η_pow * c_vac) • haagRuelleChainVec D k s₂' g' t‖ * (1 + |t|) ^ N
        ≤ (‖wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t))‖ +
              ‖(η_pow * c_vac) • haagRuelleChainVec D k s₂' g' t‖) * (1 + |t|) ^ N :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht_nn
      _ = ‖wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t))‖ *
              (1 + |t|) ^ N +
            ‖c_vac‖ * (‖wightmanIndexedVec D.wightman.WData k
              (indexedChain ι k (fun i => Ψ_tail i t))‖ * (1 + |t|) ^ N) := by
          rw [norm_smul, norm_mul, h_η_norm, one_mul, h_tail_eq, add_mul]
          ring
      _ ≤ C_p * (1 + |t|) ^ deg_p * (1 + |t|) ^ N +
            ‖c_vac‖ * (C_q * (1 + |t|) ^ deg_q * (1 + |t|) ^ N) :=
          add_le_add (mul_le_mul_of_nonneg_right (hCp_bd t) ht_nn)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCq_bd t) ht_nn)
              (norm_nonneg _))
      _ ≤ C_p * 2 ^ (deg_p + N) + ‖c_vac‖ * (C_q * 2 ^ (deg_q + N)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          · calc C_p * (1 + |t|) ^ deg_p * (1 + |t|) ^ N
                ≤ C_p * 2 ^ deg_p * 2 ^ N := mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_ge0 ht2 _) hCp_nn)
                    (pow_le_pow_left₀ ht_ge0 ht2 _) ht_nn (by positivity)
              _ = C_p * 2 ^ (deg_p + N) := by rw [pow_add]; ring
          · calc C_q * (1 + |t|) ^ deg_q * (1 + |t|) ^ N
                ≤ C_q * 2 ^ deg_q * 2 ^ N := mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_ge0 ht2 _) hCq_nn)
                    (pow_le_pow_left₀ ht_ge0 ht2 _) ht_nn (by positivity)
              _ = C_q * 2 ^ (deg_q + N) := by rw [pow_add]; ring
      _ = C_small := rfl
      _ ≤ max C_small C_large := le_max_left _ _
  · have ht_ge : 1 ≤ |t| := not_lt.mp ht1
    have h_sep_cone : ∀ a b : Fin (k + 2), w_disj a b →
        ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        x₁ ∈ tsupport (Φ a t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        x₂ ∈ tsupport (Φ b t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0) := by
      intro a b hab α₁ α₂ x₁ x₂ hx₁ hx₂
      have h_core_tsup : ∀ c : Fin (k + 2), ∀ (α : ι) (y : Fin 1 → Fin 4 → ℝ),
          y ∈ tsupport (Φ c t α : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          ∃ γ : ι, y ∈ tsupport (velocityConeCutoff m D.hm
            (dualModeWavepacket D (Fin.cases s₀ s₂ c) γ (w_in c)) r_cone hr_cone t) := by
        intro c α y hy
        refine Fin.cases ?_ ?_ c α y hy
        · intro α' y' hy'
          obtain ⟨γ, hγ⟩ := tsupport_haagRuelleAdjCoreIndexedTest_subset D s₀ h₀ r_cone hr_cone t
            α' y' hy'
          exact ⟨γ, tsupport_timeModCoreTestFn_subset D.hm
            (dualModeWavepacket D s₀ γ h₀) _ _ _ r_cone hr_cone t hγ⟩
        · intro uc α' y' hy'
          exact ⟨α', tsupport_timeModCoreTestFn_subset D.hm
            (dualModeWavepacket D (s₂ uc) α' (g uc)) _ _ _ r_cone hr_cone t hy'⟩
      obtain ⟨γ₁, hγ₁⟩ := h_core_tsup a α₁ x₁ hx₁
      obtain ⟨γ₂, hγ₂⟩ := h_core_tsup b α₂ x₂ hx₂
      have hd_le : 5 * r_cone ≤ d_of (a, b) := by
        have h1 : d_min ≤ d_of (a, b) := Finset.inf'_le d_of (Finset.mem_univ _)
        dsimp [r_cone]
        linarith
      have h_sep_orig := (exists_pos_sep_of_velocityDisjoint D.hm (h_w_disj a b hab)).choose_spec.2
      have h_sep_d : ∀ v₁ ∈ velocitySupport m
            (dualModeWavepacket D (Fin.cases s₀ s₂ a) γ₁ (w_in a)),
          ∀ v₂ ∈ velocitySupport m
            (dualModeWavepacket D (Fin.cases s₀ s₂ b) γ₂ (w_in b)),
          d_of (a, b) ≤ ‖v₁ - v₂‖ := fun v₁ hv₁ v₂ hv₂ => by
        have h_eq_d : d_of (a, b) =
            (exists_pos_sep_of_velocityDisjoint D.hm (h_w_disj a b hab)).choose := by
          dsimp [d_of]
          exact dite_eq_left hab
        rw [h_eq_d]
        exact h_sep_orig v₁ (velocitySupport_dualModeWavepacket_subset D _ γ₁ (w_in a) hv₁)
          v₂ (velocitySupport_dualModeWavepacket_subset D _ γ₂ (w_in b) hv₂)
      exact spacelike_velocityConeCutoffs_of_radius D.hm hr_cone hd_le h_sep_d ht_ge hγ₁ hγ₂
    let m₁ : ℕ := k - j₀.val
    have hm₁ : j₀.succ.val + m₁ < k + 2 := by dsimp [m₁]; omega
    have hsp₁ : ∀ u : Fin m₁, ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        x₁ ∈ tsupport (Φ j₀.succ t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        x₂ ∈ tsupport (Φ ⟨j₀.succ.val + 1 + u.val, by omega⟩ t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0) := fun u => by
      have hw : w_disj j₀.succ ⟨j₀.succ.val + 1 + u.val, by omega⟩ := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · intro h; have hv := congrArg Fin.val h.1; simp at hv
        · intro h; have hv := congrArg Fin.val h.2; simp at hv
      exact h_sep_cone j₀.succ ⟨j₀.succ.val + 1 + u.val, by omega⟩ hw
    obtain ⟨σ₁, ⟨hσ₁_last, hσ₁_lt, hσ₁_mid, _⟩, hvec₁⟩ :=
      wightmanIndexedVec_indexedChain_move_right D.wightman.WData D.locality (k + 2)
        (fun i => Φ i t) j₀.succ m₁ hm₁ hsp₁
    have hσ₁_0 : σ₁ 0 = 0 := hσ₁_lt 0 (Nat.zero_lt_succ _)
    have hσ₁_end : σ₁ (Fin.last (k + 1)) = j₀.succ := by
      have h_eq : (Fin.last (k + 1) : Fin (k + 2)) = ⟨j₀.succ.val + m₁, hm₁⟩ := by
        ext; dsimp [m₁]; omega
      rw [h_eq, hσ₁_last]
    have hσ₁_mid_val : ∀ p : Fin k, σ₁ p.castSucc.succ = (j₀.succAbove p).succ := by
      intro p
      by_cases hpj : p.val < j₀.val
      · have hp_lt : p.castSucc.succ.val < j₀.succ.val := by simp [hpj]
        rw [hσ₁_lt p.castSucc.succ hp_lt]
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hpj, ↓reduceIte]
      · have hp_ge : j₀.val ≤ p.val := not_lt.mp hpj
        let u : Fin m₁ := ⟨p.val - j₀.val, by dsimp [m₁]; omega⟩
        have h_eq : p.castSucc.succ = ⟨j₀.succ.val + u.val, by omega⟩ := by
          ext; dsimp [u]; omega
        rw [h_eq, hσ₁_mid u]
        ext
        simp only [Fin.val_succ, Fin.succAbove]
        split_ifs with hlt
        · simp [Fin.lt_def] at hlt; omega
        · dsimp [u]; omega
    let Φ₁ : Fin (k + 2) → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := (fun i => Φ i t) ∘ σ₁
    have hm₂ : (0 : Fin (k + 2)).val + k < k + 2 := by simp
    have hsp₂ : ∀ u : Fin k, ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        x₁ ∈ tsupport (Φ₁ 0 α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        x₂ ∈ tsupport (Φ₁ ⟨0 + 1 + u.val, by omega⟩ α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0) := by
      intro u α₁ α₂ x₁ x₂ hx₁ hx₂
      have hu_eq : (⟨0 + 1 + u.val, by omega⟩ : Fin (k + 2)) = u.castSucc.succ := by
        ext; dsimp; omega
      dsimp [Φ₁] at hx₁ hx₂
      rw [hσ₁_0] at hx₁
      rw [hu_eq, hσ₁_mid_val u] at hx₂
      have hw : w_disj 0 (j₀.succAbove u).succ := by
        refine ⟨(Fin.succ_ne_zero _).symm, ?_, ?_⟩
        · intro h
          exact Fin.succAbove_ne j₀ u (Fin.succ_inj.mp h.2)
        · intro h
          exact Fin.succ_ne_zero j₀ h.1.symm
      exact h_sep_cone 0 (j₀.succAbove u).succ hw α₁ α₂ x₁ x₂ hx₁ hx₂
    obtain ⟨σ₂, ⟨hσ₂_k, _, hσ₂_mid, hσ₂_gt⟩, hvec₂⟩ :=
      wightmanIndexedVec_indexedChain_move_right D.wightman.WData D.locality (k + 2)
        Φ₁ 0 k hm₂ hsp₂
    have h_final_fn : (Φ₁ ∘ σ₂) = fun i => Θ_core i t := by
      funext i α
      ext x
      dsimp [Φ₁, Θ_core]
      by_cases hi : i.val < k
      · rw [dite_eq_left hi]
        have hσ_val : σ₂ i = ⟨0 + 1 + i.val, by omega⟩ :=
          (congrArg σ₂ (by ext; simp)).trans (hσ₂_mid ⟨i.val, hi⟩)
        rw [hσ_val]
        have h_succ : (⟨0 + 1 + i.val, by omega⟩ : Fin (k + 2)) =
            (⟨i.val, hi⟩ : Fin k).castSucc.succ := by
          ext
          dsimp
          omega
        rw [h_succ, hσ₁_mid_val ⟨i.val, hi⟩]
        rfl
      · rw [dite_eq_right hi]
        by_cases hik : i.val = k
        · rw [ite_eq_left hik]
          have hσ_val : σ₂ i = 0 := (congrArg σ₂ (by ext; dsimp; omega)).trans hσ₂_k
          rw [hσ_val, hσ₁_0]
          rfl
        · rw [ite_eq_right hik]
          have hi_gt : (0 : Fin (k + 2)).val + k < i.val := by simp; omega
          have hi_last : i = Fin.last (k + 1) := by ext; simp; omega
          rw [hσ₂_gt i hi_gt, hi_last, hσ₁_end]
          rfl
    have h_eta_eq : η ^ m₁ * η ^ k = η_pow := by
      rw [← pow_add]
      have hexp : m₁ + k = 2 * (k - j₀.val) + j₀.val := by dsimp [m₁]; omega
      rw [hexp, pow_add, pow_mul]
      rcases D.mode.hη with h1 | h1 <;> simp [h1, η_pow]
    have h_core_eq :
        wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Φ i t)) =
          η_pow • wightmanIndexedVec D.wightman.WData (k + 2)
            (indexedChain ι (k + 2) (fun i => Θ_core i t)) := by
      rw [hvec₁]
      change η ^ m₁ • wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) Φ₁) = _
      rw [hvec₂, h_final_fn, smul_smul, h_eta_eq]
    have h_split :
        wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t)) -
          (η_pow * c_vac) • haagRuelleChainVec D k s₂' g' t =
        (wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t)) -
            wightmanIndexedVec D.wightman.WData (k + 2)
              (indexedChain ι (k + 2) (fun i => Φ i t))) +
          η_pow •
            (wightmanIndexedVec D.wightman.WData (k + 2)
                (indexedChain ι (k + 2) (fun i => Θ_core i t)) -
              wightmanIndexedVec D.wightman.WData (k + 2)
                (indexedChain ι (k + 2) (fun i => Θ_full i t))) := by
      rw [h_rhs_eq, smul_sub, ← h_core_eq]
      abel
    calc ‖wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t)) -
            (η_pow * c_vac) • haagRuelleChainVec D k s₂' g' t‖ * (1 + |t|) ^ N
        ≤ (‖wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t)) -
                wightmanIndexedVec D.wightman.WData (k + 2)
                  (indexedChain ι (k + 2) (fun i => Φ i t))‖ +
              ‖η_pow •
                (wightmanIndexedVec D.wightman.WData (k + 2)
                    (indexedChain ι (k + 2) (fun i => Θ_core i t)) -
                  wightmanIndexedVec D.wightman.WData (k + 2)
                    (indexedChain ι (k + 2) (fun i => Θ_full i t)))‖) * (1 + |t|) ^ N := by
          rw [h_split]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) ht_nn
      _ = ‖wightmanIndexedVec D.wightman.WData (k + 2) (indexedChain ι (k + 2) (fun i => Ψ i t)) -
              wightmanIndexedVec D.wightman.WData (k + 2)
                (indexedChain ι (k + 2) (fun i => Φ i t))‖ * (1 + |t|) ^ N +
            ‖wightmanIndexedVec D.wightman.WData (k + 2)
                (indexedChain ι (k + 2) (fun i => Θ_core i t)) -
              wightmanIndexedVec D.wightman.WData (k + 2)
                (indexedChain ι (k + 2) (fun i => Θ_full i t))‖ * (1 + |t|) ^ N := by
          rw [norm_smul, h_η_norm, one_mul, add_mul]
      _ ≤ C1 + C2 := add_le_add (hC1_bd t) (hC2_bd t)
      _ = C_large := rfl
      _ ≤ max C_small C_large := le_max_right _ _

lemma tendsto_haagRuelleAdjApply_chain_single_overlap
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot] (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0))
    (L : ∀ (r : ℕ), (Fin r → Fin D.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → D.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec D r s f) F (𝓝 (L r s f hf)))
    (k : ℕ) (s₀ : Fin D.mode.ν) (h₀ : SmoothWavepacket)
    (s₂ : Fin (k + 1) → Fin D.mode.ν) (g : Fin (k + 1) → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (g i) (g j))
    (j₀ : Fin (k + 1)) (hj₀ : ∀ u : Fin (k + 1), u ≠ j₀ → VelocityDisjoint m h₀ (g u)) :
    Tendsto (fun t : ℝ => wightmanIndexedVec D.wightman.WData (k + 2)
        (haagRuelleAdjApply D s₀ h₀ t (k + 1) (haagRuelleChain D (k + 1) s₂ g t))) F
      (𝓝 ((η ^ j₀.val * ⟪fockOneParticleVec D.mode.ν s₀ h₀,
          fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ) •
        L k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove)
          (fun _ _ hij => hg ((Fin.succAbove_right_injective).ne hij)))) := by
  let c : ℂ := η ^ j₀.val * ⟪fockOneParticleVec D.mode.ν s₀ h₀,
    fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ
  let v_tail := L k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove)
    (fun _ _ hij => hg ((Fin.succAbove_right_injective).ne hij))
  have h_lim_rhs : Tendsto (fun t : ℝ =>
      c • haagRuelleChainVec D k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove) t) F (𝓝 (c • v_tail)) :=
    (hL k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove)
      (fun _ _ hij => hg ((Fin.succAbove_right_injective).ne hij))).const_smul c
  obtain ⟨C, _, hC_bd⟩ :=
    norm_haagRuelleAdjApply_chain_single_overlap_sub_rapid_decay D k s₀ h₀ s₂ g hg j₀ hj₀ 1
  have h_diff : Tendsto (fun t : ℝ => wightmanIndexedVec D.wightman.WData (k + 2)
        (haagRuelleAdjApply D s₀ h₀ t (k + 1) (haagRuelleChain D (k + 1) s₂ g t)) -
      c • haagRuelleChainVec D k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove) t) F (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hF_inv.const_mul C)
      (fun t => norm_nonneg _) (fun t => ?_))
    have ht_pos : 0 < 1 + |t| := by positivity
    exact (le_mul_inv_iff₀ ht_pos).mpr (by simpa [pow_one] using hC_bd t)
  simpa using h_diff.add h_lim_rhs

theorem tendsto_haagRuelleAdjApply_chain_single_overlap_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s₀ : Fin D.mode.ν) (h₀ : SmoothWavepacket)
    (s₂ : Fin (k + 1) → Fin D.mode.ν) (g : Fin (k + 1) → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (g i) (g j))
    (j₀ : Fin (k + 1)) (hj₀ : ∀ u : Fin (k + 1), u ≠ j₀ → VelocityDisjoint m h₀ (g u)) :
    Tendsto (fun t : ℝ => wightmanIndexedVec D.wightman.WData (k + 2)
        (haagRuelleAdjApply D s₀ h₀ t (k + 1) (haagRuelleChain D (k + 1) s₂ g t))) atTop
      (𝓝 ((η ^ j₀.val * ⟪fockOneParticleVec D.mode.ν s₀ h₀,
          fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ) •
        haagRuelleOutVec D k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove)
          (fun _ _ hij => hg ((Fin.succAbove_right_injective).ne hij)))) :=
  tendsto_haagRuelleAdjApply_chain_single_overlap D tendsto_inv_one_add_abs_atTop
    (haagRuelleOutVec D) (tendsto_haagRuelleChainVec_atTop D) k s₀ h₀ s₂ g hg j₀ hj₀

theorem tendsto_haagRuelleAdjApply_chain_single_overlap_atBot
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (s₀ : Fin D.mode.ν) (h₀ : SmoothWavepacket)
    (s₂ : Fin (k + 1) → Fin D.mode.ν) (g : Fin (k + 1) → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin (k + 1) => VelocityDisjoint m (g i) (g j))
    (j₀ : Fin (k + 1)) (hj₀ : ∀ u : Fin (k + 1), u ≠ j₀ → VelocityDisjoint m h₀ (g u)) :
    Tendsto (fun t : ℝ => wightmanIndexedVec D.wightman.WData (k + 2)
        (haagRuelleAdjApply D s₀ h₀ t (k + 1) (haagRuelleChain D (k + 1) s₂ g t))) atBot
      (𝓝 ((η ^ j₀.val * ⟪fockOneParticleVec D.mode.ν s₀ h₀,
          fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ) •
        haagRuelleInVec D k (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove)
          (fun _ _ hij => hg ((Fin.succAbove_right_injective).ne hij)))) :=
  tendsto_haagRuelleAdjApply_chain_single_overlap D tendsto_inv_one_add_abs_atBot
    (haagRuelleInVec D) (tendsto_haagRuelleChainVec_atBot D) k s₀ h₀ s₂ g hg j₀ hj₀

omit [Fintype ι] [DecidableEq ι] in
def finConsPermFun {k : ℕ} (j₀ : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    Fin (k + 1) → Fin (k + 1) :=
  Fin.cases j₀ (fun u => j₀.succAbove (τ u))

omit [Fintype ι] [DecidableEq ι] in
lemma injective_finConsPermFun {k : ℕ} (j₀ : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    Function.Injective (finConsPermFun j₀ τ) := by
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨u, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨v, rfl⟩
  · rfl
  · exact False.elim ((Fin.succAbove_ne j₀ (τ v)).symm hab)
  · exact False.elim (Fin.succAbove_ne j₀ (τ u) hab)
  · dsimp [finConsPermFun] at hab
    exact congrArg Fin.succ (τ.injective (Fin.succAbove_right_injective hab))

omit [Fintype ι] [DecidableEq ι] in
def finConsPerm {k : ℕ} (j₀ : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (finConsPermFun j₀ τ)
    ((Finite.injective_iff_bijective).mp (injective_finConsPermFun j₀ τ))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma finConsPerm_zero {k : ℕ} (j₀ : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    finConsPerm j₀ τ 0 = j₀ := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma finConsPerm_succ {k : ℕ} (j₀ : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) (u : Fin k) :
    finConsPerm j₀ τ u.succ = j₀.succAbove (τ u) := rfl

omit [Fintype ι] [DecidableEq ι] in
def finConsPermEquiv (k : ℕ) :
    Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (fun p : Fin (k + 1) × Equiv.Perm (Fin k) => finConsPerm p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨j₁, τ₁⟩ ⟨j₂, τ₂⟩ h => by
      have hj : j₁ = j₂ := by
        have h0 := congrArg (fun σ => σ 0) h
        simpa using h0
      subst hj
      congr 1
      ext u
      have hu := congrArg (fun σ => σ u.succ) h
      simp only [finConsPerm_succ] at hu
      exact congrArg Fin.val (Fin.succAbove_right_injective hu), by
      simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial_succ]⟩)

omit [Fintype ι] [DecidableEq ι] in
lemma permInversions_finConsPerm {k : ℕ} (j₀ : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    permInversions (finConsPerm j₀ τ) = j₀.val + permInversions τ := by
  let S_all : Finset (Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.filter (fun ij : Fin (k + 1) × Fin (k + 1) =>
      ij.1 < ij.2 ∧ finConsPerm j₀ τ ij.2 < finConsPerm j₀ τ ij.1)
  let S_zero : Finset (Fin (k + 1) × Fin (k + 1)) := S_all.filter (fun ij => ij.1 = 0)
  let S_succ : Finset (Fin (k + 1) × Fin (k + 1)) := S_all.filter (fun ij => ij.1 ≠ 0)
  have h_part : S_all.card = S_zero.card + S_succ.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun ij : Fin (k + 1) × Fin (k + 1) => ij.1 = 0)]
  have h_zero_card : S_zero.card = j₀.val := by
    let T : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => x.castSucc < j₀)
    have hT_card : T.card = j₀.val := by
      have h_eq : T = Finset.univ.filter (fun x : Fin k => x.val < j₀.val) := by
        ext x
        simp [T, Fin.lt_def]
      rw [h_eq]
      symm
      conv_lhs => rw [← Finset.card_fin j₀.val]
      refine Finset.card_bij (fun (x : Fin j₀.val) _ => (⟨x.val, by omega⟩ : Fin k)) ?_ ?_ ?_
      · intro x _
        simp [x.isLt]
      · intro x₁ _ x₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hy⟩, Finset.mem_univ _, ?_⟩
        ext
        rfl
    rw [← hT_card]
    symm
    refine Finset.card_bij (fun (x : Fin k) _ => ((0 : Fin (k + 1)), (τ.symm x).succ)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, Fin.succ_pos _, ?_⟩, rfl⟩
      rw [finConsPerm_zero, finConsPerm_succ]
      simpa using (Fin.succAbove_lt_iff_castSucc_lt j₀ x).mpr hx.2
    · intro x₁ _ x₂ _ h
      have h2 := Fin.succ_inj.mp (congrArg Prod.snd h)
      exact τ.symm.injective h2
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_zero, S_all] at hab
      rcases hab with ⟨⟨h_lt, h_inv⟩, ha0⟩
      subst ha0
      have hb_nz : b ≠ 0 := Fin.ne_zero_of_lt h_lt
      obtain ⟨u, hu⟩ := Fin.exists_succ_eq.mpr hb_nz
      subst hu
      refine ⟨τ u, ?_, by simp⟩
      rw [Finset.mem_filter]
      rw [finConsPerm_zero, finConsPerm_succ] at h_inv
      exact ⟨Finset.mem_univ _, (Fin.succAbove_lt_iff_castSucc_lt j₀ _).mp h_inv⟩
  have h_succ_card : S_succ.card = permInversions τ := by
    dsimp [permInversions]
    symm
    refine Finset.card_bij (fun (uv : Fin k × Fin k) _ => (uv.1.succ, uv.2.succ)) ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      rw [Finset.mem_filter] at huv
      rcases huv with ⟨_, h_lt, h_inv⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr h_lt, ?_⟩, Fin.succ_ne_zero u⟩
      simp only [finConsPerm_succ, Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      ext
      · exact congrArg Fin.val (Fin.succ_inj.mp (congrArg Prod.fst h))
      · exact congrArg Fin.val (Fin.succ_inj.mp (congrArg Prod.snd h))
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_succ, S_all] at hab
      rcases hab with ⟨⟨h_lt, h_inv⟩, ha_nz⟩
      have hb_nz : b ≠ 0 := Fin.ne_zero_of_lt h_lt
      obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr ha_nz
      obtain ⟨v, rfl⟩ := Fin.exists_succ_eq.mpr hb_nz
      refine ⟨(u, v), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mp h_lt, ?_⟩
      simp only [finConsPerm_succ, Fin.succAbove] at h_inv
      split_ifs at h_inv <;>
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  exact h_part.trans (by rw [h_zero_card, h_succ_card])

omit [Fintype ι] [DecidableEq ι] in
lemma permInversions_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInversions σ.symm = permInversions σ := by
  unfold permInversions
  refine Finset.card_nbij'
    (fun ij : Fin n × Fin n => (σ.symm ij.2, σ.symm ij.1))
    (fun ij : Fin n × Fin n => (σ ij.2, σ ij.1)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.2, by simpa using h.1⟩
  · intro ⟨a, b⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.2, by simpa using h.1⟩
  · intro ⟨a, b⟩ _
    simp
  · intro ⟨a, b⟩ _
    simp

omit [Fintype ι] [DecidableEq ι] in
lemma inner_fockOneParticleVec_eq_zero_of_disjoint (ν : ℕ) (s₁ s₂ : Fin ν)
    {m : ℝ} (hm : 0 < m) {f g : SmoothWavepacket} (hdisj : VelocityDisjoint m f g) :
    ⟪fockOneParticleVec ν s₁ f, fockOneParticleVec ν s₂ g⟫_ℂ = 0 := by
  rw [inner_fockOneParticleVec_eq]
  split_ifs with hs
  · rw [velocityDisjoint_iff_tsupport_disjoint hm] at hdisj
    have h_zero : (fun p : Fin 3 → ℝ => star (f.amp p) * g.amp p) = 0 := by
      ext p
      by_cases hp : p ∈ tsupport f.amp
      · have hg0 : g.amp p = 0 :=
          image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hdisj hp)
        simp [hg0]
      · have hf0 : f.amp p = 0 := image_eq_zero_of_notMem_tsupport hp
        simp [hf0]
    rw [h_zero]
    simp
  · rfl

lemma inner_haagRuelleLimit_aux
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot] (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0))
    (L : ∀ (r : ℕ), (Fin r → Fin D.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → D.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec D r s f) F (𝓝 (L r s f hf)))
    (r₁ r₂ : ℕ) :
    (∀ (s₁ : Fin r₁ → Fin D.mode.ν) (f : Fin r₁ → SmoothWavepacket)
        (hf : Pairwise fun i j : Fin r₁ => VelocityDisjoint m (f i) (f j))
        (s₂ : Fin r₂ → Fin D.mode.ν) (g : Fin r₂ → SmoothWavepacket)
        (hg : Pairwise fun i j : Fin r₂ => VelocityDisjoint m (g i) (g j)),
        r₁ ≠ r₂ → ⟪L r₁ s₁ f hf, L r₂ s₂ g hg⟫_ℂ = 0) ∧
      (r₁ = r₂ → ∀ (s₁ : Fin r₁ → Fin D.mode.ν) (f : Fin r₁ → SmoothWavepacket)
        (hf : Pairwise fun i j : Fin r₁ => VelocityDisjoint m (f i) (f j))
        (s₂ : Fin r₁ → Fin D.mode.ν) (g : Fin r₁ → SmoothWavepacket)
        (hg : Pairwise fun i j : Fin r₁ => VelocityDisjoint m (g i) (g j)),
        ⟪L r₁ s₁ f hf, L r₁ s₂ g hg⟫_ℂ =
          ∑ σ : Equiv.Perm (Fin r₁), η ^ permInversions σ *
            ∏ i : Fin r₁, ⟪fockOneParticleVec D.mode.ν (s₁ i) (f i),
              fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ) := by
  induction r₁ generalizing r₂ with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro s₁ f hf s₂ g hg hne
      rcases r₂ with _ | k₂
      · exact False.elim (hne rfl)
      · have h0 : L 0 s₁ f hf = D.vacuum := by
          have h1 := hL 0 s₁ f hf
          have hz : haagRuelleChainVec D 0 s₁ f = fun _ => D.vacuum :=
            funext fun t => haagRuelleChainVec_zero D s₁ f t
          rw [hz] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        rw [h0, ← inner_conj_symm, inner_haagRuelleLimit_vacuum_eq_zero D L hL k₂ s₂ g hg, map_zero]
    · intro h0 s₁ f hf s₂ g hg
      have h1 : L 0 s₁ f hf = D.vacuum := by
        have ht := hL 0 s₁ f hf
        have hz : haagRuelleChainVec D 0 s₁ f = fun _ => D.vacuum :=
          funext fun t => haagRuelleChainVec_zero D s₁ f t
        rw [hz] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have h2 : L 0 s₂ g hg = D.vacuum := by
        have ht := hL 0 s₂ g hg
        have hz : haagRuelleChainVec D 0 s₂ g = fun _ => D.vacuum :=
          funext fun t => haagRuelleChainVec_zero D s₂ g t
        rw [hz] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      rw [h1, h2, D.inner_vacuum_self]
      simp [permInversions_one]
  | succ k₁ ih =>
    refine ⟨?_, ?_⟩
    · intro s₁ f hf s₂ g hg hne
      rcases r₂ with _ | k₂
      · have h2 : L 0 s₂ g hg = D.vacuum := by
          have ht := hL 0 s₂ g hg
          have hz : haagRuelleChainVec D 0 s₂ g = fun _ => D.vacuum :=
            funext fun t => haagRuelleChainVec_zero D s₂ g t
          rw [hz] at ht
          exact tendsto_nhds_unique ht tendsto_const_nhds
        rw [h2]
        exact inner_haagRuelleLimit_vacuum_eq_zero D L hL k₁ s₁ f hf
      · have hne' : k₁ ≠ k₂ := fun h => hne (congrArg Nat.succ h)
        let d_of : Fin (k₂ + 1) × Fin (k₂ + 1) → ℝ := fun ij =>
          if hij : ij.1 ≠ ij.2 then (exists_pos_sep_of_velocityDisjoint D.hm (hg hij)).choose else 1
        have hd_pos : ∀ ij : Fin (k₂ + 1) × Fin (k₂ + 1), 0 < d_of ij := fun ij => by
          dsimp [d_of]
          by_cases hij : ij.1 ≠ ij.2
          · rw [dite_eq_left hij]
            exact (exists_pos_sep_of_velocityDisjoint D.hm (hg hij)).choose_spec.1
          · rw [dite_eq_right hij]
            exact zero_lt_one
        let d_g : ℝ := Finset.univ.inf' ⟨(0, 0), Finset.mem_univ _⟩ d_of
        have hdg_pos : 0 < d_g :=
          (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ => hd_pos ij
        have hd_g : ∀ u v : Fin (k₂ + 1), u ≠ v →
            ∀ v₁ ∈ velocitySupport m (g u), ∀ v₂ ∈ velocitySupport m (g v), d_g ≤ ‖v₁ - v₂‖ :=
          fun u v huv v₁ hv₁ v₂ hv₂ => by
            have h1 : d_g ≤ d_of (u, v) := Finset.inf'_le d_of (Finset.mem_univ _)
            have h_eq : d_of (u, v) =
                (exists_pos_sep_of_velocityDisjoint D.hm (hg huv)).choose := by
              dsimp [d_of]
              exact dite_eq_left huv
            rw [h_eq] at h1
            exact h1.trans
              ((exists_pos_sep_of_velocityDisjoint D.hm (hg huv)).choose_spec.2 v₁ hv₁ v₂ hv₂)
        obtain ⟨n, h_part, h_sum_eq, h_sub_f, h_diam⟩ :=
          exists_smoothWavepacket_partition_diam_lt D.hm (f 0) hdg_pos
        have hf_each : ∀ a ∈ (Finset.univ : Finset (Fin n)),
            Pairwise fun i j : Fin (k₁ + 1) =>
              VelocityDisjoint m (Function.update f 0 (h_part a) i)
                (Function.update f 0 (h_part a) j) := by
          intro a _ i j hij
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨ia, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨jb, rfl⟩
          · exact False.elim (hij rfl)
          · rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero jb)]
            refine Set.disjoint_of_subset_left ?_ (hf (Fin.succ_ne_zero jb).symm)
            rintro v ⟨p, hp, rfl⟩
            exact ⟨p, h_sub_f a hp, rfl⟩
          · rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero ia)]
            refine Set.disjoint_of_subset_right ?_ (hf (Fin.succ_ne_zero ia))
            rintro v ⟨p, hp, rfl⟩
            exact ⟨p, h_sub_f a hp, rfl⟩
          · rw [Function.update_of_ne (Fin.succ_ne_zero ia),
              Function.update_of_ne (Fin.succ_ne_zero jb)]
            exact hf (fun h => hij (congrArg Fin.succ (Fin.succ_inj.mp h)))
        have hf_sum : Pairwise fun i j : Fin (k₁ + 1) =>
            VelocityDisjoint m (Function.update f 0 (finsetSumWavepacket Finset.univ h_part) i)
              (Function.update f 0 (finsetSumWavepacket Finset.univ h_part) j) := by
          rw [h_sum_eq, Function.update_eq_self]
          exact hf
        have h_decomp := haagRuelleLimit_update_finset_sum D L hL Finset.univ (k₁ + 1) 0 s₁ f
          h_part hf_sum hf_each
        have h_orig : L (k₁ + 1) s₁ f hf =
            L (k₁ + 1) s₁ (Function.update f 0 (finsetSumWavepacket Finset.univ h_part))
              hf_sum := by
          congr 2
          rw [h_sum_eq, Function.update_eq_self]
        rw [h_orig, h_decomp, sum_inner]
        refine Finset.sum_eq_zero fun a _ => ?_
        let f_a := Function.update f 0 (h_part a.1)
        obtain ⟨j₀, hj₀⟩ := exists_single_overlap_slot k₂ g hd_g (h_part a.1) (h_diam a.1)
        have h_inn_t : Tendsto
            (fun t : ℝ => ⟪haagRuelleChainVec D (k₁ + 1) s₁ f_a t,
              haagRuelleChainVec D (k₂ + 1) s₂ g t⟫_ℂ) F
            (𝓝 ⟪L (k₁ + 1) s₁ f_a (hf_each a.1 a.2), L (k₂ + 1) s₂ g hg⟫_ℂ) :=
          Filter.Tendsto.inner (𝕜 := ℂ) (hL (k₁ + 1) s₁ f_a (hf_each a.1 a.2))
            (hL (k₂ + 1) s₂ g hg)
        have h_adj_lim := tendsto_haagRuelleAdjApply_chain_single_overlap D hF_inv L hL
          k₂ (s₁ 0) (h_part a.1) s₂ g hg j₀ hj₀
        have hf_tail : Pairwise fun i j : Fin k₁ =>
            VelocityDisjoint m ((f_a ∘ Fin.succ) i) ((f_a ∘ Fin.succ) j) :=
          fun _ _ hij => hf_each a.1 a.2 (Fin.succ_inj.ne.mpr hij)
        have h_tail_lim := hL k₁ (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ) hf_tail
        have h_adj_t : (fun t : ℝ => ⟪haagRuelleChainVec D (k₁ + 1) s₁ f_a t,
              haagRuelleChainVec D (k₂ + 1) s₂ g t⟫_ℂ) =
            fun t : ℝ => ⟪haagRuelleChainVec D k₁ (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ) t,
              wightmanIndexedVec D.wightman.WData (k₂ + 2)
                (haagRuelleAdjApply D (s₁ 0) (h_part a.1) t (k₂ + 1)
                  (haagRuelleChain D (k₂ + 1) s₂ g t))⟫_ℂ := by
          funext t
          have hf0 : f_a 0 = h_part a.1 := Function.update_self _ _ _
          have h_chain : haagRuelleChain D (k₁ + 1) s₁ f_a t =
              haagRuelleApply D (s₁ 0) (h_part a.1) t k₁
                (haagRuelleChain D k₁ (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ) t) := by
            dsimp [haagRuelleChain, indexedChain, haagRuelleApply, haagRuelleIndexedTest]
            rw [hf0]
            rfl
          dsimp [haagRuelleChainVec]
          rw [h_chain, inner_haagRuelleApply_eq_adj]
        have h_rhs_lim := Filter.Tendsto.inner (𝕜 := ℂ) h_tail_lim h_adj_lim
        rw [← h_adj_t] at h_rhs_lim
        have h_eq_lim := tendsto_nhds_unique h_inn_t h_rhs_lim
        rw [h_eq_lim, inner_smul_right]
        exact mul_eq_zero_of_right _ ((ih k₂).1 (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ) hf_tail
          (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove) _ hne')
    · intro heq s₁ f hf s₂ g hg
      subst heq
      let d_of : Fin (k₁ + 1) × Fin (k₁ + 1) → ℝ := fun ij =>
        if hij : ij.1 ≠ ij.2 then (exists_pos_sep_of_velocityDisjoint D.hm (hg hij)).choose else 1
      have hd_pos : ∀ ij : Fin (k₁ + 1) × Fin (k₁ + 1), 0 < d_of ij := fun ij => by
        dsimp [d_of]
        by_cases hij : ij.1 ≠ ij.2
        · rw [dite_eq_left hij]
          exact (exists_pos_sep_of_velocityDisjoint D.hm (hg hij)).choose_spec.1
        · rw [dite_eq_right hij]
          exact zero_lt_one
      let d_g : ℝ := Finset.univ.inf' ⟨(0, 0), Finset.mem_univ _⟩ d_of
      have hdg_pos : 0 < d_g :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ => hd_pos ij
      have hd_g : ∀ u v : Fin (k₁ + 1), u ≠ v →
          ∀ v₁ ∈ velocitySupport m (g u), ∀ v₂ ∈ velocitySupport m (g v), d_g ≤ ‖v₁ - v₂‖ :=
        fun u v huv v₁ hv₁ v₂ hv₂ => by
          have h1 : d_g ≤ d_of (u, v) := Finset.inf'_le d_of (Finset.mem_univ _)
          have h_eq : d_of (u, v) =
              (exists_pos_sep_of_velocityDisjoint D.hm (hg huv)).choose := by
            dsimp [d_of]
            exact dite_eq_left huv
          rw [h_eq] at h1
          exact h1.trans
            ((exists_pos_sep_of_velocityDisjoint D.hm (hg huv)).choose_spec.2 v₁ hv₁ v₂ hv₂)
      obtain ⟨n, h_part, h_sum_eq, h_sub_f, h_diam⟩ :=
        exists_smoothWavepacket_partition_diam_lt D.hm (f 0) hdg_pos
      have hf_each : ∀ a ∈ (Finset.univ : Finset (Fin n)),
          Pairwise fun i j : Fin (k₁ + 1) =>
            VelocityDisjoint m (Function.update f 0 (h_part a) i)
              (Function.update f 0 (h_part a) j) := by
        intro a _ i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨ia, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨jb, rfl⟩
        · exact False.elim (hij rfl)
        · rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero jb)]
          refine Set.disjoint_of_subset_left ?_ (hf (Fin.succ_ne_zero jb).symm)
          rintro v ⟨p, hp, rfl⟩
          exact ⟨p, h_sub_f a hp, rfl⟩
        · rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero ia)]
          refine Set.disjoint_of_subset_right ?_ (hf (Fin.succ_ne_zero ia))
          rintro v ⟨p, hp, rfl⟩
          exact ⟨p, h_sub_f a hp, rfl⟩
        · rw [Function.update_of_ne (Fin.succ_ne_zero ia),
            Function.update_of_ne (Fin.succ_ne_zero jb)]
          exact hf (fun h => hij (congrArg Fin.succ (Fin.succ_inj.mp h)))
      have hf_sum : Pairwise fun i j : Fin (k₁ + 1) =>
          VelocityDisjoint m (Function.update f 0 (finsetSumWavepacket Finset.univ h_part) i)
            (Function.update f 0 (finsetSumWavepacket Finset.univ h_part) j) := by
        rw [h_sum_eq, Function.update_eq_self]
        exact hf
      have h_decomp := haagRuelleLimit_update_finset_sum D L hL Finset.univ (k₁ + 1) 0 s₁ f
        h_part hf_sum hf_each
      have h_orig : L (k₁ + 1) s₁ f hf =
          L (k₁ + 1) s₁ (Function.update f 0 (finsetSumWavepacket Finset.univ h_part)) hf_sum := by
        congr 2
        rw [h_sum_eq, Function.update_eq_self]
      have h_lhs_sum : ⟪L (k₁ + 1) s₁ f hf, L (k₁ + 1) s₂ g hg⟫_ℂ =
          ∑ a ∈ (Finset.univ : Finset (Fin n)).attach,
            ⟪L (k₁ + 1) s₁ (Function.update f 0 (h_part a.1)) (hf_each a.1 a.2),
              L (k₁ + 1) s₂ g hg⟫_ℂ := by
        rw [h_orig, h_decomp, sum_inner]
      have h_f0_vec : fockOneParticleVec D.mode.ν (s₁ 0) (f 0) =
          ∑ a ∈ (Finset.univ : Finset (Fin n)).attach,
            fockOneParticleVec D.mode.ν (s₁ 0) (h_part a.1) := by
        rw [← h_sum_eq, fockOneParticleVec_finsetSum]
        exact (Finset.sum_attach (Finset.univ : Finset (Fin n))
          fun a => fockOneParticleVec D.mode.ν (s₁ 0) (h_part a)).symm
      have h_rhs_sum :
          (∑ σ : Equiv.Perm (Fin (k₁ + 1)), η ^ permInversions σ *
            ∏ i : Fin (k₁ + 1), ⟪fockOneParticleVec D.mode.ν (s₁ i) (f i),
              fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ) =
          ∑ a ∈ (Finset.univ : Finset (Fin n)).attach,
            ∑ σ : Equiv.Perm (Fin (k₁ + 1)), η ^ permInversions σ *
              ∏ i : Fin (k₁ + 1),
                ⟪fockOneParticleVec D.mode.ν (s₁ i) (Function.update f 0 (h_part a.1) i),
                  fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Fin.prod_univ_succ, h_f0_vec, sum_inner, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [Fin.prod_univ_succ, Function.update_self]
        congr 1
      rw [h_lhs_sum, h_rhs_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      let f_a := Function.update f 0 (h_part a.1)
      obtain ⟨j₀, hj₀⟩ := exists_single_overlap_slot k₁ g hd_g (h_part a.1) (h_diam a.1)
      have h_inn_t : Tendsto
          (fun t : ℝ => ⟪haagRuelleChainVec D (k₁ + 1) s₁ f_a t,
            haagRuelleChainVec D (k₁ + 1) s₂ g t⟫_ℂ) F
          (𝓝 ⟪L (k₁ + 1) s₁ f_a (hf_each a.1 a.2), L (k₁ + 1) s₂ g hg⟫_ℂ) :=
        Filter.Tendsto.inner (𝕜 := ℂ) (hL (k₁ + 1) s₁ f_a (hf_each a.1 a.2))
          (hL (k₁ + 1) s₂ g hg)
      have h_adj_lim := tendsto_haagRuelleAdjApply_chain_single_overlap D hF_inv L hL
        k₁ (s₁ 0) (h_part a.1) s₂ g hg j₀ hj₀
      have h_tail_lim := hL k₁ (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ)
        (fun _ _ hij => hf_each a.1 a.2 (Fin.succ_inj.ne.mpr hij))
      have h_adj_t : (fun t : ℝ => ⟪haagRuelleChainVec D (k₁ + 1) s₁ f_a t,
            haagRuelleChainVec D (k₁ + 1) s₂ g t⟫_ℂ) =
          fun t : ℝ => ⟪haagRuelleChainVec D k₁ (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ) t,
            wightmanIndexedVec D.wightman.WData (k₁ + 2)
              (haagRuelleAdjApply D (s₁ 0) (h_part a.1) t (k₁ + 1)
                (haagRuelleChain D (k₁ + 1) s₂ g t))⟫_ℂ := by
        funext t
        have hf0 : f_a 0 = h_part a.1 := Function.update_self _ _ _
        have h_chain : haagRuelleChain D (k₁ + 1) s₁ f_a t =
            haagRuelleApply D (s₁ 0) (h_part a.1) t k₁
              (haagRuelleChain D k₁ (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ) t) := by
          dsimp [haagRuelleChain, indexedChain, haagRuelleApply, haagRuelleIndexedTest]
          rw [hf0]
          rfl
        dsimp [haagRuelleChainVec]
        rw [h_chain, inner_haagRuelleApply_eq_adj]
      have h_rhs_lim := Filter.Tendsto.inner (𝕜 := ℂ) h_tail_lim h_adj_lim
      rw [← h_adj_t] at h_rhs_lim
      have h_eq_lim := tendsto_nhds_unique h_inn_t h_rhs_lim
      have h_ih := (ih k₁).2 rfl (s₁ ∘ Fin.succ) (f_a ∘ Fin.succ)
        (fun _ _ hij => hf_each a.1 a.2 (Fin.succ_inj.ne.mpr hij))
        (s₂ ∘ j₀.succAbove) (g ∘ j₀.succAbove)
        (fun _ _ hij => hg ((Fin.succAbove_right_injective).ne hij))
      rw [h_eq_lim, inner_smul_right, h_ih]
      have h_perm_rew :
          (∑ σ : Equiv.Perm (Fin (k₁ + 1)), η ^ permInversions σ *
            ∏ i : Fin (k₁ + 1),
              ⟪fockOneParticleVec D.mode.ν (s₁ i) (f_a i),
                fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ) =
          ∑ p_pair : Fin (k₁ + 1) × Equiv.Perm (Fin k₁),
            η ^ permInversions (finConsPerm p_pair.1 p_pair.2) *
              ∏ i : Fin (k₁ + 1),
                ⟪fockOneParticleVec D.mode.ν (s₁ i) (f_a i),
                  fockOneParticleVec D.mode.ν
                    (s₂ (finConsPerm p_pair.1 p_pair.2 i))
                    (g (finConsPerm p_pair.1 p_pair.2 i))⟫_ℂ := by
        have h_inv_simp :
            (∑ σ : Equiv.Perm (Fin (k₁ + 1)), η ^ permInversions σ *
              ∏ i : Fin (k₁ + 1),
                ⟪fockOneParticleVec D.mode.ν (s₁ i) (f_a i),
                  fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ) =
            ∑ ρ : Equiv.Perm (Fin (k₁ + 1)), η ^ permInversions ρ *
              ∏ i : Fin (k₁ + 1),
                ⟪fockOneParticleVec D.mode.ν (s₁ i) (f_a i),
                  fockOneParticleVec D.mode.ν (s₂ (ρ i)) (g (ρ i))⟫_ℂ := by
          rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (k₁ + 1))))]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have h_symm : (Equiv.inv (Equiv.Perm (Fin (k₁ + 1))) ρ).symm = ρ := rfl
          have h_inv : permInversions (Equiv.inv (Equiv.Perm (Fin (k₁ + 1))) ρ) =
              permInversions ρ := permInversions_symm ρ
          rw [h_symm, h_inv]
        rw [h_inv_simp, ← Equiv.sum_comp (finConsPermEquiv k₁)]
        rfl
      rw [h_perm_rew, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.mul_sum]
        dsimp only [Function.comp_apply]
        rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k₁))) (fun τ : Equiv.Perm (Fin k₁) =>
          (η ^ j₀.val * ⟪fockOneParticleVec D.mode.ν (s₁ 0) (h_part a.1),
              fockOneParticleVec D.mode.ν (s₂ j₀) (g j₀)⟫_ℂ) *
            (η ^ permInversions τ *
              ∏ u : Fin k₁, ⟪fockOneParticleVec D.mode.ν (s₁ u.succ) (f_a u.succ),
                fockOneParticleVec D.mode.ν (s₂ (j₀.succAbove (τ.symm u)))
                  (g (j₀.succAbove (τ.symm u)))⟫_ℂ))]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have h_inv_symm : (Equiv.inv (Equiv.Perm (Fin k₁)) τ).symm = τ := rfl
        have h_inv_perm : permInversions (Equiv.inv (Equiv.Perm (Fin k₁)) τ) = permInversions τ :=
          permInversions_symm τ
        rw [h_inv_symm, h_inv_perm, permInversions_finConsPerm, pow_add,
          Fin.prod_univ_succ, finConsPerm_zero]
        have hf0 : f_a 0 = h_part a.1 := Function.update_self _ _ _
        rw [hf0]
        simp_rw [finConsPerm_succ]
        ring
      · intro j _ hjne
        refine Finset.sum_eq_zero fun τ _ => ?_
        rw [Fin.prod_univ_succ, finConsPerm_zero]
        have hf0 : f_a 0 = h_part a.1 := Function.update_self _ _ _
        rw [hf0, inner_fockOneParticleVec_eq_zero_of_disjoint D.mode.ν (s₁ 0) (s₂ j) D.hm
          (hj₀ j hjne), zero_mul, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j₀))

theorem inner_haagRuelleOutVec_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s₁ : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (s₂ : Fin r → Fin D.mode.ν) (g : Fin r → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin r => VelocityDisjoint m (g i) (g j)) :
    ⟪haagRuelleOutVec D r s₁ f hf, haagRuelleOutVec D r s₂ g hg⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin r), η ^ permInversions σ *
        ∏ i : Fin r, ⟪fockOneParticleVec D.mode.ν (s₁ i) (f i),
          fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ :=
  (inner_haagRuelleLimit_aux D tendsto_inv_one_add_abs_atTop (haagRuelleOutVec D)
    (tendsto_haagRuelleChainVec_atTop D) r r).2 rfl s₁ f hf s₂ g hg

theorem inner_haagRuelleOutVec_ne
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (s₁ : Fin r₁ → Fin D.mode.ν) (f : Fin r₁ → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r₁ => VelocityDisjoint m (f i) (f j))
    (s₂ : Fin r₂ → Fin D.mode.ν) (g : Fin r₂ → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin r₂ => VelocityDisjoint m (g i) (g j)) :
    ⟪haagRuelleOutVec D r₁ s₁ f hf, haagRuelleOutVec D r₂ s₂ g hg⟫_ℂ = 0 :=
  (inner_haagRuelleLimit_aux D tendsto_inv_one_add_abs_atTop (haagRuelleOutVec D)
    (tendsto_haagRuelleChainVec_atTop D) r₁ r₂).1 s₁ f hf s₂ g hg hne

theorem inner_haagRuelleInVec_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s₁ : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (s₂ : Fin r → Fin D.mode.ν) (g : Fin r → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin r => VelocityDisjoint m (g i) (g j)) :
    ⟪haagRuelleInVec D r s₁ f hf, haagRuelleInVec D r s₂ g hg⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin r), η ^ permInversions σ *
        ∏ i : Fin r, ⟪fockOneParticleVec D.mode.ν (s₁ i) (f i),
          fockOneParticleVec D.mode.ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ :=
  (inner_haagRuelleLimit_aux D tendsto_inv_one_add_abs_atBot (haagRuelleInVec D)
    (tendsto_haagRuelleChainVec_atBot D) r r).2 rfl s₁ f hf s₂ g hg

theorem inner_haagRuelleInVec_ne
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (s₁ : Fin r₁ → Fin D.mode.ν) (f : Fin r₁ → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r₁ => VelocityDisjoint m (f i) (f j))
    (s₂ : Fin r₂ → Fin D.mode.ν) (g : Fin r₂ → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin r₂ => VelocityDisjoint m (g i) (g j)) :
    ⟪haagRuelleInVec D r₁ s₁ f hf, haagRuelleInVec D r₂ s₂ g hg⟫_ℂ = 0 :=
  (inner_haagRuelleLimit_aux D tendsto_inv_one_add_abs_atBot (haagRuelleInVec D)
    (tendsto_haagRuelleChainVec_atBot D) r₁ r₂).1 s₁ f hf s₂ g hg hne

theorem inner_haagRuelleInVec_eq_inner_haagRuelleOutVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r₁ r₂ : ℕ)
    (s₁ : Fin r₁ → Fin D.mode.ν) (f : Fin r₁ → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r₁ => VelocityDisjoint m (f i) (f j))
    (s₂ : Fin r₂ → Fin D.mode.ν) (g : Fin r₂ → SmoothWavepacket)
    (hg : Pairwise fun i j : Fin r₂ => VelocityDisjoint m (g i) (g j)) :
    ⟪haagRuelleInVec D r₁ s₁ f hf, haagRuelleInVec D r₂ s₂ g hg⟫_ℂ =
      ⟪haagRuelleOutVec D r₁ s₁ f hf, haagRuelleOutVec D r₂ s₂ g hg⟫_ℂ := by
  by_cases h : r₁ = r₂
  · subst h
    rw [inner_haagRuelleInVec_eq, inner_haagRuelleOutVec_eq]
  · rw [inner_haagRuelleInVec_ne D h, inner_haagRuelleOutVec_ne D h]

end

def fockSectorIndicatorFn (ν r : ℕ) : FockOmega ν → ℂ :=
  fun z => if z.1 = r then 1 else 0

lemma fockSectorIndicatorFn_eq_sectorToOmega (ν r : ℕ) :
    fockSectorIndicatorFn ν r = sectorToOmega ν r (fun _ => (1 : ℂ)) := by
  ext z
  by_cases h : z.1 = r
  · simp [fockSectorIndicatorFn, sectorToOmega, h]
  · simp [fockSectorIndicatorFn, sectorToOmega, h]

lemma measurable_fockSectorIndicatorFn (ν r : ℕ) :
    Measurable (fockSectorIndicatorFn ν r) := by
  rw [fockSectorIndicatorFn_eq_sectorToOmega]
  exact measurable_sectorToOmega measurable_const

lemma norm_fockSectorIndicatorFn_le (ν r : ℕ) (z : FockOmega ν) :
    ‖fockSectorIndicatorFn ν r z‖ ≤ 1 := by
  by_cases h : z.1 = r <;> simp [fockSectorIndicatorFn, h]

def fockSectorIndicatorCLM (ν r : ℕ) : FockHilbert ν →L[ℂ] FockHilbert ν :=
  fockMultCLM (fockSectorIndicatorFn ν r) (measurable_fockSectorIndicatorFn ν r)
    zero_le_one (norm_fockSectorIndicatorFn_le ν r)

lemma fockSectorIndicatorCLM_coeFn (ν r : ℕ) (x : FockHilbert ν) :
    (fockSectorIndicatorCLM ν r x : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      fun z => fockSectorIndicatorFn ν r z * (x : FockOmega ν → ℂ) z :=
  fockMultCLM_coeFn (fockSectorIndicatorFn ν r) (measurable_fockSectorIndicatorFn ν r)
    zero_le_one (norm_fockSectorIndicatorFn_le ν r) x

def fockOmegaSectorPermFun (ν r : ℕ) (π : Equiv.Perm (Fin r))
    (z : FockOmega ν) : FockOmega ν :=
  if h : z.1 = r then ⟨r, fockSectorPermEquiv ν r π (h ▸ z.2)⟩ else z

@[simp]
lemma fockOmegaSectorPermFun_eq (ν r : ℕ) (π : Equiv.Perm (Fin r)) (x : FockSectorDom ν r) :
    fockOmegaSectorPermFun ν r π ⟨r, x⟩ = ⟨r, fockSectorPermEquiv ν r π x⟩ := by
  simp [fockOmegaSectorPermFun]

@[simp]
lemma fockOmegaSectorPermFun_ne (ν : ℕ) {r r' : ℕ} (h : r' ≠ r) (π : Equiv.Perm (Fin r))
    (x : FockSectorDom ν r') :
    fockOmegaSectorPermFun ν r π ⟨r', x⟩ = ⟨r', x⟩ := by
  simp [fockOmegaSectorPermFun, h]

lemma measurable_fockOmegaSectorPermFun (ν r : ℕ) (π : Equiv.Perm (Fin r)) :
    Measurable (fockOmegaSectorPermFun ν r π) := by
  intro U hU
  rw [measurableSet_fockOmega_iff]
  intro r'
  by_cases hr : r' = r
  · subst hr
    have hpre : Sigma.mk r' ⁻¹' (fockOmegaSectorPermFun ν r' π ⁻¹' U) =
        fockSectorPermEquiv ν r' π ⁻¹' (Sigma.mk r' ⁻¹' U) := by
      ext x
      simp [fockOmegaSectorPermFun]
    rw [hpre]
    exact (fockSectorPermEquiv ν r' π).measurable ((measurableSet_fockOmega_iff ν U).mp hU r')
  · have hpre : Sigma.mk r' ⁻¹' (fockOmegaSectorPermFun ν r π ⁻¹' U) = Sigma.mk r' ⁻¹' U := by
      ext x
      simp [fockOmegaSectorPermFun, hr]
    rw [hpre]
    exact (measurableSet_fockOmega_iff ν U).mp hU r'

def fockOmegaSectorPermEquiv (ν r : ℕ) (π : Equiv.Perm (Fin r)) :
    FockOmega ν ≃ᵐ FockOmega ν where
  toFun := fockOmegaSectorPermFun ν r π
  invFun := fockOmegaSectorPermFun ν r π.symm
  left_inv z := by
    rcases z with ⟨r', x⟩
    by_cases hr : r' = r
    · subst hr
      simp only [fockOmegaSectorPermFun_eq]
      exact congrArg (Sigma.mk r') ((fockSectorPermEquiv ν r' π).left_inv x)
    · simp [hr]
  right_inv z := by
    rcases z with ⟨r', x⟩
    by_cases hr : r' = r
    · subst hr
      simp only [fockOmegaSectorPermFun_eq]
      exact congrArg (Sigma.mk r') ((fockSectorPermEquiv ν r' π).right_inv x)
    · simp [hr]
  measurable_toFun := measurable_fockOmegaSectorPermFun ν r π
  measurable_invFun := measurable_fockOmegaSectorPermFun ν r π.symm

@[simp]
lemma fockOmegaSectorPermEquiv_eq (ν r : ℕ) (π : Equiv.Perm (Fin r))
    (x : FockSectorDom ν r) :
    fockOmegaSectorPermEquiv ν r π ⟨r, x⟩ = ⟨r, fockSectorPermEquiv ν r π x⟩ :=
  fockOmegaSectorPermFun_eq ν r π x

lemma fockOmegaSectorPermEquiv_ne (ν : ℕ) {r r' : ℕ} (h : r' ≠ r) (π : Equiv.Perm (Fin r))
    (x : FockSectorDom ν r') :
    fockOmegaSectorPermEquiv ν r π ⟨r', x⟩ = ⟨r', x⟩ :=
  fockOmegaSectorPermFun_ne ν h π x

lemma measurePreserving_fockOmegaSectorPermEquiv (ν r : ℕ) (π : Equiv.Perm (Fin r)) :
    MeasurePreserving (fockOmegaSectorPermEquiv ν r π) (fockMeasure ν) (fockMeasure ν) := by
  refine ⟨(fockOmegaSectorPermEquiv ν r π).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (fockOmegaSectorPermEquiv ν r π).measurable hS]
  unfold fockMeasure
  rw [Measure.sum_apply _ (hS.preimage (fockOmegaSectorPermEquiv ν r π).measurable),
    Measure.sum_apply _ hS]
  refine tsum_congr fun r' => ?_
  rw [Measure.map_apply (measurable_fockSigmaMk ν r')
      (hS.preimage (fockOmegaSectorPermEquiv ν r π).measurable),
    Measure.map_apply (measurable_fockSigmaMk ν r') hS]
  by_cases hr : r' = r
  · subst hr
    have hpre : Sigma.mk r' ⁻¹' (fockOmegaSectorPermEquiv ν r' π ⁻¹' S) =
        fockSectorPermEquiv ν r' π ⁻¹' (Sigma.mk r' ⁻¹' S) := by
      ext x
      simp
    rw [hpre]
    exact (measurePreserving_fockSectorPermEquiv ν r' π).measure_preimage
      ((measurableSet_fockOmega_iff ν S).mp hS r').nullMeasurableSet
  · have hpre : Sigma.mk r' ⁻¹' (fockOmegaSectorPermEquiv ν r π ⁻¹' S) = Sigma.mk r' ⁻¹' S := by
      ext x
      simp [fockOmegaSectorPermEquiv_ne ν hr π x]
    rw [hpre]

def fockSectorPermCLM (ν r : ℕ) (π : Equiv.Perm (Fin r)) :
    FockHilbert ν →L[ℂ] FockHilbert ν :=
  (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ
    (fockOmegaSectorPermEquiv ν r π)
    (measurePreserving_fockOmegaSectorPermEquiv ν r π)).toContinuousLinearMap


end

end QFT
