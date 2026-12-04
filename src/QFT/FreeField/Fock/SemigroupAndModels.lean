import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import QFT.FreeField.WickConstruction
import QFT.OS.Bridge
import QFT.FreeField.Fock.MassShellModes

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

@[simp]
theorem fockWightmanMap_wightmanVacuumConfig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C) :
    fockWightmanMap M_mode hC (wightmanVacuumConfig ι) = fockVacuum M_mode.ν := by
  unfold fockWightmanMap fockSchwartzVec wightmanVacuumConfig wightmanBaseConfig
  dsimp only
  rw [fockMomentumVec_zero_eq_smul_fockVacuum]
  have h1 : minkowskiFourier (momentumWavepacketCompactSchwartz 0 0).val 0 = 1 := by
    have hm : (∫ y : Fin 0 → Fin 4 → ℝ,
        (momentumWavepacketCompactSchwartz 0 0 : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) y) = 1 :=
      integral_momentumWavepacketSchwartz_zero 0
    rw [minkowskiFourier_fin0]
    rwa [integral_fin0] at hm
  rw [h1, one_smul]

lemma lp2_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : Lp ℂ 2 μ) :
    Integrable (fun a : Ω => ‖(x : Ω → ℂ) a‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)

lemma lp2_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : Lp ℂ 2 μ) :
    ‖x‖ ^ 2 = ∫ a : Ω, ‖(x : Ω → ℂ) a‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  norm_cast

lemma lp2_integral_norm_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x y : Lp ℂ 2 μ) :
    (∫ a : Ω, ‖(x : Ω → ℂ) a‖ * ‖(y : Ω → ℂ) a‖ ∂μ) ≤ ‖x‖ * ‖y‖ := by
  let x' : Lp ℝ 2 μ := (Lp.memLp x).norm.toLp (fun a => ‖(x : Ω → ℂ) a‖)
  let y' : Lp ℝ 2 μ := (Lp.memLp y).norm.toLp (fun a => ‖(y : Ω → ℂ) a‖)
  have hx' : ‖x'‖ = ‖x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable x), ← Lp.norm_def]
  have hy' : ‖y'‖ = ‖y‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable y), ← Lp.norm_def]
  have h_eq : (∫ a : Ω, ‖(x : Ω → ℂ) a‖ * ‖(y : Ω → ℂ) a‖ ∂μ) = ⟪x', y'⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp x).norm.coeFn_toLp, (Lp.memLp y).norm.coeFn_toLp] with a hxa hya
    dsimp [x', y']
    rw [hxa, hya]
    simp [mul_comm]
  rw [h_eq, ← hx', ← hy']
  exact real_inner_le_norm x' y'

lemma memLp_bdd_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m_fn : Ω → ℂ} (hm_meas : Measurable m_fn) {C_bd : ℝ} (_hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : Ω, ‖m_fn a‖ ≤ C_bd) {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    MemLp (fun a => m_fn a * g a) 2 μ := by
  have h_meas : AEStronglyMeasurable (fun a => m_fn a * g a) μ :=
    hm_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm h_meas]
  have hg_sq : Integrable (fun a => ‖g a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (hg_sq.const_mul (C_bd ^ 2)).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable h_meas.norm)
    (Filter.Eventually.of_forall (fun a => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h_bd a) 2) (sq_nonneg _)

noncomputable def fockMultLM {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) :
    FockHilbert ν →ₗ[ℂ] FockHilbert ν where
  toFun x := (memLp_bdd_mul hm_meas hC_nn h_bd (Lp.memLp x)).toLp
    (fun a => m_fn a * (x : FockOmega ν → ℂ) a)
  map_add' x y := by
    have h1 := memLp_bdd_mul hm_meas hC_nn h_bd (Lp.memLp x)
    have h2 := memLp_bdd_mul hm_meas hC_nn h_bd (Lp.memLp y)
    rw [← h1.toLp_add h2]
    refine MeasureTheory.MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add x y] with a ha
    have ha' : ((x + y : FockHilbert ν) : FockOmega ν → ℂ) a =
        (x : FockOmega ν → ℂ) a + (y : FockOmega ν → ℂ) a := ha
    change m_fn a * ((x + y : FockHilbert ν) : FockOmega ν → ℂ) a = _
    rw [ha', mul_add]
    rfl
  map_smul' c x := by
    have h1 := memLp_bdd_mul hm_meas hC_nn h_bd (Lp.memLp x)
    rw [RingHom.id_apply, ← h1.toLp_const_smul c]
    refine MeasureTheory.MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c x] with a ha
    have ha' : ((c • x : FockHilbert ν) : FockOmega ν → ℂ) a =
        c * (x : FockOmega ν → ℂ) a := ha
    change m_fn a * ((c • x : FockHilbert ν) : FockOmega ν → ℂ) a = _
    rw [ha']
    dsimp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma norm_fockMultLM_le {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) (x : FockHilbert ν) :
    ‖fockMultLM m_fn hm_meas hC_nn h_bd x‖ ≤ C_bd * ‖x‖ := by
  have h_sq : ‖fockMultLM m_fn hm_meas hC_nn h_bd x‖ ^ 2 ≤ (C_bd * ‖x‖) ^ 2 := by
    rw [lp2_norm_sq_eq_integral, mul_pow, lp2_norm_sq_eq_integral, ← integral_const_mul]
    have h_ae := (memLp_bdd_mul hm_meas hC_nn h_bd (Lp.memLp x)).coeFn_toLp
    refine integral_mono_ae (lp2_integrable_norm_sq _)
      ((lp2_integrable_norm_sq x).const_mul (C_bd ^ 2)) ?_
    filter_upwards [h_ae] with a ha
    dsimp [fockMultLM] at ha ⊢
    rw [ha, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h_bd a) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (fockMultLM m_fn hm_meas hC_nn h_bd x),
    mul_nonneg hC_nn (norm_nonneg x)]

noncomputable def fockMultCLM {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) :
    FockHilbert ν →L[ℂ] FockHilbert ν :=
  (fockMultLM m_fn hm_meas hC_nn h_bd).mkContinuous C_bd
    (norm_fockMultLM_le m_fn hm_meas hC_nn h_bd)

lemma fockMultCLM_coeFn {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) (x : FockHilbert ν) :
    (fockMultCLM m_fn hm_meas hC_nn h_bd x : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      fun a => m_fn a * (x : FockOmega ν → ℂ) a :=
  (memLp_bdd_mul hm_meas hC_nn h_bd (Lp.memLp x)).coeFn_toLp

lemma norm_fockMultCLM_apply_le {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) (x : FockHilbert ν) :
    ‖fockMultCLM m_fn hm_meas hC_nn h_bd x‖ ≤ C_bd * ‖x‖ :=
  norm_fockMultLM_le m_fn hm_meas hC_nn h_bd x

lemma fockMultCLM_congr {ν : ℕ} {m₁ m₂ : FockOmega ν → ℂ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ a, ‖m₁ a‖ ≤ C₁) (hb₂ : ∀ a, ‖m₂ a‖ ≤ C₂)
    (heq : ∀ a, m₁ a = m₂ a) :
    fockMultCLM m₁ hm₁ hC₁ hb₁ = fockMultCLM m₂ hm₂ hC₂ hb₂ := by
  ext x : 1
  rw [Lp.ext_iff]
  filter_upwards [fockMultCLM_coeFn m₁ hm₁ hC₁ hb₁ x,
    fockMultCLM_coeFn m₂ hm₂ hC₂ hb₂ x] with a ha₁ ha₂
  rw [ha₁, ha₂, heq a]

lemma fockMultCLM_comp {ν : ℕ}
    {m₁ m₂ : FockOmega ν → ℂ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ a, ‖m₁ a‖ ≤ C₁) (hb₂ : ∀ a, ‖m₂ a‖ ≤ C₂) :
    (fockMultCLM m₁ hm₁ hC₁ hb₁).comp (fockMultCLM m₂ hm₂ hC₂ hb₂) =
      fockMultCLM (fun a => m₁ a * m₂ a) (hm₁.mul hm₂) (mul_nonneg hC₁ hC₂)
        (fun a => by rw [norm_mul]; exact mul_le_mul (hb₁ a) (hb₂ a) (norm_nonneg _) hC₁) := by
  ext x : 1
  rw [Lp.ext_iff]
  filter_upwards [fockMultCLM_coeFn m₁ hm₁ hC₁ hb₁ (fockMultCLM m₂ hm₂ hC₂ hb₂ x),
    fockMultCLM_coeFn m₂ hm₂ hC₂ hb₂ x,
    fockMultCLM_coeFn (fun a => m₁ a * m₂ a) (hm₁.mul hm₂) (mul_nonneg hC₁ hC₂)
      (fun a => by rw [norm_mul]; exact mul_le_mul (hb₁ a) (hb₂ a) (norm_nonneg _) hC₁) x]
    with a ha₁ ha₂ ha₁₂
  simp only [ContinuousLinearMap.comp_apply] at ha₁ ⊢
  rw [ha₁, ha₂, ha₁₂, mul_assoc]

lemma fockMultCLM_one (ν : ℕ) :
    fockMultCLM (fun _ : FockOmega ν => (1 : ℂ)) measurable_const zero_le_one
      (fun _ => by simp) = ContinuousLinearMap.id ℂ (FockHilbert ν) := by
  ext x : 1
  rw [Lp.ext_iff]
  filter_upwards [fockMultCLM_coeFn (fun _ : FockOmega ν => (1 : ℂ))
    measurable_const zero_le_one (fun _ => by simp) x] with a ha
  simp [ha]

lemma inner_fockMultCLM_right {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) (x y : FockHilbert ν) :
    ⟪x, fockMultCLM m_fn hm_meas hC_nn h_bd y⟫_ℂ =
      ∫ a : FockOmega ν,
        m_fn a * (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) ∂(fockMeasure ν) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fockMultCLM_coeFn m_fn hm_meas hC_nn h_bd y] with a ha
  rw [RCLike.inner_apply, ha, ← Complex.star_def]
  ring

lemma inner_fockMultCLM_left {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd) (x y : FockHilbert ν) :
    ⟪fockMultCLM m_fn hm_meas hC_nn h_bd x, y⟫_ℂ =
      ∫ a : FockOmega ν,
        star (m_fn a) *
          (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) ∂(fockMeasure ν) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fockMultCLM_coeFn m_fn hm_meas hC_nn h_bd x] with a ha
  rw [RCLike.inner_apply, ha, map_mul, ← Complex.star_def]
  ring

lemma fockMultCLM_liftSectorToFock {ν r : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd)
    (g : FockSectorDom ν r → ℂ) (hg_meas : Measurable g)
    (hg : MemLp g 2 (fockSectorMeasure ν r)) :
    fockMultCLM m_fn hm_meas hC_nn h_bd (liftSectorToFock ν r g hg_meas hg) =
      liftSectorToFock ν r (fun x => m_fn ⟨r, x⟩ * g x)
        (by exact (hm_meas.comp (measurable_fockSigmaMk ν r)).mul hg_meas)
        (memLp_bdd_mul (hm_meas.comp (measurable_fockSigmaMk ν r)) hC_nn
          (fun x => h_bd ⟨r, x⟩) hg) := by
  have h_prod_meas : Measurable (fun x : FockSectorDom ν r => m_fn ⟨r, x⟩ * g x) :=
    (hm_meas.comp (measurable_fockSigmaMk ν r)).mul hg_meas
  rw [Lp.ext_iff]
  filter_upwards [fockMultCLM_coeFn m_fn hm_meas hC_nn h_bd
      (liftSectorToFock ν r g hg_meas hg),
    (memLp_sectorToOmega hg_meas hg).coeFn_toLp,
    (memLp_sectorToOmega h_prod_meas
      (memLp_bdd_mul (hm_meas.comp (measurable_fockSigmaMk ν r)) hC_nn
        (fun x => h_bd ⟨r, x⟩) hg)).coeFn_toLp] with a ha₁ ha₂ ha₃
  unfold liftSectorToFock at ha₁ ⊢
  rw [ha₁, ha₂, ha₃]
  rcases a with ⟨r', x⟩
  by_cases hr : r' = r
  · subst hr
    simp [sectorToOmega]
  · simp [sectorToOmega, hr]

lemma fockMultCLM_fockVacuum {ν : ℕ} (m_fn : FockOmega ν → ℂ)
    (hm_meas : Measurable m_fn) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (h_bd : ∀ a : FockOmega ν, ‖m_fn a‖ ≤ C_bd)
    (h0 : m_fn ⟨0, default⟩ = 1) :
    fockMultCLM m_fn hm_meas hC_nn h_bd (fockVacuum ν) = fockVacuum ν := by
  unfold fockVacuum
  rw [fockMultCLM_liftSectorToFock]
  unfold liftSectorToFock
  refine MeasureTheory.MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun a => ?_))
  rcases a with ⟨r, x⟩
  by_cases hr : r = 0
  · subst hr
    rw [Subsingleton.elim x default]
    simp [sectorToOmega, h0]
  · simp [sectorToOmega, hr]

noncomputable def fockTotalMomentum {ν : ℕ} (m : ℝ) (a : FockOmega ν) : Fin 4 → ℝ :=
  ∑ i : Fin a.1, massShellVec m (a.2.1 i)

lemma measurable_fockTotalMomentum (ν : ℕ) (m : ℝ) :
    Measurable (fockTotalMomentum (ν := ν) m) := by
  intro U hU
  rw [measurableSet_fockOmega_iff]
  intro r
  have h_sec : Measurable (fun x : FockSectorDom ν r =>
      ∑ i : Fin r, massShellVec m (x.1 i)) :=
    Finset.measurable_sum Finset.univ (fun i _ =>
      (continuous_massShellVec m).measurable.comp ((measurable_pi_apply i).comp measurable_fst))
  exact h_sec hU

@[simp]
lemma fockTotalMomentum_zero {ν : ℕ} (m : ℝ) (x : FockSectorDom ν 0) :
    fockTotalMomentum m ⟨0, x⟩ = 0 := by
  simp [fockTotalMomentum]

lemma fockTotalMomentum_perm {ν r : ℕ} (m : ℝ) (π : Equiv.Perm (Fin r))
    (x : FockSectorDom ν r) :
    fockTotalMomentum m ⟨r, fockSectorPermEquiv ν r π x⟩ = fockTotalMomentum m ⟨r, x⟩ := by
  unfold fockTotalMomentum fockSectorPermEquiv
  dsimp only
  exact Equiv.sum_comp π (fun i => massShellVec m (x.1 i))

lemma partialMomentum_sum_eq {j r : ℕ} (m : ℝ) (L : PartialPairing j r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) :
    ∑ i : Fin j, L.partialMomentum m p_int k_ext i =
      -∑ a : Fin r, massShellVec m (k_ext a) := by
  rw [← L.partialSlotEquiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h_int :
      (∑ c : L.InternalChord, ∑ s : Fin 2,
        L.partialMomentum m p_int k_ext (L.partialSlotEquiv (Sum.inr (c, s)))) = 0 := by
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [Fin.sum_univ_two]
    have hs0 : L.partialSlotEquiv (Sum.inr (c, 0)) = c.1 := rfl
    have hs1 : L.partialSlotEquiv (Sum.inr (c, 1)) = L.mate c.1 := rfl
    rw [hs0, hs1, L.partialMomentum_fst, L.partialMomentum_mate, add_neg_cancel]
  rw [h_int, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hsa : L.partialSlotEquiv (Sum.inl a) = L.unpaired a := rfl
  rw [hsa, L.partialMomentum_unpaired]

theorem fockMomentumVec_mul_totalMomentum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (j : ℕ) (α : Fin j → ι)
    {φ₁ φ₂ : (Fin j → Fin 4 → ℝ) → ℂ}
    (hφ₁ : PartialMomentumBound m j φ₁) (hφ₂ : PartialMomentumBound m j φ₂)
    {ψ : (Fin 4 → ℝ) → ℂ} (hψ_meas : Measurable ψ)
    {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (hψ_bd : ∀ a : FockOmega M_mode.ν, ‖ψ (fockTotalMomentum m a)‖ ≤ C_bd)
    (h_eq : ∀ (r : ℕ) (L : PartialPairing j r)
      (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ),
      φ₂ (L.partialMomentum m p_int k_ext) =
        ψ (∑ a : Fin r, massShellVec m (k_ext a)) * φ₁ (L.partialMomentum m p_int k_ext)) :
    fockMomentumVec M_mode hC j α φ₂ hφ₂ =
      fockMultCLM (fun a => ψ (fockTotalMomentum m a))
        (hψ_meas.comp (measurable_fockTotalMomentum M_mode.ν m)) hC_nn hψ_bd
        (fockMomentumVec M_mode hC j α φ₁ hφ₁) := by
  unfold fockMomentumVec
  rw [map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [fockMultCLM_liftSectorToFock]
  unfold liftSectorToFock
  refine MeasureTheory.MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun a => ?_))
  rcases a with ⟨r', x⟩
  by_cases hr : r' = r
  · subst hr
    simp only [sectorToOmega_sigmaMk_eq]
    unfold symmSector
    have h_sum :
        (∑ π : Equiv.Perm (Fin r'),
          η ^ permInversions π *
            fockRawSector M_mode r' α φ₂ (fockSectorPermEquiv M_mode.ν r' π x)) =
        ∑ π : Equiv.Perm (Fin r'),
          ψ (fockTotalMomentum m ⟨r', x⟩) *
            (η ^ permInversions π *
              fockRawSector M_mode r' α φ₁ (fockSectorPermEquiv M_mode.ν r' π x)) := by
      refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [← fockTotalMomentum_perm m π x]
      unfold fockRawSector
      have h_raw :
          (∑ L : PartialPairing j r',
            fockPartialTerm M_mode α φ₂ L (fockSectorPermEquiv M_mode.ν r' π x)) =
          ψ (fockTotalMomentum m ⟨r', fockSectorPermEquiv M_mode.ν r' π x⟩) *
            ∑ L : PartialPairing j r',
              fockPartialTerm M_mode α φ₁ L (fockSectorPermEquiv M_mode.ν r' π x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun L _ => ?_)
        unfold fockPartialTerm fockTotalMomentum
        have h_int :
            (∫ p_int : L.InternalChord → Fin 3 → ℝ,
              fockPartialIntWeight m C α L p_int *
                φ₂ (L.partialMomentum m p_int (fockSectorPermEquiv M_mode.ν r' π x).1)) =
            ψ (∑ a : Fin r', massShellVec m ((fockSectorPermEquiv M_mode.ν r' π x).1 a)) *
              ∫ p_int : L.InternalChord → Fin 3 → ℝ,
                fockPartialIntWeight m C α L p_int *
                  φ₁ (L.partialMomentum m p_int (fockSectorPermEquiv M_mode.ν r' π x).1) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall (fun p_int => ?_))
          dsimp only
          rw [h_eq r' L p_int (fockSectorPermEquiv M_mode.ν r' π x).1]
          ring
        rw [h_int]
        ring
      rw [h_raw]
      ring
    rw [h_sum, ← Finset.mul_sum]
    ring
  · simp [sectorToOmega, hr]

noncomputable def fockEnergy {ν : ℕ} (m : ℝ) (a : FockOmega ν) : ℝ :=
  fockTotalMomentum m a 0

lemma fockEnergy_eq_sum {ν : ℕ} (m : ℝ) (a : FockOmega ν) :
    fockEnergy m a = ∑ i : Fin a.1, massShellEnergy m (a.2.1 i) := by
  simp [fockEnergy, fockTotalMomentum, massShellVec]

lemma measurable_fockEnergy (ν : ℕ) (m : ℝ) :
    Measurable (fockEnergy (ν := ν) m) :=
  (measurable_pi_apply 0).comp (measurable_fockTotalMomentum ν m)

lemma fockEnergy_nonneg {ν : ℕ} (m : ℝ) (a : FockOmega ν) :
    0 ≤ fockEnergy m a := by
  rw [fockEnergy_eq_sum]
  exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

@[simp]
lemma fockEnergy_zero {ν : ℕ} (m : ℝ) (x : FockSectorDom ν 0) :
    fockEnergy m ⟨0, x⟩ = 0 := by
  simp [fockEnergy]

lemma fockEnergy_ge_mass_of_ne_zero {ν : ℕ} {m : ℝ} (hm : 0 < m)
    {a : FockOmega ν} (ha : a.1 ≠ 0) :
    m ≤ fockEnergy m a := by
  rcases a with ⟨r, x⟩
  dsimp at ha
  cases r with
  | zero => exact False.elim (ha rfl)
  | succ r' =>
    rw [fockEnergy_eq_sum]
    have h0 : (0 : Fin (r' + 1)) ∈ (Finset.univ : Finset (Fin (r' + 1))) := Finset.mem_univ 0
    have h_le : massShellEnergy m (x.1 0) ≤
        ∑ i : Fin (r' + 1), massShellEnergy m (x.1 i) :=
      Finset.single_le_sum (f := fun i => massShellEnergy m (x.1 i))
        (fun i _ => Real.sqrt_nonneg _) h0
    exact (massShellEnergy_ge_mass hm (x.1 0)).trans h_le

private lemma measurable_laplaceExp_fockEnergy (ν : ℕ) (m : ℝ) (z : ℂ) :
    Measurable (fun a : FockOmega ν => laplaceExp (fockEnergy m a) z) :=
  ((differentiable_laplaceExp 1 |>.continuous |> fun _ =>
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable).comp
    (measurable_fockEnergy ν m))

noncomputable def fockSemigroup {ν : ℕ} (m : ℝ) (z : ℂ) (hz : z ∈ rightHalfPlane) :
    FockHilbert ν →L[ℂ] FockHilbert ν :=
  fockMultCLM (fun a => laplaceExp (fockEnergy m a) z)
    (measurable_laplaceExp_fockEnergy ν m z)
    zero_le_one
    (fun a => norm_laplaceExp_le_one (fockEnergy_nonneg m a) hz)

@[simp]
lemma fockSemigroup_zero {ν : ℕ} (m : ℝ) :
    fockSemigroup (ν := ν) m 0 zero_mem_rightHalfPlane =
      ContinuousLinearMap.id ℂ (FockHilbert ν) := by
  rw [← fockMultCLM_one ν]
  exact fockMultCLM_congr _ _ zero_le_one zero_le_one _ _ (fun a => laplaceExp_zero_right _)

lemma fockSemigroup_add {ν : ℕ} (m : ℝ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ rightHalfPlane) (h₂ : z₂ ∈ rightHalfPlane) :
    fockSemigroup (ν := ν) m (z₁ + z₂) (add_mem_rightHalfPlane h₁ h₂) =
      (fockSemigroup m z₁ h₁).comp (fockSemigroup m z₂ h₂) := by
  unfold fockSemigroup
  rw [fockMultCLM_comp]
  exact fockMultCLM_congr _ _ zero_le_one _ _ _ (fun a => laplaceExp_add (fockEnergy m a) z₁ z₂)

@[simp]
lemma fockSemigroup_fockVacuum {ν : ℕ} (m : ℝ) (z : ℂ) (hz : z ∈ rightHalfPlane) :
    fockSemigroup m z hz (fockVacuum ν) = fockVacuum ν := by
  unfold fockSemigroup
  exact fockMultCLM_fockVacuum _ _ zero_le_one _ (by simp)

lemma norm_fockSemigroup_le {ν : ℕ} (m : ℝ) (z : ℂ) (hz : z ∈ rightHalfPlane)
    (x : FockHilbert ν) :
    ‖fockSemigroup m z hz x‖ ≤ ‖x‖ := by
  unfold fockSemigroup
  simpa using norm_fockMultCLM_apply_le _ _ zero_le_one _ x

lemma inner_fockSemigroup_eq {ν : ℕ} (m : ℝ) (z : ℂ) (hz : z ∈ rightHalfPlane)
    (x y : FockHilbert ν) :
    ⟪x, fockSemigroup m z hz y⟫_ℂ =
      ∫ a : FockOmega ν,
        laplaceExp (fockEnergy m a) z *
          (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) ∂(fockMeasure ν) := by
  unfold fockSemigroup
  exact inner_fockMultCLM_right _ _ zero_le_one _ x y

lemma fockSemigroup_adjoint_symm {ν : ℕ} (m : ℝ) (z : ℂ) (hz : z ∈ rightHalfPlane)
    (x y : FockHilbert ν) :
    ⟪fockSemigroup m z hz x, y⟫_ℂ =
      ⟪x, fockSemigroup m (star z) (star_mem_rightHalfPlane hz) y⟫_ℂ := by
  unfold fockSemigroup
  rw [inner_fockMultCLM_left, inner_fockMultCLM_right]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [laplaceExp_star]

noncomputable def fockSpatialPhase (b : Fin 3 → ℝ) (P : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((P 1 : ℂ) * (b 0 : ℂ) + (P 2 : ℂ) * (b 1 : ℂ) +
    (P 3 : ℂ) * (b 2 : ℂ)))

lemma continuous_fockSpatialPhase (b : Fin 3 → ℝ) :
    Continuous (fockSpatialPhase b) := by
  unfold fockSpatialPhase
  have hc : ∀ μ : Fin 4, Continuous (fun P : Fin 4 → ℝ => (P μ : ℂ)) :=
    fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)
  exact Complex.continuous_exp.comp
    (continuous_const.mul
      ((((hc 1).mul continuous_const).add ((hc 2).mul continuous_const)).add
        ((hc 3).mul continuous_const)))

lemma norm_fockSpatialPhase (b : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    ‖fockSpatialPhase b P‖ = 1 := by
  unfold fockSpatialPhase
  rw [Complex.norm_exp]
  have hre : (-Complex.I * ((P 1 : ℂ) * (b 0 : ℂ) + (P 2 : ℂ) * (b 1 : ℂ) +
      (P 3 : ℂ) * (b 2 : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.add_re]
  rw [hre, Real.exp_zero]

noncomputable def fockSpatialTranslate {ν : ℕ} (m : ℝ) (b : Fin 3 → ℝ) :
    FockHilbert ν →L[ℂ] FockHilbert ν :=
  fockMultCLM (fun a => fockSpatialPhase b (fockTotalMomentum m a))
    ((continuous_fockSpatialPhase b).measurable.comp (measurable_fockTotalMomentum ν m))
    zero_le_one
    (fun a => (norm_fockSpatialPhase b (fockTotalMomentum m a)).le)

lemma fockSpatialTranslate_comm_fockSemigroup {ν : ℕ} (m : ℝ) (b : Fin 3 → ℝ)
    (z : ℂ) (hz : z ∈ rightHalfPlane) :
    (fockSpatialTranslate (ν := ν) m b).comp (fockSemigroup m z hz) =
      (fockSemigroup m z hz).comp (fockSpatialTranslate m b) := by
  unfold fockSpatialTranslate fockSemigroup
  rw [fockMultCLM_comp, fockMultCLM_comp]
  exact fockMultCLM_congr _ _ _ _ _ _ (fun a => mul_comm _ _)

theorem fockOSMap_osConfigTimeShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig ι) :
    fockOSMap hm M_mode hC (osConfigTimeShift τ hτ A) =
      fockSemigroup m (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) (fockOSMap hm M_mode hC A) := by
  rcases A with ⟨j, α, x, hx⟩
  unfold fockOSMap osConfigTimeShift fockSemigroup
  dsimp only
  let ψ : (Fin 4 → ℝ) → ℂ := fun P => laplaceExp (P 0) (τ : ℂ)
  have hψ_meas : Measurable ψ :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0)))).measurable
  have h_eq : ∀ (r : ℕ) (L : PartialPairing j r)
      (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ),
      euclidLaplace (fun i => x i + euclidTimeVec τ) (L.partialMomentum m p_int k_ext) =
        ψ (∑ a : Fin r, massShellVec m (k_ext a)) *
          euclidLaplace x (L.partialMomentum m p_int k_ext) := by
    intro r L p_int k_ext
    unfold euclidLaplace ψ laplaceExp
    rw [← Complex.exp_add]
    congr 1
    have h_sum0 : (∑ i : Fin j, L.partialMomentum m p_int k_ext i 0) =
        -(∑ a : Fin r, massShellVec m (k_ext a)) 0 := by
      have h := congrArg (fun v : Fin 4 → ℝ => v 0)
        (partialMomentum_sum_eq m L p_int k_ext)
      simpa using h
    have h_term : ∀ i : Fin j,
        (L.partialMomentum m p_int k_ext i 0 : ℂ) * ((x i + euclidTimeVec τ) 0 : ℂ) +
          Complex.I * ((L.partialMomentum m p_int k_ext i 1 : ℂ) *
              ((x i + euclidTimeVec τ) 1 : ℂ) +
            (L.partialMomentum m p_int k_ext i 2 : ℂ) * ((x i + euclidTimeVec τ) 2 : ℂ) +
            (L.partialMomentum m p_int k_ext i 3 : ℂ) * ((x i + euclidTimeVec τ) 3 : ℂ)) =
        (L.partialMomentum m p_int k_ext i 0 : ℂ) * (τ : ℂ) +
          ((L.partialMomentum m p_int k_ext i 0 : ℂ) * (x i 0 : ℂ) +
            Complex.I * ((L.partialMomentum m p_int k_ext i 1 : ℂ) * (x i 1 : ℂ) +
              (L.partialMomentum m p_int k_ext i 2 : ℂ) * (x i 2 : ℂ) +
              (L.partialMomentum m p_int k_ext i 3 : ℂ) * (x i 3 : ℂ))) := by
      intro i
      simp [euclidTimeVec]
      ring
    simp_rw [h_term]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, h_sum0,
        Complex.ofReal_neg]
    ring
  rw [fockMomentumVec_mul_totalMomentum M_mode hC j α
    (partialMomentumBound_euclidLaplace hm hx)
    (partialMomentumBound_euclidLaplace hm (timeShift_mem_posOrderedEuclidN j hx hτ))
    hψ_meas zero_le_one
    (fun a => norm_laplaceExp_le_one (fockEnergy_nonneg m a) (ofReal_mem_rightHalfPlane hτ))
    h_eq]
  exact ContinuousLinearMap.ext_iff.mp
    (fockMultCLM_congr _ _ zero_le_one zero_le_one _ _ (fun _ => rfl)) _

theorem fockOSMap_osConfigSpatialShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (b : Fin 3 → ℝ) (A : OSConfig ι) :
    fockOSMap hm M_mode hC (osConfigSpatialShift b A) =
      fockSpatialTranslate m b (fockOSMap hm M_mode hC A) := by
  rcases A with ⟨j, α, x, hx⟩
  unfold fockOSMap osConfigSpatialShift fockSpatialTranslate
  dsimp only
  have h_eq : ∀ (r : ℕ) (L : PartialPairing j r)
      (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ),
      euclidLaplace (fun i => x i + euclidSpatialVec b) (L.partialMomentum m p_int k_ext) =
        fockSpatialPhase b (∑ a : Fin r, massShellVec m (k_ext a)) *
          euclidLaplace x (L.partialMomentum m p_int k_ext) := by
    intro r L p_int k_ext
    unfold euclidLaplace fockSpatialPhase
    rw [← Complex.exp_add]
    congr 1
    have h_sum_μ : ∀ μ : Fin 4,
        (∑ i : Fin j, L.partialMomentum m p_int k_ext i μ) =
          -(∑ a : Fin r, massShellVec m (k_ext a)) μ := by
      intro μ
      have h := congrArg (fun v : Fin 4 → ℝ => v μ)
        (partialMomentum_sum_eq m L p_int k_ext)
      simpa using h
    have h_term : ∀ i : Fin j,
        (L.partialMomentum m p_int k_ext i 0 : ℂ) * ((x i + euclidSpatialVec b) 0 : ℂ) +
          Complex.I * ((L.partialMomentum m p_int k_ext i 1 : ℂ) *
              ((x i + euclidSpatialVec b) 1 : ℂ) +
            (L.partialMomentum m p_int k_ext i 2 : ℂ) *
              ((x i + euclidSpatialVec b) 2 : ℂ) +
            (L.partialMomentum m p_int k_ext i 3 : ℂ) *
              ((x i + euclidSpatialVec b) 3 : ℂ)) =
        Complex.I * ((L.partialMomentum m p_int k_ext i 1 : ℂ) * (b 0 : ℂ) +
            (L.partialMomentum m p_int k_ext i 2 : ℂ) * (b 1 : ℂ) +
            (L.partialMomentum m p_int k_ext i 3 : ℂ) * (b 2 : ℂ)) +
          ((L.partialMomentum m p_int k_ext i 0 : ℂ) * (x i 0 : ℂ) +
            Complex.I * ((L.partialMomentum m p_int k_ext i 1 : ℂ) * (x i 1 : ℂ) +
              (L.partialMomentum m p_int k_ext i 2 : ℂ) * (x i 2 : ℂ) +
              (L.partialMomentum m p_int k_ext i 3 : ℂ) * (x i 3 : ℂ))) := by
      intro i
      have hb0 : euclidSpatialVec b 0 = 0 := rfl
      have hb1 : euclidSpatialVec b 1 = b 0 := rfl
      have hb2 : euclidSpatialVec b 2 = b 1 := rfl
      have hb3 : euclidSpatialVec b 3 = b 2 := rfl
      simp only [Pi.add_apply, hb0, hb1, hb2, hb3, add_zero]
      push_cast
      ring
    simp_rw [h_term]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        h_sum_μ 1, h_sum_μ 2, h_sum_μ 3,
        Complex.ofReal_neg, Complex.ofReal_neg, Complex.ofReal_neg]
    ring
  exact fockMomentumVec_mul_totalMomentum M_mode hC j α
    (partialMomentumBound_euclidLaplace hm hx)
    (partialMomentumBound_euclidLaplace hm (spatialShift_mem_posOrderedEuclidN j hx b))
    (continuous_fockSpatialPhase b).measurable zero_le_one
    (fun a => (norm_fockSpatialPhase b (fockTotalMomentum m a)).le) h_eq

theorem norm_inner_fockSemigroup_sub_fockVacuum_le {ν : ℕ} {m : ℝ} (hm : 0 < m)
    {τ : ℝ} (hτ : 0 ≤ τ) (x y : FockHilbert ν) :
    ‖⟪x, fockSemigroup m (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) y⟫_ℂ -
        ⟪x, fockVacuum ν⟫_ℂ * ⟪fockVacuum ν, y⟫_ℂ‖ ≤
      ‖x‖ * ‖y‖ * Real.exp (-(m * τ)) := by
  have hxy_int : Integrable (fun a : FockOmega ν =>
      star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) (fockMeasure ν) := by
    refine (L2.integrable_inner (𝕜 := ℂ) x y).congr (Filter.Eventually.of_forall (fun a => ?_))
    simp [RCLike.inner_apply, mul_comm]
  have h1_int : Integrable (fun a : FockOmega ν =>
      laplaceExp (fockEnergy m a) (τ : ℂ) *
        (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a)) (fockMeasure ν) := by
    have h_meas : Measurable (fun a : FockOmega ν => laplaceExp (fockEnergy m a) (τ : ℂ)) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
        (measurable_fockEnergy ν m)
    refine hxy_int.norm.mono' (h_meas.aestronglyMeasurable.mul hxy_int.1)
      (Filter.Eventually.of_forall (fun a => ?_))
    rw [norm_mul]
    calc ‖laplaceExp (fockEnergy m a) (τ : ℂ)‖ *
            ‖star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a‖
        ≤ 1 * ‖star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a‖ :=
          mul_le_mul_of_nonneg_right
            (norm_laplaceExp_le_one (fockEnergy_nonneg m a) (ofReal_mem_rightHalfPlane hτ))
            (norm_nonneg _)
      _ = _ := one_mul _
  have h0_int := integrable_sectorZero_mul_of_integrable hxy_int
  rw [inner_fockSemigroup_eq, inner_fockVacuum_mul_eq_integral, ← integral_sub h1_int h0_int]
  have h_pt : ∀ a : FockOmega ν,
      ‖laplaceExp (fockEnergy m a) (τ : ℂ) *
          (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) -
        (if a.1 = 0 then (1 : ℂ) else 0) *
          (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a)‖ ≤
      Real.exp (-(m * τ)) * (‖(x : FockOmega ν → ℂ) a‖ * ‖(y : FockOmega ν → ℂ) a‖) := by
    intro a
    rw [← sub_mul, norm_mul, norm_mul, norm_star]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rcases a with ⟨r, z⟩
    by_cases hr : r = 0
    · subst hr
      simp only [fockEnergy_zero, laplaceExp_zero_left, ↓reduceIte, sub_self, norm_zero]
      exact (Real.exp_pos _).le
    · simp only [hr, ↓reduceIte, sub_zero, norm_laplaceExp, Complex.ofReal_re]
      exact Real.exp_le_exp.mpr
        (by nlinarith [fockEnergy_ge_mass_of_ne_zero hm (a := ⟨r, z⟩) hr])
  calc ‖∫ a : FockOmega ν,
          (laplaceExp (fockEnergy m a) (τ : ℂ) *
              (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) -
            (if a.1 = 0 then (1 : ℂ) else 0) *
              (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a)) ∂(fockMeasure ν)‖
      ≤ ∫ a : FockOmega ν,
          ‖laplaceExp (fockEnergy m a) (τ : ℂ) *
              (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) -
            (if a.1 = 0 then (1 : ℂ) else 0) *
              (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a)‖ ∂(fockMeasure ν) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ a : FockOmega ν,
          Real.exp (-(m * τ)) *
            (‖(x : FockOmega ν → ℂ) a‖ * ‖(y : FockOmega ν → ℂ) a‖) ∂(fockMeasure ν) := by
        have h_norm_int : Integrable (fun a : FockOmega ν =>
            ‖(x : FockOmega ν → ℂ) a‖ * ‖(y : FockOmega ν → ℂ) a‖) (fockMeasure ν) := by
          refine hxy_int.norm.congr (Filter.Eventually.of_forall (fun a => ?_))
          simp
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          (h_norm_int.const_mul _) (Filter.Eventually.of_forall h_pt)
    _ = Real.exp (-(m * τ)) *
          ∫ a : FockOmega ν,
            ‖(x : FockOmega ν → ℂ) a‖ * ‖(y : FockOmega ν → ℂ) a‖ ∂(fockMeasure ν) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-(m * τ)) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (lp2_integral_norm_mul_le x y) (Real.exp_pos _).le
    _ = ‖x‖ * ‖y‖ * Real.exp (-(m * τ)) := by ring

theorem wickMassShellOS_exponential_cluster {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    {τ : ℝ} (hτ : 0 ≤ τ) (A B : OSConfig ι) :
    ‖osKernel S (wickMassShellS m hm η C hC) A (osConfigTimeShift τ hτ B) -
        osKernel S (wickMassShellS m hm η C hC) A (osVacuumConfig ι) *
          osKernel S (wickMassShellS m hm η C hC) (osVacuumConfig ι) B‖ ≤
      ‖fockOSMap hm M_mode hC A‖ * ‖fockOSMap hm M_mode hC B‖ * Real.exp (-(m * τ)) := by
  rw [← inner_fockOSMap_eq_osKernel hm M_mode hC hC_herm A (osConfigTimeShift τ hτ B),
      ← inner_fockOSMap_eq_osKernel hm M_mode hC hC_herm A (osVacuumConfig ι),
      ← inner_fockOSMap_eq_osKernel hm M_mode hC hC_herm (osVacuumConfig ι) B,
      fockOSMap_osConfigTimeShift hm M_mode hC τ hτ B,
      fockOSMap_osVacuumConfig hm M_mode hC]
  exact norm_inner_fockSemigroup_sub_fockVacuum_le hm hτ
    (fockOSMap hm M_mode hC A) (fockOSMap hm M_mode hC B)

theorem wickMassShellOSTimeCluster {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (D : OSReflectionPositiveData R_rep S)
    (hD : D.𝒮 = wickMassShellS m hm η C hC) :
    OSTimeClusterDecomposition D := by
  intro A B
  rw [hD, tendsto_iff_norm_sub_tendsto_zero]
  have h_tendsto :
      Tendsto (fun τ : ℝ =>
        ‖fockOSMap hm M_mode hC A‖ * ‖fockOSMap hm M_mode hC B‖ *
          Real.exp (-(m * max τ 0))) atTop (𝓝 0) := by
    have h_lin : Tendsto (fun τ : ℝ => -(m * max τ 0)) atTop atBot := by
      have h_max : Filter.Tendsto (fun τ : ℝ => max τ 0) atTop atTop :=
        tendsto_atTop_mono (fun τ => le_max_left τ 0) tendsto_id
      exact tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hm h_max)
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_lin)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun τ => wickMassShellOS_exponential_cluster hm M_mode hC hC_herm (le_max_right τ 0) A B)
    h_tendsto

theorem freeKGOSTimeCluster {m : ℝ} (hm : 0 < m) :
    OSTimeClusterDecomposition (freeKGOSAxioms hm).toReflectionPositiveData :=
  wickMassShellOSTimeCluster hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure]) _ rfl

theorem freeDiracOSTimeCluster {m : ℝ} (hm : 0 < m) :
    OSTimeClusterDecomposition (freeDiracOSAxioms hm).toReflectionPositiveData :=
  wickMassShellOSTimeCluster hm (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_herm m) _ rfl

lemma fockSemigroup_weaklyHolomorphic {ν : ℕ} (m : ℝ) (χ ψ : FockHilbert ν) :
    ∃ F : ℂ → ℂ,
      (∀ (z : ℂ) (hz : z ∈ rightHalfPlane), F z = ⟪χ, fockSemigroup m z hz ψ⟫_ℂ) ∧
      ContinuousOn F rightHalfPlane ∧
      DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
  let g : FockOmega ν → ℂ :=
    fun a => star ((χ : FockOmega ν → ℂ) a) * (ψ : FockOmega ν → ℂ) a
  let dom : FockOmega ν → ℝ :=
    fun a => (‖(χ : FockOmega ν → ℂ) a‖ ^ 2 + ‖(ψ : FockOmega ν → ℂ) a‖ ^ 2) / 2
  have hdom_int : Integrable dom (fockMeasure ν) :=
    ((lp2_integrable_norm_sq χ).add (lp2_integrable_norm_sq ψ)).div_const 2
  have hg_le : ∀ a : FockOmega ν, ‖g a‖ ≤ dom a := by
    intro a
    simp only [g, dom, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖(χ : FockOmega ν → ℂ) a‖ - ‖(ψ : FockOmega ν → ℂ) a‖)]
  have hg_meas : AEStronglyMeasurable g (fockMeasure ν) :=
    (Lp.aestronglyMeasurable χ).star.mul (Lp.aestronglyMeasurable ψ)
  have h_meas_F : ∀ z : ℂ,
      AEStronglyMeasurable
        (fun a : FockOmega ν => laplaceExp (fockEnergy m a) z * g a) (fockMeasure ν) := by
    intro z
    have h_lap : Measurable (fun a : FockOmega ν => laplaceExp (fockEnergy m a) z) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
        (measurable_fockEnergy ν m)
    exact h_lap.aestronglyMeasurable.mul hg_meas
  have h_dom_rhp : ∀ {z : ℂ}, z ∈ rightHalfPlane → ∀ a : FockOmega ν,
      ‖laplaceExp (fockEnergy m a) z * g a‖ ≤ dom a := by
    intro z hz a
    rw [norm_mul]
    calc ‖laplaceExp (fockEnergy m a) z‖ * ‖g a‖
        ≤ 1 * dom a :=
          mul_le_mul (norm_laplaceExp_le_one (fockEnergy_nonneg m a) hz) (hg_le a)
            (norm_nonneg _) zero_le_one
      _ = dom a := one_mul _
  let F : ℂ → ℂ := fun z =>
    ∫ a : FockOmega ν, laplaceExp (fockEnergy m a) z * g a ∂(fockMeasure ν)
  refine ⟨F, fun z hz => (inner_fockSemigroup_eq m z hz χ ψ).symm, ?_, ?_⟩
  · exact MeasureTheory.continuousOn_of_dominated
      (fun z _ => h_meas_F z)
      (fun z hz => Filter.Eventually.of_forall (h_dom_rhp hz))
      hdom_int
      (Filter.Eventually.of_forall (fun a =>
        ((differentiable_laplaceExp (fockEnergy m a)).continuous.mul
          continuous_const).continuousOn))
  · intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr_pos : 0 < r := half_pos hz₀_pos
    let s : Set ℂ := Metric.ball z₀ r
    have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
    have hs_re : ∀ z ∈ s, r ≤ z.re := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h_abs : |z.re - z₀.re| < r := (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
      have h_low := (abs_lt.mp h_abs).1
      dsimp [r] at h_low ⊢
      linarith
    let F' : ℂ → FockOmega ν → ℂ :=
      fun z a => (-(fockEnergy m a : ℂ) * laplaceExp (fockEnergy m a) z) * g a
    have hF'_meas : AEStronglyMeasurable (F' z₀) (fockMeasure ν) := by
      have hE_c : Measurable (fun a : FockOmega ν => -(fockEnergy m a : ℂ)) :=
        (continuous_neg.comp Complex.continuous_ofReal).measurable.comp
          (measurable_fockEnergy ν m)
      have h_eq' : F' z₀ = fun a => (-(fockEnergy m a : ℂ)) *
          (laplaceExp (fockEnergy m a) z₀ * g a) := by
        ext a
        dsimp [F']
        ring
      rw [h_eq']
      exact hE_c.aestronglyMeasurable.mul (h_meas_F z₀)
    let bound : FockOmega ν → ℝ := fun a => r⁻¹ * dom a
    have h_bound_int : Integrable bound (fockMeasure ν) := hdom_int.const_mul r⁻¹
    have h_bound : ∀ᵐ a : FockOmega ν ∂(fockMeasure ν), ∀ z ∈ s, ‖F' z a‖ ≤ bound a := by
      refine Filter.Eventually.of_forall (fun a z hz => ?_)
      have h_lap_norm : ‖-(fockEnergy m a : ℂ) * laplaceExp (fockEnergy m a) z‖ ≤ r⁻¹ := by
        have h_exp_arg : -z.re * fockEnergy m a = -(fockEnergy m a * z.re) := by ring
        rw [norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (fockEnergy_nonneg m a), norm_laplaceExp, h_exp_arg]
        exact mul_exp_neg_mul_le_inv_of_nonneg (fockEnergy_nonneg m a) hr_pos (hs_re z hz)
      dsimp [F', bound]
      rw [norm_mul]
      exact mul_le_mul h_lap_norm (hg_le a) (norm_nonneg _) (inv_nonneg.mpr hr_pos.le)
    have h_diff : ∀ᵐ a : FockOmega ν ∂(fockMeasure ν), ∀ z ∈ s,
        HasDerivAt (fun w => laplaceExp (fockEnergy m a) w * g a) (F' z a) z := by
      refine Filter.Eventually.of_forall (fun a z _ => ?_)
      have h_lin : HasDerivAt (fun w : ℂ => -w * (fockEnergy m a : ℂ))
          (-1 * (fockEnergy m a : ℂ)) z :=
        (hasDerivAt_id z).neg.mul_const (fockEnergy m a : ℂ)
      have h_mul := h_lin.cexp.mul_const (g a)
      unfold laplaceExp
      exact h_mul.congr_deriv (by dsimp [F', laplaceExp]; ring)
    have hz₀_rhp : z₀ ∈ rightHalfPlane := le_of_lt hz₀_pos
    have hF_z₀_int : Integrable
        (fun a : FockOmega ν => laplaceExp (fockEnergy m a) z₀ * g a) (fockMeasure ν) :=
      hdom_int.mono' (h_meas_F z₀) (Filter.Eventually.of_forall (h_dom_rhp hz₀_rhp))
    have h_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds (Filter.Eventually.of_forall h_meas_F) hF_z₀_int hF'_meas
      h_bound h_bound_int h_diff).2
    exact h_deriv.differentiableAt.differentiableWithinAt

lemma fockSemigroup_mem_closedSubmodule {ν : ℕ} (m : ℝ)
    {K : Submodule ℂ (FockHilbert ν)} (hK_closed : IsClosed (K : Set (FockHilbert ν)))
    (hK_real : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (ψ : FockHilbert ν),
      ψ ∈ K → fockSemigroup m (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) ψ ∈ K)
    (z : ℂ) (hz : z ∈ rightHalfPlane) {ψ : FockHilbert ν} (hψ : ψ ∈ K) :
    fockSemigroup m z hz ψ ∈ K := by
  have hK_ortho : Kᗮᗮ = K := by
    rw [K.orthogonal_orthogonal_eq_closure]
    exact SetLike.ext' hK_closed.closure_eq
  rw [← hK_ortho, Submodule.mem_orthogonal]
  intro χ hχ
  rcases fockSemigroup_weaklyHolomorphic m χ ψ with ⟨F, hF_eq, hF_cont, hF_diff⟩
  rw [← hF_eq z hz]
  refine eq_zero_on_rightHalfPlane_of_real_zero hF_diff hF_cont (fun τ hτ => ?_) z hz
  rw [hF_eq (τ : ℂ) (ofReal_mem_rightHalfPlane hτ)]
  exact Submodule.inner_left_of_mem_orthogonal (hK_real τ hτ ψ hψ) hχ

noncomputable def conjugateSubmoduleCLM {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι_E : E →ₗᵢ[ℂ] H) (T : H →L[ℂ] H)
    (hT : ∀ v ∈ LinearMap.range ι_E.toLinearMap,
      T v ∈ LinearMap.range ι_E.toLinearMap) :
    E →L[ℂ] E :=
  let K : Submodule ℂ H := LinearMap.range ι_E.toLinearMap
  let e : E ≃ₗᵢ[ℂ] K := ι_E.equivRange
  let T_K : K →L[ℂ] K :=
    (LinearMap.codRestrict K (T.toLinearMap.comp K.subtype)
      (fun v => hT v.1 v.2)).mkContinuous ‖T‖
      (fun v => by
        change ‖T v.1‖ ≤ ‖T‖ * ‖v.1‖
        exact T.le_opNorm v.1)
  (e.symm.toContinuousLinearEquiv : K →L[ℂ] E).comp
    (T_K.comp (e.toContinuousLinearEquiv : E →L[ℂ] K))

lemma ι_conjugateSubmoduleCLM {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι_E : E →ₗᵢ[ℂ] H) (T : H →L[ℂ] H)
    (hT : ∀ v ∈ LinearMap.range ι_E.toLinearMap,
      T v ∈ LinearMap.range ι_E.toLinearMap)
    (x : E) :
    ι_E (conjugateSubmoduleCLM ι_E T hT x) = T (ι_E x) := by
  let K : Submodule ℂ H := LinearMap.range ι_E.toLinearMap
  let e : E ≃ₗᵢ[ℂ] K := ι_E.equivRange
  have he_symm : ∀ u : K, ι_E (e.symm u) = u.1 := by
    intro u
    have h1 : (e (e.symm u)).1 = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
    exact h1
  exact he_symm ⟨T (ι_E x), hT (ι_E x) ⟨x, rfl⟩⟩

noncomputable def wickMassShellOSContinuousSpectralData {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (D : OSReflectionPositiveData R_rep S)
    (hD : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = wickMassShellS m hm η C hC n α x)
    (hcontr : OSContractionCondition D) :
    OSContinuousSpectralData D hcontr (FockOmega M_mode.ν) :=
  let h_ker : ∀ A B : OSConfig ι,
      ⟪fockOSMap hm M_mode hC A, fockOSMap hm M_mode hC B⟫_ℂ = osKernel S D.𝒮 A B := by
    intro A B
    rw [osKernel_congr_of_eq_on_orderedEuclidN S hD A B]
    exact inner_fockOSMap_eq_osKernel hm M_mode hC hC_herm A B
  let ι_OS : OSHilbert D →ₗᵢ[ℂ] FockHilbert M_mode.ν :=
    wavepacketOSLinearIsometry D (fockOSMap hm M_mode hC) h_ker
  let K : Submodule ℂ (FockHilbert M_mode.ν) := LinearMap.range ι_OS.toLinearMap
  have hK_closed : IsClosed (K : Set (FockHilbert M_mode.ν)) :=
    ι_OS.isometry.isUniformInducing.isComplete_range.isClosed
  have h_inter_real : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (x : OSHilbert D),
      ι_OS (osContractionSemigroup D hcontr τ hτ x) =
        fockSemigroup m (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) (ι_OS x) :=
    fun τ hτ x => wavepacketOSLinearIsometry_intertwines_contraction D hcontr
      (fockOSMap hm M_mode hC) h_ker τ hτ
      (fockSemigroup m (τ : ℂ) (ofReal_mem_rightHalfPlane hτ))
      (fockOSMap_osConfigTimeShift hm M_mode hC τ hτ) x
  have hK_inv : ∀ (z : ℂ) (hz : z ∈ rightHalfPlane),
      ∀ v ∈ K, fockSemigroup m z hz v ∈ K := by
    intro z hz v hv
    refine fockSemigroup_mem_closedSubmodule m hK_closed (fun τ hτ ψ hψ => ?_) z hz hv
    rcases hψ with ⟨x, rfl⟩
    exact ⟨osContractionSemigroup D hcontr τ hτ x, h_inter_real τ hτ x⟩
  let Z : ∀ z : ℂ, z ∈ rightHalfPlane → (OSHilbert D →L[ℂ] OSHilbert D) :=
    fun z hz => conjugateSubmoduleCLM ι_OS (fockSemigroup m z hz) (hK_inv z hz)
  have hZ_inter : ∀ (z : ℂ) (hz : z ∈ rightHalfPlane) (x : OSHilbert D),
      ι_OS (Z z hz x) = fockSemigroup m z hz (ι_OS x) :=
    fun z hz x => ι_conjugateSubmoduleCLM ι_OS (fockSemigroup m z hz) (hK_inv z hz) x
  have h_vac : ι_OS (osVacuum D) = fockVacuum M_mode.ν :=
    (wavepacketOSLinearIsometry_osVacuum D (fockOSMap hm M_mode hC) h_ker).trans
      (fockOSMap_osVacuumConfig hm M_mode hC)
  { μ := fockMeasure M_mode.ν
    E := fockEnergy m
    measurable_E := measurable_fockEnergy M_mode.ν m
    energy_nonneg := fockEnergy_nonneg m
    ℰ :=
      { Z := Z
        real_eq := fun τ hτ => by
          ext x
          apply ι_OS.injective
          rw [hZ_inter, h_inter_real]
        map_add := fun z₁ z₂ h₁ h₂ => by
          ext x
          apply ι_OS.injective
          simp only [ContinuousLinearMap.comp_apply, hZ_inter]
          rw [fockSemigroup_add m h₁ h₂, ContinuousLinearMap.comp_apply]
        vacuum := fun z hz => by
          apply ι_OS.injective
          rw [hZ_inter, h_vac, fockSemigroup_fockVacuum]
        contraction := fun z hz x => by
          rw [← ι_OS.norm_map, ← ι_OS.norm_map x, hZ_inter]
          exact norm_fockSemigroup_le m z hz (ι_OS x)
        adjoint_symm := fun z hz x y => by
          rw [← ι_OS.inner_map_map, ← ι_OS.inner_map_map x, hZ_inter, hZ_inter]
          exact fockSemigroup_adjoint_symm m z hz (ι_OS x) (ι_OS y)
        comm_spatial := fun htrans b z hz => by
          have h_sp : ∀ x : OSHilbert D,
              ι_OS (osSpatialTranslate D htrans b x) =
                fockSpatialTranslate m b (ι_OS x) :=
            wavepacketOSLinearIsometry_intertwines_spatial D htrans
              (fockOSMap hm M_mode hC) h_ker b (fockSpatialTranslate m b)
              (fockOSMap_osConfigSpatialShift hm M_mode hC b)
          ext x
          apply ι_OS.injective
          have hc := congrArg (fun T => T (ι_OS x))
            (fockSpatialTranslate_comm_fockSemigroup (ν := M_mode.ν) m b z hz)
          simp only [ContinuousLinearMap.comp_apply] at hc ⊢
          rw [h_sp, hZ_inter, hc, ← h_sp, ← hZ_inter] }
    wave := fun x => (ι_OS x : FockOmega M_mode.ν → ℂ)
    aestronglyMeasurable_wave := fun x => Lp.aestronglyMeasurable (ι_OS x)
    integrable_norm_sq := fun x => lp2_integrable_norm_sq (ι_OS x)
    norm_sq_eq_integral := fun x => by
      rw [← ι_OS.norm_map x]
      exact lp2_norm_sq_eq_integral (ι_OS x)
    semigroup_inner_eq := fun z hz x y => by
      rw [← ι_OS.inner_map_map, hZ_inter]
      exact inner_fockSemigroup_eq m z hz (ι_OS x) (ι_OS y) }

noncomputable def freeKGOSContinuousSpectralData {m : ℝ} (hm : 0 < m) :
    OSContinuousSpectralData (freeKGOSAxioms hm).toReflectionPositiveData
      (osContractionCondition_of_timeCluster (freeKGOSAxioms hm).toReflectionPositiveData
        (freeKGOSAxioms hm).os1_translation (freeKGOSTimeCluster hm))
      (FockOmega (kgModeData hm).ν) :=
  wickMassShellOSContinuousSpectralData hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure]) _ (fun _ _ _ _ => rfl) _

noncomputable def freeDiracOSContinuousSpectralData {m : ℝ} (hm : 0 < m) :
    OSContinuousSpectralData (freeDiracOSAxioms hm).toReflectionPositiveData
      (osContractionCondition_of_timeCluster (freeDiracOSAxioms hm).toReflectionPositiveData
        (freeDiracOSAxioms hm).os1_translation (freeDiracOSTimeCluster hm))
      (FockOmega (diracModeData hm).ν) :=
  wickMassShellOSContinuousSpectralData hm (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_herm m) _ (fun _ _ _ _ => rfl) _

noncomputable def freeKGOSHolomorphicSemigroup {m : ℝ} (hm : 0 < m) :
    OSHolomorphicSemigroup (freeKGOSAxioms hm).toReflectionPositiveData
      (osContractionCondition_of_timeCluster (freeKGOSAxioms hm).toReflectionPositiveData
        (freeKGOSAxioms hm).os1_translation (freeKGOSTimeCluster hm)) :=
  (freeKGOSContinuousSpectralData hm).ℰ

theorem freeKGOSHolomorphicSemigroup_isWeaklyHolomorphic {m : ℝ} (hm : 0 < m) :
    (freeKGOSHolomorphicSemigroup hm).IsWeaklyHolomorphic :=
  (freeKGOSContinuousSpectralData hm).isWeaklyHolomorphic

noncomputable def freeDiracOSHolomorphicSemigroup {m : ℝ} (hm : 0 < m) :
    OSHolomorphicSemigroup (freeDiracOSAxioms hm).toReflectionPositiveData
      (osContractionCondition_of_timeCluster (freeDiracOSAxioms hm).toReflectionPositiveData
        (freeDiracOSAxioms hm).os1_translation (freeDiracOSTimeCluster hm)) :=
  (freeDiracOSContinuousSpectralData hm).ℰ

theorem freeDiracOSHolomorphicSemigroup_isWeaklyHolomorphic {m : ℝ} (hm : 0 < m) :
    (freeDiracOSHolomorphicSemigroup hm).IsWeaklyHolomorphic :=
  (freeDiracOSContinuousSpectralData hm).isWeaklyHolomorphic

lemma tendsto_integral_exp_I_mul_atTop (f : ℝ → ℂ) :
    Tendsto (fun t : ℝ => ∫ s : ℝ, f s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
      atTop (𝓝 0) := by
  have hc : Tendsto (fun t : ℝ => -(t / (2 * Real.pi))) atTop (cocompact ℝ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
    have h_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
    have h_lin : Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop h_pos tendsto_id
    refine tendsto_atTop_mono (fun t => ?_) h_lin
    rw [Real.dist_eq, sub_zero, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self t) h_pos.le
  have h_rl := (Real.tendsto_integral_exp_smul_cocompact f).comp hc
  refine h_rl.congr (fun t => ?_)
  dsimp only [Function.comp_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have h_arg : (((2 * Real.pi * -(s * -(t / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (t : ℂ) * (s : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [h_arg, mul_comm]

lemma tendsto_setIntegral_oscillatory_of_injOn
    {S : Set ℝ} (hS : MeasurableSet S)
    {φ φ' : ℝ → ℝ} (hφ' : ∀ s ∈ S, HasDerivWithinAt φ (φ' s) S s)
    (h_inj : Set.InjOn φ S) (h_ne : ∀ s ∈ S, φ' s ≠ 0)
    (h_img : MeasurableSet (φ '' S)) (g : ℝ → ℂ) :
    Tendsto (fun t : ℝ =>
      ∫ s in S, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ)))
      atTop (𝓝 0) := by
  let H : ℝ → ℂ := Set.indicator (φ '' S)
    (fun u => (|φ' (Function.invFunOn φ S u)|)⁻¹ • g (Function.invFunOn φ S u))
  have h_eq : ∀ t : ℝ,
      (∫ u : ℝ, H u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) =
        ∫ s in S, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ)) := by
    intro t
    let Kt : ℝ → ℂ := fun u => H u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
    have h_ind : Kt = Set.indicator (φ '' S) Kt := by
      ext u
      by_cases hu : u ∈ φ '' S
      · simp [hu]
      · simp [Kt, H, hu]
    change (∫ u : ℝ, Kt u) = _
    rw [h_ind, integral_indicator h_img,
        integral_image_eq_integral_abs_deriv_smul hS hφ' h_inj Kt]
    refine setIntegral_congr_fun hS (fun s hs => ?_)
    dsimp only [Kt, H]
    have hmem : φ s ∈ φ '' S := Set.mem_image_of_mem φ hs
    have hinv : Function.invFunOn φ S (φ s) = s := h_inj.leftInvOn_invFunOn hs
    have habs : |φ' s| ≠ 0 := abs_ne_zero.mpr (h_ne s hs)
    rw [Set.indicator_of_mem hmem, hinv, Complex.real_smul, Complex.real_smul,
        ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ habs,
        Complex.ofReal_one, one_mul]
  exact (tendsto_integral_exp_I_mul_atTop H).congr h_eq

lemma tendsto_setIntegral_oscillatory_of_hasDerivAt_sign
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_conv : Convex ℝ S)
    {φ φ' : ℝ → ℝ} (hφ : ∀ s : ℝ, HasDerivAt φ (φ' s) s)
    (h_sign : (∀ s ∈ S, 0 < φ' s) ∨ (∀ s ∈ S, φ' s < 0))
    (g : ℝ → ℂ) :
    Tendsto (fun t : ℝ =>
      ∫ s in S, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ)))
      atTop (𝓝 0) := by
  have hφ_cont : Continuous φ :=
    Differentiable.continuous (𝕜 := ℝ) (fun s => (hφ s).differentiableAt)
  have hφ_within : ∀ s ∈ S, HasDerivWithinAt φ (φ' s) S s :=
    fun s _ => (hφ s).hasDerivWithinAt
  rcases h_sign with h_pos | h_neg
  · have h_sm : StrictMonoOn φ S :=
      strictMonoOn_of_deriv_pos hS_conv hφ_cont.continuousOn
        (fun s hs => by rw [(hφ s).deriv]; exact h_pos s (interior_subset hs))
    exact tendsto_setIntegral_oscillatory_of_injOn hS_meas hφ_within h_sm.injOn
      (fun s hs => (h_pos s hs).ne') (hS_meas.image_of_monotoneOn h_sm.monotoneOn) g
  · have h_sa : StrictAntiOn φ S :=
      strictAntiOn_of_deriv_neg hS_conv hφ_cont.continuousOn
        (fun s hs => by rw [(hφ s).deriv]; exact h_neg s (interior_subset hs))
    exact tendsto_setIntegral_oscillatory_of_injOn hS_meas hφ_within h_sa.injOn
      (fun s hs => (h_neg s hs).ne) (hS_meas.image_of_antitoneOn h_sa.antitoneOn) g

noncomputable def hyperboloidVel (M s : ℝ) : ℝ :=
  s / Real.sqrt (M ^ 2 + s ^ 2)

lemma abs_hyperboloidVel_lt_one {M : ℝ} (hM : 0 < M) (s : ℝ) :
    |hyperboloidVel M s| < 1 := by
  have hden : 0 < Real.sqrt (M ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h_lt : |s| < Real.sqrt (M ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith [mul_self_pos.mpr hM.ne'])
  unfold hyperboloidVel
  rw [abs_div, abs_of_pos hden, div_lt_one hden]
  exact h_lt

lemma hasDerivAt_sqrt_sq_add_sq {M : ℝ} (hM : 0 < M) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (M ^ 2 + x ^ 2)) (hyperboloidVel M s) s := by
  have h_pos : M ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h_quad : HasDerivAt (fun x : ℝ => M ^ 2 + x ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add (M ^ 2))
  refine (h_quad.sqrt h_pos).congr_deriv ?_
  unfold hyperboloidVel
  have h_sqrt_ne : Real.sqrt (M ^ 2 + s ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [h_sqrt_ne]

lemma strictMono_hyperboloidVel {M : ℝ} (hM : 0 < M) :
    StrictMono (hyperboloidVel M) := by
  have h_deriv : ∀ s : ℝ,
      HasDerivAt (hyperboloidVel M)
        (M ^ 2 / (Real.sqrt (M ^ 2 + s ^ 2) * (M ^ 2 + s ^ 2))) s := by
    intro s
    have h_pos : 0 < M ^ 2 + s ^ 2 := by positivity
    have h_sqrt_pos : 0 < Real.sqrt (M ^ 2 + s ^ 2) := Real.sqrt_pos.mpr h_pos
    have h_q := (hasDerivAt_id s).div (hasDerivAt_sqrt_sq_add_sq hM s) h_sqrt_pos.ne'
    refine h_q.congr_deriv ?_
    unfold hyperboloidVel
    dsimp only [id_eq]
    have h_sq : Real.sqrt (M ^ 2 + s ^ 2) ^ 2 = M ^ 2 + s ^ 2 := Real.sq_sqrt h_pos.le
    rw [h_sq]
    field_simp [h_sqrt_pos.ne', h_pos.ne']
    rw [h_sq]
    ring
  refine strictMono_of_deriv_pos (fun s => ?_)
  rw [(h_deriv s).deriv]
  have h_pos : 0 < M ^ 2 + s ^ 2 := by positivity
  have h_sqrt_pos : 0 < Real.sqrt (M ^ 2 + s ^ 2) := Real.sqrt_pos.mpr h_pos
  positivity

lemma tendsto_hyperboloid_oscillatory {M : ℝ} (hM : 0 < M)
    {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (c₀ : ℝ)
    {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (fun t : ℝ =>
      ∫ s : ℝ, g s * Complex.exp (Complex.I * (t : ℂ) *
        ((a₀ * Real.sqrt (M ^ 2 + s ^ 2) - a₁ * s + c₀ : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  let φ : ℝ → ℝ := fun s => a₀ * Real.sqrt (M ^ 2 + s ^ 2) - a₁ * s + c₀
  let φ' : ℝ → ℝ := fun s => a₀ * hyperboloidVel M s - a₁
  have hφ : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 := (hasDerivAt_sqrt_sq_add_sq hM s).const_mul a₀
    have h2 : HasDerivAt (fun x : ℝ => a₁ * x) a₁ s := by
      simpa using (hasDerivAt_id s).const_mul a₁
    simpa [φ, φ'] using (h1.sub h2).add_const c₀
  change Tendsto (fun t : ℝ =>
    ∫ s : ℝ, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))) atTop (𝓝 0)
  by_cases h_cmp : |a₀| ≤ |a₁|
  · have h_univ : ∀ t : ℝ,
        (∫ s : ℝ, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))) =
          ∫ s in Set.univ, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ)) :=
      fun _ => Measure.restrict_univ.symm ▸ rfl
    rw [funext h_univ]
    refine tendsto_setIntegral_oscillatory_of_hasDerivAt_sign
      MeasurableSet.univ convex_univ hφ ?_ g
    have h_abs_lt : ∀ s : ℝ, |a₀ * hyperboloidVel M s| < |a₁| := by
      intro s
      rw [abs_mul]
      have hv := abs_hyperboloidVel_lt_one hM s
      have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀
      exact (mul_lt_of_lt_one_right ha₀_pos hv).trans_le h_cmp
    by_cases ha₁_nn : 0 ≤ a₁
    · refine Or.inr (fun s _ => ?_)
      have h_lt := (abs_lt.mp (h_abs_lt s)).2
      rw [abs_of_nonneg ha₁_nn] at h_lt
      dsimp [φ']
      linarith
    · refine Or.inl (fun s _ => ?_)
      have ha₁_neg : a₁ < 0 := not_le.mp ha₁_nn
      have h_lt := (abs_lt.mp (h_abs_lt s)).1
      rw [abs_of_neg ha₁_neg] at h_lt
      dsimp [φ']
      linarith
  · have h_cmp_lt : |a₁| < |a₀| := not_le.mp h_cmp
    let r : ℝ := a₁ / a₀
    have hr_abs : |r| < 1 := by
      dsimp [r]
      rw [abs_div, div_lt_one (abs_pos.mpr ha₀)]
      exact h_cmp_lt
    have hr_sq : 0 < 1 - r ^ 2 := by
      have hsq : r ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hr_abs)
      linarith
    let s₀ : ℝ := r * M / Real.sqrt (1 - r ^ 2)
    have hv_s₀ : hyperboloidVel M s₀ = r := by
      have h_root_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hr_sq
      have h_sum_sq : M ^ 2 + s₀ ^ 2 = M ^ 2 / (1 - r ^ 2) := by
        dsimp [s₀]
        rw [div_pow, mul_pow, Real.sq_sqrt hr_sq.le]
        field_simp [hr_sq.ne']
        ring
      unfold hyperboloidVel
      rw [h_sum_sq, Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le]
      dsimp [s₀]
      field_simp [hM.ne', h_root_pos.ne']
    have hφ'_eq : ∀ s : ℝ, φ' s = a₀ * (hyperboloidVel M s - hyperboloidVel M s₀) := by
      intro s
      dsimp [φ']
      rw [hv_s₀]
      dsimp [r]
      field_simp [ha₀]
    have h_split : ∀ t : ℝ,
        (∫ s : ℝ, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))) =
          (∫ s in Set.Iio s₀, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))) +
            (∫ s in Set.Ioi s₀, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))) := by
      intro t
      let F_t : ℝ → ℂ := fun s => g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))
      have hF_int : Integrable F_t volume := by
        have h_meas : Measurable (fun s : ℝ =>
            Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))) := by
          have hφ_cont : Continuous φ :=
            Differentiable.continuous (𝕜 := ℝ) (fun s => (hφ s).differentiableAt)
          exact Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hφ_cont.measurable))
        refine hg.norm.mono' (hg.1.mul h_meas.aestronglyMeasurable)
          (Filter.Eventually.of_forall (fun s => ?_))
        dsimp [F_t]
        rw [norm_mul]
        have h_exp_norm : ‖Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ))‖ = 1 := by
          have h_im : Complex.I * (t : ℂ) * (φ s : ℂ) = ((t * φ s : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h_im, Complex.norm_exp_ofReal_mul_I]
        rw [h_exp_norm, mul_one]
      have h_union1 : Set.Iio s₀ ∪ Set.Ici s₀ = Set.univ := Set.Iio_union_Ici
      have h_disj1 : Disjoint (Set.Iio s₀) (Set.Ici s₀) :=
        Set.disjoint_left.mpr (fun _ hx₁ hx₂ =>
          not_le_of_gt (Set.mem_Iio.mp hx₁) (Set.mem_Ici.mp hx₂))
      have h_union2 : ({s₀} : Set ℝ) ∪ Set.Ioi s₀ = Set.Ici s₀ := by
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_Ici]
        rw [eq_comm]
        exact le_iff_eq_or_lt.symm
      have h_disj2 : Disjoint ({s₀} : Set ℝ) (Set.Ioi s₀) :=
        Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl)
      have h_sing : (∫ s in ({s₀} : Set ℝ), F_t s) = 0 := by
        rw [Measure.restrict_eq_zero.mpr (measure_singleton s₀), integral_zero_measure]
      change (∫ s : ℝ, F_t s) = (∫ s in Set.Iio s₀, F_t s) + (∫ s in Set.Ioi s₀, F_t s)
      have h_lhs : (∫ s : ℝ, F_t s) = ∫ s in Set.univ, F_t s :=
        Measure.restrict_univ.symm ▸ rfl
      rw [h_lhs, ← h_union1,
          setIntegral_union h_disj1 measurableSet_Ici hF_int.integrableOn hF_int.integrableOn,
          ← h_union2,
          setIntegral_union h_disj2 measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
          h_sing, zero_add]
    rw [funext h_split]
    have h_left : Tendsto (fun t : ℝ =>
        ∫ s in Set.Iio s₀, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ)))
        atTop (𝓝 0) := by
      refine tendsto_setIntegral_oscillatory_of_hasDerivAt_sign
        measurableSet_Iio (convex_Iio s₀) hφ ?_ g
      rcases lt_or_gt_of_ne ha₀ with ha_neg | ha_pos
      · refine Or.inl (fun s hs => ?_)
        rw [hφ'_eq s]
        exact mul_pos_of_neg_of_neg ha_neg (sub_neg.mpr (strictMono_hyperboloidVel hM hs))
      · refine Or.inr (fun s hs => ?_)
        rw [hφ'_eq s]
        exact mul_neg_of_pos_of_neg ha_pos (sub_neg.mpr (strictMono_hyperboloidVel hM hs))
    have h_right : Tendsto (fun t : ℝ =>
        ∫ s in Set.Ioi s₀, g s * Complex.exp (Complex.I * (t : ℂ) * (φ s : ℂ)))
        atTop (𝓝 0) := by
      refine tendsto_setIntegral_oscillatory_of_hasDerivAt_sign
        measurableSet_Ioi (convex_Ioi s₀) hφ ?_ g
      rcases lt_or_gt_of_ne ha₀ with ha_neg | ha_pos
      · refine Or.inr (fun s hs => ?_)
        rw [hφ'_eq s]
        exact mul_neg_of_neg_of_pos ha_neg (sub_pos.mpr (strictMono_hyperboloidVel hM hs))
      · refine Or.inl (fun s hs => ?_)
        rw [hφ'_eq s]
        exact mul_pos ha_pos (sub_pos.mpr (strictMono_hyperboloidVel hM hs))
    simpa using h_left.add h_right

theorem tendsto_massShell_oscillatory {m : ℝ} (hm : 0 < m)
    {a : Fin 4 → ℝ} (ha : a ≠ 0)
    {G : (Fin 3 → ℝ) → ℂ} (hG : Integrable G volume) :
    Tendsto (fun t : ℝ =>
      ∫ q : Fin 3 → ℝ,
        G q * Complex.exp (Complex.I * (t : ℂ) * (minkowskiInner (massShellVec m q) a : ℂ)))
      atTop (𝓝 0) := by
  by_cases ha0 : a 0 = 0
  · have hex : ∃ j : Fin 3, a j.succ ≠ 0 := by
      by_contra h_all
      apply ha
      ext μ
      refine Fin.cases ha0 (fun j => not_ne_iff.mp (fun hj => h_all ⟨j, hj⟩)) μ
    rcases hex with ⟨j, hj⟩
    let mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
    have hG_prod : Integrable (fun sq : ℝ × (Fin 2 → ℝ) => G (e sq)) (volume.prod volume) :=
      (mp.integrable_comp_emb e.measurableEmbedding).mpr hG
    have h_int_prod : ∀ t : ℝ, Integrable
        (fun sq : ℝ × (Fin 2 → ℝ) => G (e sq) * Complex.exp (Complex.I * (t : ℂ) *
          (minkowskiInner (massShellVec m (e sq)) a : ℂ)))
        (volume.prod volume) := by
      intro t
      have h_cont : Continuous (fun q : Fin 3 → ℝ =>
          Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m q) a : ℂ))) := by
        have h_in : Continuous (fun q : Fin 3 → ℝ => minkowskiInner (massShellVec m q) a) := by
          simp only [minkowskiInner_explicit]
          have hc : ∀ μ : Fin 4, Continuous (fun q : Fin 3 → ℝ => massShellVec m q μ) :=
            fun μ => (continuous_apply μ).comp (continuous_massShellVec m)
          exact (((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)).sub
            ((hc 2).mul continuous_const) |>.sub ((hc 3).mul continuous_const)
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp h_in))
      refine hG_prod.norm.mono'
        (hG_prod.1.mul (h_cont.measurable.comp e.measurable).aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun sq => ?_))
      rw [norm_mul]
      have h_en : ‖Complex.exp (Complex.I * (t : ℂ) *
          (minkowskiInner (massShellVec m (e sq)) a : ℂ))‖ = 1 := by
        have h_im : Complex.I * (t : ℂ) * (minkowskiInner (massShellVec m (e sq)) a : ℂ) =
            ((t * minkowskiInner (massShellVec m (e sq)) a : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h_im, Complex.norm_exp_ofReal_mul_I]
      rw [h_en, mul_one]
    have h_fub : ∀ t : ℝ,
        (∫ q : Fin 3 → ℝ,
          G q * Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m q) a : ℂ))) =
        ∫ q' : Fin 2 → ℝ,
          (∫ s : ℝ, G (e (s, q')) * Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ))) := by
      intro t
      rw [← mp.integral_comp']
      exact integral_prod_symm _ (h_int_prod t)
    rw [funext h_fub]
    have h_dom_int : Integrable
        (fun q' : Fin 2 → ℝ => ∫ s : ℝ, ‖G (e (s, q'))‖) volume :=
      hG_prod.norm.integral_prod_right
    have h0_int : (0 : ℂ) = ∫ _ : Fin 2 → ℝ, (0 : ℂ) := by simp
    rw [h0_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun q' => ∫ s : ℝ, ‖G (e (s, q'))‖) ?_ ?_ h_dom_int ?_
    · exact Filter.Eventually.of_forall (fun t => (h_int_prod t).integral_prod_right.1)
    · refine Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun q' => ?_))
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Filter.Eventually.of_forall (fun s => ?_))))
      dsimp only
      rw [norm_mul]
      have h_en : ‖Complex.exp (Complex.I * (t : ℂ) *
          (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ))‖ = 1 := by
        have h_im : Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ) =
            ((t * minkowskiInner (massShellVec m (e (s, q'))) a : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h_im, Complex.norm_exp_ofReal_mul_I]
      rw [h_en, mul_one]
    · refine Filter.Eventually.of_forall (fun q' => ?_)
      have h_lin_phase : ∃ c₀ : ℝ, ∀ s : ℝ,
          minkowskiInner (massShellVec m (e (s, q'))) a = -(a j.succ) * s + c₀ := by
        fin_cases j
        · refine ⟨-(q' 0 * a 2 + q' 1 * a 3), fun s => ?_⟩
          have he0 : e (s, q') 0 = s := by simp [e]
          have he1 : e (s, q') 1 = q' 0 := by simp [e]
          have he2 : e (s, q') 2 = q' 1 := by
            suffices h : @Fin.cons 2 (fun _ => ℝ) s q' 2 = q' 1 by simpa [e] using h
            rw [← Fin.succ_one_eq_two, Fin.cons_succ]
          simp [minkowskiInner_explicit, massShellVec, ha0, he0, he1, he2]
          ring
        · refine ⟨-(q' 0 * a 1 + q' 1 * a 3), fun s => ?_⟩
          have hi0 : Fin.insertNth (α := fun _ : Fin 3 => ℝ) 1 s q' 0 = q' 0 := rfl
          have hi2 : Fin.insertNth (α := fun _ : Fin 3 => ℝ) 1 s q' 2 = q' 1 := rfl
          simp [e, minkowskiInner_explicit, massShellVec, ha0, hi0, hi2]
          ring
        · refine ⟨-(q' 0 * a 1 + q' 1 * a 2), fun s => ?_⟩
          have hi0 : Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 s q' 0 = q' 0 := rfl
          have hi1 : Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 s q' 1 = q' 1 := rfl
          simp [e, minkowskiInner_explicit, massShellVec, ha0, hi0, hi1]
          ring
      rcases h_lin_phase with ⟨c₀, hc₀⟩
      have h_univ : ∀ t : ℝ,
          (∫ s : ℝ, G (e (s, q')) * Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ))) =
          ∫ s in Set.univ, G (e (s, q')) * Complex.exp (Complex.I * (t : ℂ) *
            ((-(a j.succ) * s + c₀ : ℝ) : ℂ)) := by
        intro t
        rw [Measure.restrict_univ]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun s => by dsimp only; rw [hc₀ s]))
      rw [funext h_univ]
      have h_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ => -(a j.succ) * x + c₀) (-(a j.succ)) s := by
        intro s
        simpa using ((hasDerivAt_id s).const_mul (-(a j.succ))).add_const c₀
      refine tendsto_setIntegral_oscillatory_of_hasDerivAt_sign
        MeasurableSet.univ convex_univ h_deriv ?_ (fun s => G (e (s, q')))
      rcases lt_or_gt_of_ne (neg_ne_zero.mpr hj) with hneg | hpos
      · exact Or.inr (fun _ _ => hneg)
      · exact Or.inl (fun _ _ => hpos)
  · let mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have hG_prod : Integrable (fun sq : ℝ × (Fin 2 → ℝ) => G (e sq)) (volume.prod volume) :=
      (mp.integrable_comp_emb e.measurableEmbedding).mpr hG
    have h_int_prod : ∀ t : ℝ, Integrable
        (fun sq : ℝ × (Fin 2 → ℝ) => G (e sq) * Complex.exp (Complex.I * (t : ℂ) *
          (minkowskiInner (massShellVec m (e sq)) a : ℂ)))
        (volume.prod volume) := by
      intro t
      have h_cont : Continuous (fun q : Fin 3 → ℝ =>
          Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m q) a : ℂ))) := by
        have h_in : Continuous (fun q : Fin 3 → ℝ => minkowskiInner (massShellVec m q) a) := by
          simp only [minkowskiInner_explicit]
          have hc : ∀ μ : Fin 4, Continuous (fun q : Fin 3 → ℝ => massShellVec m q μ) :=
            fun μ => (continuous_apply μ).comp (continuous_massShellVec m)
          exact (((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)).sub
            ((hc 2).mul continuous_const) |>.sub ((hc 3).mul continuous_const)
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp h_in))
      refine hG_prod.norm.mono'
        (hG_prod.1.mul (h_cont.measurable.comp e.measurable).aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun sq => ?_))
      rw [norm_mul]
      have h_en : ‖Complex.exp (Complex.I * (t : ℂ) *
          (minkowskiInner (massShellVec m (e sq)) a : ℂ))‖ = 1 := by
        have h_im : Complex.I * (t : ℂ) * (minkowskiInner (massShellVec m (e sq)) a : ℂ) =
            ((t * minkowskiInner (massShellVec m (e sq)) a : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h_im, Complex.norm_exp_ofReal_mul_I]
      rw [h_en, mul_one]
    have h_fub : ∀ t : ℝ,
        (∫ q : Fin 3 → ℝ,
          G q * Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m q) a : ℂ))) =
        ∫ q' : Fin 2 → ℝ,
          (∫ s : ℝ, G (e (s, q')) * Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ))) := by
      intro t
      rw [← mp.integral_comp']
      exact integral_prod_symm _ (h_int_prod t)
    rw [funext h_fub]
    have h_dom_int : Integrable
        (fun q' : Fin 2 → ℝ => ∫ s : ℝ, ‖G (e (s, q'))‖) volume :=
      hG_prod.norm.integral_prod_right
    have h_ae_int : ∀ᵐ q' : Fin 2 → ℝ ∂volume,
        Integrable (fun s : ℝ => G (e (s, q'))) volume :=
      (integrable_prod_iff' hG_prod.1).mp hG_prod |>.1
    have h0_int : (0 : ℂ) = ∫ _ : Fin 2 → ℝ, (0 : ℂ) := by simp
    rw [h0_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun q' => ∫ s : ℝ, ‖G (e (s, q'))‖) ?_ ?_ h_dom_int ?_
    · exact Filter.Eventually.of_forall (fun t => (h_int_prod t).integral_prod_right.1)
    · refine Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun q' => ?_))
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Filter.Eventually.of_forall (fun s => ?_))))
      dsimp only
      rw [norm_mul]
      have h_en : ‖Complex.exp (Complex.I * (t : ℂ) *
          (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ))‖ = 1 := by
        have h_im : Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ) =
            ((t * minkowskiInner (massShellVec m (e (s, q'))) a : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h_im, Complex.norm_exp_ofReal_mul_I]
      rw [h_en, mul_one]
    · filter_upwards [h_ae_int] with q' hGq'
      let M : ℝ := Real.sqrt (m ^ 2 + (q' 0) ^ 2 + (q' 1) ^ 2)
      have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
      let c₀ : ℝ := -(q' 0 * a 2 + q' 1 * a 3)
      have h_phase : ∀ s : ℝ,
          minkowskiInner (massShellVec m (e (s, q'))) a =
            a 0 * Real.sqrt (M ^ 2 + s ^ 2) - a 1 * s + c₀ := by
        intro s
        have hM_sq : M ^ 2 = m ^ 2 + (q' 0) ^ 2 + (q' 1) ^ 2 :=
          Real.sq_sqrt (by positivity)
        have he0 : e (s, q') 0 = s := by simp [e]
        have he1 : e (s, q') 1 = q' 0 := by simp [e]
        have he2 : e (s, q') 2 = q' 1 := by
          suffices h : @Fin.cons 2 (fun _ => ℝ) s q' 2 = q' 1 by simpa [e] using h
          rw [← Fin.succ_one_eq_two, Fin.cons_succ]
        have h_en_eq : massShellEnergy m (e (s, q')) = Real.sqrt (M ^ 2 + s ^ 2) := by
          unfold massShellEnergy massShellSpatialSq
          rw [he0, he1, he2]
          congr 1
          rw [hM_sq]
          ring
        simp [minkowskiInner_explicit, massShellVec, he0, he1, he2, h_en_eq]
        dsimp [c₀]
        ring
      have h_phase_int : ∀ t : ℝ,
          (∫ s : ℝ, G (e (s, q')) * Complex.exp (Complex.I * (t : ℂ) *
            (minkowskiInner (massShellVec m (e (s, q'))) a : ℂ))) =
          ∫ s : ℝ, G (e (s, q')) * Complex.exp (Complex.I * (t : ℂ) *
            ((a 0 * Real.sqrt (M ^ 2 + s ^ 2) - a 1 * s + c₀ : ℝ) : ℂ)) :=
        fun _ => integral_congr_ae (Filter.Eventually.of_forall (fun s => by
          dsimp only; rw [h_phase s]))
      rw [funext h_phase_int]
      exact tendsto_hyperboloid_oscillatory hM_pos ha0 c₀ hGq'

noncomputable def fockMinkowskiPhase (b : Fin 4 → ℝ) (P : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (minkowskiInner P b : ℂ))

lemma continuous_fockMinkowskiPhase (b : Fin 4 → ℝ) :
    Continuous (fockMinkowskiPhase b) := by
  unfold fockMinkowskiPhase
  have h_in : Continuous (fun P : Fin 4 → ℝ => minkowskiInner P b) := by
    simp only [minkowskiInner_explicit]
    exact (((continuous_apply 0).mul continuous_const).sub
      ((continuous_apply 1).mul continuous_const)).sub
      ((continuous_apply 2).mul continuous_const) |>.sub
      ((continuous_apply 3).mul continuous_const)
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp h_in))

lemma norm_fockMinkowskiPhase (b : Fin 4 → ℝ) (P : Fin 4 → ℝ) :
    ‖fockMinkowskiPhase b P‖ = 1 := by
  unfold fockMinkowskiPhase
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

noncomputable def fockMinkowskiTranslate {ν : ℕ} (m : ℝ) (b : Fin 4 → ℝ) :
    FockHilbert ν →L[ℂ] FockHilbert ν :=
  fockMultCLM (fun z => fockMinkowskiPhase b (fockTotalMomentum m z))
    ((continuous_fockMinkowskiPhase b).measurable.comp (measurable_fockTotalMomentum ν m))
    zero_le_one
    (fun z => (norm_fockMinkowskiPhase b (fockTotalMomentum m z)).le)

theorem fockWightmanMap_wightmanConfigTranslate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (b : Fin 4 → ℝ) (A : WightmanConfig ι) :
    fockWightmanMap M_mode hC (wightmanConfigTranslate b A) =
      fockMinkowskiTranslate m b (fockWightmanMap M_mode hC A) := by
  rcases A with ⟨j, α, f⟩
  unfold fockWightmanMap fockSchwartzVec wightmanConfigTranslate fockMinkowskiTranslate
  dsimp only [compactSchwartzTranslate_val]
  have h_eq : ∀ (r : ℕ) (L : PartialPairing j r)
      (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ),
      minkowskiFourier (schwartzDiagTranslateN j b f.val) (L.partialMomentum m p_int k_ext) =
        fockMinkowskiPhase b (∑ a : Fin r, massShellVec m (k_ext a)) *
          minkowskiFourier f.val (L.partialMomentum m p_int k_ext) := by
    intro r L p_int k_ext
    rw [minkowskiFourier_schwartzDiagTranslateN, partialMomentum_sum_eq m L p_int k_ext]
    unfold fockMinkowskiPhase
    congr 1
    have h_neg : minkowskiInner (-∑ a : Fin r, massShellVec m (k_ext a)) b =
        -minkowskiInner (∑ a : Fin r, massShellVec m (k_ext a)) b := by
      simp only [minkowskiInner_explicit, Pi.neg_apply]
      ring
    rw [h_neg, Complex.ofReal_neg, mul_neg, neg_neg]
  exact fockMomentumVec_mul_totalMomentum M_mode hC j α
    (partialMomentumBound_minkowskiFourier m j f.val)
    (partialMomentumBound_minkowskiFourier m j (schwartzDiagTranslateN j b f.val))
    (continuous_fockMinkowskiPhase b).measurable zero_le_one
    (fun z => (norm_fockMinkowskiPhase b (fockTotalMomentum m z)).le) h_eq

theorem tendsto_inner_fockMinkowskiTranslate_atTop {ν : ℕ} {m : ℝ} (hm : 0 < m)
    {a : Fin 4 → ℝ} (ha : a ≠ 0) (x y : FockHilbert ν) :
    Tendsto (fun t : ℝ => ⟪x, fockMinkowskiTranslate m (t • a) y⟫_ℂ)
      atTop (𝓝 (⟪x, fockVacuum ν⟫_ℂ * ⟪fockVacuum ν, y⟫_ℂ)) := by
  rw [tendsto_sub_nhds_zero_iff.symm]
  let h : FockOmega ν → ℂ :=
    fun z => star ((x : FockOmega ν → ℂ) z) * (y : FockOmega ν → ℂ) z
  have hh_int : Integrable h (fockMeasure ν) := by
    refine (L2.integrable_inner (𝕜 := ℂ) x y).congr (Filter.Eventually.of_forall (fun z => ?_))
    simp [h, RCLike.inner_apply, mul_comm]
  let F_t : ℝ → FockOmega ν → ℂ := fun t z =>
    (fockMinkowskiPhase (t • a) (fockTotalMomentum m z) -
      (if z.1 = 0 then (1 : ℂ) else 0)) * h z
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F_t t) (fockMeasure ν) := by
    intro t
    have h_ind_eq : (fun z : FockOmega ν => if z.1 = 0 then (1 : ℂ) else 0) =
        sectorToOmega ν 0 (fun _ => (1 : ℂ)) := by
      ext z
      by_cases h0 : z.1 = 0 <;> simp [sectorToOmega, h0]
    have h_ind : Measurable (fun z : FockOmega ν => if z.1 = 0 then (1 : ℂ) else 0) := by
      rw [h_ind_eq]
      exact measurable_sectorToOmega measurable_const
    have h_ph : Measurable (fun z : FockOmega ν =>
        fockMinkowskiPhase (t • a) (fockTotalMomentum m z)) :=
      (continuous_fockMinkowskiPhase (t • a)).measurable.comp (measurable_fockTotalMomentum ν m)
    exact (h_ph.sub h_ind).aestronglyMeasurable.mul hh_int.1
  have hF_le : ∀ (t : ℝ) (z : FockOmega ν), ‖F_t t z‖ ≤ 2 * ‖h z‖ := by
    intro t z
    dsimp [F_t]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_fockMinkowskiPhase]
    by_cases h0 : z.1 = 0
    · simp [h0]
      norm_num
    · simp [h0]
  have hF_int : ∀ t : ℝ, Integrable (F_t t) (fockMeasure ν) :=
    fun t => (hh_int.norm.const_mul 2).mono' (hF_meas t)
      (Filter.Eventually.of_forall (hF_le t))
  have h_diff_eq : ∀ t : ℝ,
      ⟪x, fockMinkowskiTranslate m (t • a) y⟫_ℂ -
        ⟪x, fockVacuum ν⟫_ℂ * ⟪fockVacuum ν, y⟫_ℂ =
      ∑' r : ℕ, ∫ w : FockSectorDom ν r, F_t t ⟨r, w⟩ ∂(fockSectorMeasure ν r) := by
    intro t
    unfold fockMinkowskiTranslate
    rw [inner_fockMultCLM_right, inner_fockVacuum_mul_eq_integral,
        ← integral_sub (by
          refine hh_int.norm.mono'
            (((continuous_fockMinkowskiPhase (t • a)).measurable.comp
              (measurable_fockTotalMomentum ν m)).aestronglyMeasurable.mul hh_int.1)
            (Filter.Eventually.of_forall (fun z => ?_))
          rw [norm_mul, norm_fockMinkowskiPhase, one_mul])
          (integrable_sectorZero_mul_of_integrable hh_int)]
    have h_sub : (fun z : FockOmega ν =>
        fockMinkowskiPhase (t • a) (fockTotalMomentum m z) * h z -
          (if z.1 = 0 then (1 : ℂ) else 0) * h z) = F_t t := by
      ext z
      dsimp [F_t]
      ring
    rw [h_sub]
    have h_int_sum := hF_int t
    unfold fockMeasure at h_int_sum ⊢
    rw [integral_sum_measure h_int_sum]
    refine tsum_congr (fun r => ?_)
    have hr_int : Integrable (F_t t) ((fockSectorMeasure ν r).map (Sigma.mk r)) :=
      h_int_sum.mono_measure
        (Measure.le_sum (fun k => (fockSectorMeasure ν k).map (Sigma.mk k)) r)
    exact integral_map (measurable_fockSigmaMk ν r).aemeasurable hr_int.1
  rw [funext h_diff_eq]
  let B_sec : ℕ → ℝ := fun r =>
    ∫ z : FockOmega ν, 2 * ‖h z‖ ∂((fockSectorMeasure ν r).map (Sigma.mk r))
  have hB_summable : Summable B_sec := by
    have hh2 : Integrable (fun z : FockOmega ν => 2 * ‖h z‖) (fockMeasure ν) :=
      hh_int.norm.const_mul 2
    unfold fockMeasure at hh2
    exact (hasSum_integral_measure hh2).summable
  have hB_eq : ∀ r : ℕ, B_sec r =
      ∫ w : FockSectorDom ν r, 2 * ‖h ⟨r, w⟩‖ ∂(fockSectorMeasure ν r) := by
    intro r
    have hr_int : Integrable (fun z : FockOmega ν => 2 * ‖h z‖)
        ((fockSectorMeasure ν r).map (Sigma.mk r)) :=
      (hh_int.norm.const_mul 2).mono_measure
        (Measure.le_sum (fun k => (fockSectorMeasure ν k).map (Sigma.mk k)) r)
    exact integral_map (measurable_fockSigmaMk ν r).aemeasurable hr_int.1
  have h0_tsum : (0 : ℂ) = ∑' _ : ℕ, (0 : ℂ) := tsum_zero.symm
  rw [h0_tsum]
  refine tendsto_tsum_of_dominated_convergence hB_summable (fun r => ?_)
    (Filter.Eventually.of_forall (fun t r => ?_))
  · cases r with
    | zero =>
      have h0 : (fun t : ℝ =>
          ∫ w : FockSectorDom ν 0, F_t t ⟨0, w⟩ ∂(fockSectorMeasure ν 0)) = fun _ => 0 := by
        ext t
        have hw0 : (fun w : FockSectorDom ν 0 => F_t t ⟨0, w⟩) = fun _ => 0 := by
          ext w
          simp [F_t, fockMinkowskiPhase, minkowskiInner_explicit]
        rw [hw0, integral_zero]
      rw [h0]
      exact tendsto_const_nhds
    | succ r' =>
      have hh_sec : Integrable (fun w : FockSectorDom ν (r' + 1) => h ⟨r' + 1, w⟩)
          (fockSectorMeasure ν (r' + 1)) := by
        have hm_map : Integrable h ((fockSectorMeasure ν (r' + 1)).map (Sigma.mk (r' + 1))) :=
          hh_int.mono_measure
            (Measure.le_sum (fun k => (fockSectorMeasure ν k).map (Sigma.mk k)) (r' + 1))
        exact (integrable_map_measure hm_map.1
          (measurable_fockSigmaMk ν (r' + 1)).aemeasurable).mp hm_map
      have hF_sec : ∀ t : ℝ, Integrable (fun w : FockSectorDom ν (r' + 1) => F_t t ⟨r' + 1, w⟩)
          (fockSectorMeasure ν (r' + 1)) := by
        intro t
        have hm_map : Integrable (F_t t)
            ((fockSectorMeasure ν (r' + 1)).map (Sigma.mk (r' + 1))) :=
          (hF_int t).mono_measure
            (Measure.le_sum (fun k => (fockSectorMeasure ν k).map (Sigma.mk k)) (r' + 1))
        exact (integrable_map_measure hm_map.1
          (measurable_fockSigmaMk ν (r' + 1)).aemeasurable).mp hm_map
      have h_fub_s : ∀ t : ℝ,
          (∫ w : FockSectorDom ν (r' + 1), F_t t ⟨r' + 1, w⟩
            ∂(fockSectorMeasure ν (r' + 1))) =
          ∑ s : Fin (r' + 1) → Fin ν,
            ∫ k : Fin (r' + 1) → Fin 3 → ℝ, F_t t ⟨r' + 1, (k, s)⟩ := by
        intro t
        have hf := hF_sec t
        unfold fockSectorMeasure at hf ⊢
        rw [integral_prod_symm _ hf, integral_fintype_count]
      rw [funext h_fub_s]
      have hh_s_ae : ∀ᵐ s : Fin (r' + 1) → Fin ν ∂Measure.count,
          Integrable (fun k : Fin (r' + 1) → Fin 3 → ℝ => h ⟨r' + 1, (k, s)⟩) volume := by
        unfold fockSectorMeasure at hh_sec
        exact ((integrable_prod_iff' hh_sec.1).mp hh_sec).1
      have hh_s : ∀ s : Fin (r' + 1) → Fin ν,
          Integrable (fun k : Fin (r' + 1) → Fin 3 → ℝ => h ⟨r' + 1, (k, s)⟩) volume := by
        rwa [Measure.ae_count_iff] at hh_s_ae
      have h0_sum : (0 : ℂ) = ∑ _ : Fin (r' + 1) → Fin ν, (0 : ℂ) :=
        Finset.sum_const_zero.symm
      rw [h0_sum]
      refine tendsto_finsetSum (Finset.univ : Finset (Fin (r' + 1) → Fin ν)) (fun s _ => ?_)
      let mp := (volume_preserving_piFinSuccAbove
        (fun _ : Fin (r' + 1) => Fin 3 → ℝ) 0).symm
      let e := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (r' + 1) => Fin 3 → ℝ) 0).symm
      have h_hs_prod : Integrable
          (fun qk : (Fin 3 → ℝ) × (Fin r' → Fin 3 → ℝ) => h ⟨r' + 1, (e qk, s)⟩)
          (volume.prod volume) :=
        (mp.integrable_comp_emb e.measurableEmbedding).mpr (hh_s s)
      have h_Fs_prod : ∀ t : ℝ, Integrable
          (fun qk : (Fin 3 → ℝ) × (Fin r' → Fin 3 → ℝ) => F_t t ⟨r' + 1, (e qk, s)⟩)
          (volume.prod volume) := by
        intro t
        have hFs_ae : ∀ᵐ s' : Fin (r' + 1) → Fin ν ∂Measure.count,
            Integrable (fun k : Fin (r' + 1) → Fin 3 → ℝ =>
              F_t t ⟨r' + 1, (k, s')⟩) volume := by
          have hf := hF_sec t
          unfold fockSectorMeasure at hf
          exact ((integrable_prod_iff' hf.1).mp hf).1
        rw [Measure.ae_count_iff] at hFs_ae
        exact (mp.integrable_comp_emb e.measurableEmbedding).mpr (hFs_ae s)
      have h_split_k : ∀ t : ℝ,
          (∫ k : Fin (r' + 1) → Fin 3 → ℝ, F_t t ⟨r' + 1, (k, s)⟩) =
          ∫ k' : Fin r' → Fin 3 → ℝ,
            (∫ q : Fin 3 → ℝ, F_t t ⟨r' + 1, (e (q, k'), s)⟩) := by
        intro t
        rw [← mp.integral_comp']
        exact integral_prod_symm _ (h_Fs_prod t)
      rw [funext h_split_k]
      have h_dom_k' : Integrable
          (fun k' : Fin r' → Fin 3 → ℝ => ∫ q : Fin 3 → ℝ, ‖h ⟨r' + 1, (e (q, k'), s)⟩‖)
          volume :=
        h_hs_prod.norm.integral_prod_right
      have h_ae_k' : ∀ᵐ k' : Fin r' → Fin 3 → ℝ ∂volume,
          Integrable (fun q : Fin 3 → ℝ => h ⟨r' + 1, (e (q, k'), s)⟩) volume :=
        ((integrable_prod_iff' h_hs_prod.1).mp h_hs_prod).1
      have h0_k' : (0 : ℂ) = ∫ _ : Fin r' → Fin 3 → ℝ, (0 : ℂ) := by simp
      rw [h0_k']
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun k' => ∫ q : Fin 3 → ℝ, ‖h ⟨r' + 1, (e (q, k'), s)⟩‖) ?_ ?_ h_dom_k' ?_
      · exact Filter.Eventually.of_forall (fun t => (h_Fs_prod t).integral_prod_right.1)
      · refine Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun k' => ?_))
        refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
          (Filter.Eventually.of_forall (fun q => ?_))))
        dsimp [F_t]
        simp only [sub_zero, norm_mul, norm_fockMinkowskiPhase, one_mul]
      · filter_upwards [h_ae_k'] with k' hk'
        let P_rest : Fin 4 → ℝ := ∑ i : Fin r', massShellVec m (k' i)
        have h_fac : ∀ t : ℝ,
            (∫ q : Fin 3 → ℝ, F_t t ⟨r' + 1, (e (q, k'), s)⟩) =
            fockMinkowskiPhase (t • a) P_rest *
              ∫ q : Fin 3 → ℝ, h ⟨r' + 1, (e (q, k'), s)⟩ *
                Complex.exp (Complex.I * (t : ℂ) *
                  (minkowskiInner (massShellVec m q) a : ℂ)) := by
          intro t
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall (fun q => ?_))
          dsimp only [F_t]
          simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
          have he_cons : e (q, k') = Fin.cons q k' := by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp [e]
          have h_tot : fockTotalMomentum m ⟨r' + 1, (e (q, k'), s)⟩ =
              massShellVec m q + P_rest := by
            unfold fockTotalMomentum
            dsimp only
            rw [he_cons, Fin.sum_univ_succ]
            simp [P_rest]
          have h_ph_mul : fockMinkowskiPhase (t • a) (massShellVec m q + P_rest) =
              fockMinkowskiPhase (t • a) P_rest *
                Complex.exp (Complex.I * (t : ℂ) *
                  (minkowskiInner (massShellVec m q) a : ℂ)) := by
            unfold fockMinkowskiPhase
            rw [← Complex.exp_add]
            congr 1
            have h_lin : minkowskiInner (massShellVec m q + P_rest) (t • a) =
                minkowskiInner P_rest (t • a) +
                  t * minkowskiInner (massShellVec m q) a := by
              simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            rw [h_lin]
            push_cast
            ring
          rw [h_tot, h_ph_mul]
          ring
        rw [funext h_fac]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h_osc := (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_massShell_oscillatory hm ha hk'))
        refine h_osc.congr (fun t => ?_)
        rw [norm_mul, norm_fockMinkowskiPhase, one_mul]
  · rw [hB_eq r]
    have h_dom_sec : Integrable (fun w : FockSectorDom ν r => 2 * ‖h ⟨r, w⟩‖)
        (fockSectorMeasure ν r) := by
      have hm_map : Integrable (fun z : FockOmega ν => 2 * ‖h z‖)
          ((fockSectorMeasure ν r).map (Sigma.mk r)) :=
        (hh_int.norm.const_mul 2).mono_measure
          (Measure.le_sum (fun k => (fockSectorMeasure ν k).map (Sigma.mk k)) r)
      exact (integrable_map_measure hm_map.1
        (measurable_fockSigmaMk ν r).aemeasurable).mp hm_map
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        h_dom_sec (Filter.Eventually.of_forall (fun w => hF_le t ⟨r, w⟩)))

theorem wickMassShellWightmanClusterAlong {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (WData : WightmanPositiveData R_rep S)
    (hW : WData.W = wickMassShellW m η C hC)
    {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    WightmanClusterAlong WData a := by
  have htr : WightmanTranslationInvariant WData.W := by
    rw [hW]
    exact wightmanTranslationInvariant_of_tubeTranslationInvariant
      (wickMassShellTubeExtension m hm η C hC)
      (wickMassShellTubeTranslationInvariant hm η hC)
  have h_ker : ∀ A B : WightmanConfig ι,
      ⟪fockWightmanMap M_mode hC A, fockWightmanMap M_mode hC B⟫_ℂ =
        wightmanKernel S WData.W A B := by
    intro A B
    rw [hW]
    exact inner_fockWightmanMap_eq_wightmanKernel M_mode hC hC_herm A B
  let ι_W := wavepacketWightmanLinearIsometry WData (fockWightmanMap M_mode hC) h_ker
  have hvac : ι_W (wightmanVacuum WData) = fockVacuum M_mode.ν :=
    (wavepacketWightmanLinearIsometry_wightmanVacuum WData
      (fockWightmanMap M_mode hC) h_ker).trans
      (fockWightmanMap_wightmanVacuumConfig M_mode hC)
  exact wightmanClusterAlong_of_linearIsometry WData htr ι_W hvac
    (fockMinkowskiTranslate m)
    (wavepacketWightmanLinearIsometry_intertwines_translate WData htr
      (fockWightmanMap M_mode hC) h_ker (fockMinkowskiTranslate m)
      (fockWightmanMap_wightmanConfigTranslate M_mode hC))
    (tendsto_inner_fockMinkowskiTranslate_atTop hm ha)

theorem wickMassShellWightmanVacuumUnique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (WData : WightmanPositiveData R_rep S)
    (hW : WData.W = wickMassShellW m η C hC)
    (htrans : WightmanTranslationInvariant WData.W) :
    WightmanVacuumUnique WData htrans := by
  have ha : euclidTimeVec 1 ≠ 0 := by
    intro h0
    have h1 : euclidTimeVec 1 0 = (0 : Fin 4 → ℝ) 0 := congrArg (fun v => v 0) h0
    norm_num [euclidTimeVec] at h1
  exact wightmanVacuumUnique_of_clusterAlong WData htrans
    (wickMassShellWightmanClusterAlong hm M_mode hC hC_herm WData hW ha)

theorem wickMassShellWightmanVacuumNormalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    WightmanVacuumNormalized S (wickMassShellW m η C hC) := by
  let WData := wightmanPositiveDataOfPositivity S (wickMassShellW m η C hC)
    (wickMassShellPositivity M_mode hC hC_herm)
  have h_ker : ∀ A B : WightmanConfig ι,
      ⟪fockWightmanMap M_mode hC A, fockWightmanMap M_mode hC B⟫_ℂ =
        wightmanKernel S WData.W A B :=
    inner_fockWightmanMap_eq_wightmanKernel M_mode hC hC_herm
  let ι_W := wavepacketWightmanLinearIsometry WData (fockWightmanMap M_mode hC) h_ker
  have hvac : ι_W (wightmanVacuum WData) = fockVacuum M_mode.ν :=
    (wavepacketWightmanLinearIsometry_wightmanVacuum WData
      (fockWightmanMap M_mode hC) h_ker).trans
      (fockWightmanMap_wightmanVacuumConfig M_mode hC)
  exact wightmanVacuumNormalized_of_linearIsometry WData ι_W hvac (inner_fockVacuum_self M_mode.ν)

lemma ChordPairing.card_chord_eq {n : ℕ} (P : ChordPairing n) :
    Fintype.card P.Chord = n / 2 := by
  have h := P.two_mul_card_chord
  omega

noncomputable def toChordMom {n : ℕ} (P : ChordPairing n) :
    (Fin (n / 2) → Fin 3 → ℝ) ≃ᵐ (P.Chord → Fin 3 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : P.Chord => Fin 3 → ℝ)
    (Fintype.equivFinOfCardEq P.card_chord_eq).symm

lemma measurePreserving_toChordMom {n : ℕ} (P : ChordPairing n) :
    MeasurePreserving (toChordMom P) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : P.Chord => Fin 3 → ℝ)
    (Fintype.equivFinOfCardEq P.card_chord_eq).symm

instance instMeasChordPairing (n : ℕ) : MeasurableSpace (ChordPairing n) := ⊤

instance instMeasurableSingletonChordPairing (n : ℕ) :
    MeasurableSingletonClass (ChordPairing n) :=
  ⟨fun _ => trivial⟩

abbrev WickSpectralIndex (n : ℕ) : Type :=
  ChordPairing n × (Fin (n / 2) → Fin 3 → ℝ)

noncomputable def wickSpectralMeasure (n : ℕ) : Measure (WickSpectralIndex n) :=
  Measure.count.prod volume

lemma measurable_wickSpectralIndex {n : ℕ} {β : Type*} [MeasurableSpace β]
    {Φ : ChordPairing n → (Fin (n / 2) → Fin 3 → ℝ) → β}
    (hΦ : ∀ P : ChordPairing n, Measurable (Φ P)) :
    Measurable (fun a : WickSpectralIndex n => Φ a.1 a.2) := by
  intro U hU
  have h_pre :
      (fun a : WickSpectralIndex n => Φ a.1 a.2) ⁻¹' U =
        ⋃ P : ChordPairing n, ({P} : Set (ChordPairing n)) ×ˢ (Φ P ⁻¹' U) := by
    ext ⟨P, q⟩
    simp
  rw [h_pre]
  exact MeasurableSet.iUnion (fun P => MeasurableSet.prod trivial (hΦ P hU))

lemma integrable_wickSpectralMeasure {n : ℕ}
    {Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ}
    (hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P))
    (hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume) :
    Integrable (fun a : WickSpectralIndex n => Φ a.1 (toChordMom a.1 a.2))
      (wickSpectralMeasure n) := by
  have h_meas := measurable_wickSpectralIndex
    (fun P => (hΦ_meas P).comp (toChordMom P).measurable)
  unfold wickSpectralMeasure
  refine (integrable_prod_iff h_meas.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall (fun P => ?_), Integrable.of_finite⟩
  exact ((measurePreserving_toChordMom P).integrable_comp_emb (g := Φ P)
    (toChordMom P).measurableEmbedding).mpr (hΦ_int P)

lemma integral_wickSpectralMeasure {n : ℕ}
    {Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ}
    (hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P))
    (hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume) :
    (∫ a : WickSpectralIndex n, Φ a.1 (toChordMom a.1 a.2) ∂(wickSpectralMeasure n)) =
      ∑ P : ChordPairing n, ∫ q : P.Chord → Fin 3 → ℝ, Φ P q := by
  have h_int := integrable_wickSpectralMeasure hΦ_meas hΦ_int
  unfold wickSpectralMeasure at h_int ⊢
  rw [integral_prod _ h_int, integral_fintype_count]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  exact (measurePreserving_toChordMom P).integral_comp' (Φ P)

theorem integrable_wickChordWeight_mul_vladimirov_kernel {κ : Type*} {n : ℕ} {m : ℝ}
    (hm : 0 < m) {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (P : ChordPairing n) (α : Fin n → κ)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    Integrable (fun q : P.Chord → Fin 3 → ℝ =>
      wickChordWeight m C P α q * vladimirov_kernel n z (P.momentum m q)) volume := by
  have h_prod : Integrable
      (fun q : P.Chord → Fin 3 → ℝ =>
        ∏ c : P.Chord,
          (massShellWeight m C ![α c.1, α (P.mate c.1)] (q c) *
            vladimirov_kernel 2 ![z c.1, z (P.mate c.1)]
              (twoPointMomentum (massShellVec m (q c)))))
      volume :=
    Integrable.fintype_prod
      (f := fun c : P.Chord => fun p : Fin 3 → ℝ =>
        massShellWeight m C ![α c.1, α (P.mate c.1)] p *
          vladimirov_kernel 2 ![z c.1, z (P.mate c.1)]
            (twoPointMomentum (massShellVec m p)))
      (fun c => integrable_massShellWeight_mul_kernel hm hC
        ![α c.1, α (P.mate c.1)] (pair_mem_forward_tube_two hz c.2))
  refine h_prod.congr (Filter.Eventually.of_forall (fun q => ?_))
  dsimp only [wickChordWeight]
  rw [Finset.prod_mul_distrib, ← P.vladimirov_kernel_momentum m z q]

noncomputable def wickTemperedSpectralMeasureFamily {ι : Type*} (m : ℝ) (hm : 0 < m)
    (η : ℂ) (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) :
    TemperedForwardConeSpectralMeasureFamily ι where
  A n := WickSpectralIndex n
  instMeas _ := inferInstance
  μ n := wickSpectralMeasure n
  instSFinite n := by
    unfold wickSpectralMeasure
    infer_instance
  ρ n α a := η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)
  p _ _ a := a.1.momentum m (toChordMom a.1 a.2)
  measurable_p n _ :=
    measurable_wickSpectralIndex (fun P => (P.measurable_momentum m).comp (toChordMom P).measurable)
  mem_forwardCone _ _ a :=
    a.1.momentum_mem_forwardConeSpectralRegion hm (toChordMom a.1 a.2)
  integrable_ρ_mul_schwartz n α g := by
    let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
      fun P q => η ^ P.cross * (wickChordWeight m C P α q *
        g (momentumToEuclidCLMN n (P.momentum m q)))
    have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
      fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
        ((g.continuous.comp (momentumToEuclidCLMN n).continuous).measurable.comp
          (P.measurable_momentum m)))
    have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
      fun P => (integrable_wickChordWeight_mul_schwartz hC P α g).const_mul (η ^ P.cross)
    refine (integrable_wickSpectralMeasure hΦ_meas hΦ_int).congr
      (Filter.Eventually.of_forall (fun a => ?_))
    dsimp [Φ]
    ring
  schwartz_seminorm_bound n α := by
    let s : Finset (ℕ × ℕ) := Finset.Iic (4 * (n / 2), 0)
    let B_fn : ChordPairing n → ℝ :=
      fun P => Classical.choose (exists_norm_wickChordWeight_le hC P α)
    have hB_fn : ∀ P : ChordPairing n,
        0 ≤ B_fn P ∧ ∀ q : P.Chord → Fin 3 → ℝ, ‖wickChordWeight m C P α q‖ ≤ B_fn P :=
      fun P => Classical.choose_spec (exists_norm_wickChordWeight_le hC P α)
    let I_fn : ChordPairing n → ℝ :=
      fun P => ∫ q : P.Chord → Fin 3 → ℝ, ∏ c : P.Chord, ((1 + ‖q c‖) ^ 4)⁻¹
    have hI_nn : ∀ P : ChordPairing n, 0 ≤ I_fn P :=
      fun P => integral_nonneg (fun _ => Finset.prod_nonneg (fun _ _ => by positivity))
    let C_fn : ChordPairing n → ℝ :=
      fun P => ‖η ^ P.cross‖ * (B_fn P * (4 * Real.pi) ^ (4 * (n / 2)) * I_fn P)
    have hC_nn : ∀ P : ChordPairing n, 0 ≤ C_fn P := fun P => by
      have hB := (hB_fn P).1
      have hI := hI_nn P
      positivity
    refine ⟨s, ∑ P : ChordPairing n, C_fn P, Finset.sum_nonneg (fun P _ => hC_nn P), fun g => ?_⟩
    let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
      fun P q => η ^ P.cross * (wickChordWeight m C P α q *
        g (momentumToEuclidCLMN n (P.momentum m q)))
    have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
      fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
        ((g.continuous.comp (momentumToEuclidCLMN n).continuous).measurable.comp
          (P.measurable_momentum m)))
    have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
      fun P => (integrable_wickChordWeight_mul_schwartz hC P α g).const_mul (η ^ P.cross)
    have h_eq :
        (∫ a : WickSpectralIndex n,
          (η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)) *
            g (momentumToEuclidCLMN n (a.1.momentum m (toChordMom a.1 a.2)))
          ∂(wickSpectralMeasure n)) =
        ∑ P : ChordPairing n, η ^ P.cross *
          ∫ q : P.Chord → Fin 3 → ℝ,
            wickChordWeight m C P α q * g (momentumToEuclidCLMN n (P.momentum m q)) := by
      have h_congr :
          (fun a : WickSpectralIndex n =>
            (η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)) *
              g (momentumToEuclidCLMN n (a.1.momentum m (toChordMom a.1 a.2)))) =
          fun a => Φ a.1 (toChordMom a.1 a.2) := by
        ext a
        dsimp [Φ]
        ring
      rw [h_congr, integral_wickSpectralMeasure hΦ_meas hΦ_int]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      exact integral_const_mul (η ^ P.cross) _
    rw [h_eq]
    let S_val : ℝ := s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) g
    calc ‖∑ P : ChordPairing n, η ^ P.cross *
            ∫ q : P.Chord → Fin 3 → ℝ,
              wickChordWeight m C P α q * g (momentumToEuclidCLMN n (P.momentum m q))‖
        ≤ ∑ P : ChordPairing n, ‖η ^ P.cross *
            ∫ q : P.Chord → Fin 3 → ℝ,
              wickChordWeight m C P α q * g (momentumToEuclidCLMN n (P.momentum m q))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ P : ChordPairing n, C_fn P * S_val := by
          refine Finset.sum_le_sum (fun P _ => ?_)
          rw [norm_mul]
          dsimp [C_fn]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h_each :
              ‖∫ q : P.Chord → Fin 3 → ℝ,
                  wickChordWeight m C P α q * g (momentumToEuclidCLMN n (P.momentum m q))‖ ≤
                (B_fn P * ((4 * Real.pi) ^ (4 * (n / 2)) * S_val)) * I_fn P := by
            calc ‖∫ q : P.Chord → Fin 3 → ℝ,
                    wickChordWeight m C P α q * g (momentumToEuclidCLMN n (P.momentum m q))‖
                ≤ ∫ q : P.Chord → Fin 3 → ℝ,
                    ‖wickChordWeight m C P α q * g (momentumToEuclidCLMN n (P.momentum m q))‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ q : P.Chord → Fin 3 → ℝ,
                    (B_fn P * ((4 * Real.pi) ^ (4 * (n / 2)) * S_val)) *
                      ∏ c : P.Chord, ((1 + ‖q c‖) ^ 4)⁻¹ := by
                  refine integral_mono_of_nonneg
                    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
                    ((integrable_chordDecay P).const_mul _)
                    (Filter.Eventually.of_forall (fun q => ?_))
                  dsimp only
                  rw [norm_mul]
                  have h_sch := P.norm_schwartz_momentumToEuclid_chord_le m g q
                  rw [P.card_chord_eq] at h_sch
                  calc ‖wickChordWeight m C P α q‖ *
                        ‖g (momentumToEuclidCLMN n (P.momentum m q))‖
                      ≤ B_fn P * (((4 * Real.pi) ^ (4 * (n / 2)) * S_val) *
                          ∏ c : P.Chord, ((1 + ‖q c‖) ^ 4)⁻¹) :=
                        mul_le_mul ((hB_fn P).2 q) h_sch (norm_nonneg _) (hB_fn P).1
                    _ = (B_fn P * ((4 * Real.pi) ^ (4 * (n / 2)) * S_val)) *
                          ∏ c : P.Chord, ((1 + ‖q c‖) ^ 4)⁻¹ := by ring
              _ = (B_fn P * ((4 * Real.pi) ^ (4 * (n / 2)) * S_val)) * I_fn P :=
                  integral_const_mul _ _
          exact h_each.trans_eq (by ring)
      _ = (∑ P : ChordPairing n, C_fn P) * S_val := (Finset.sum_mul _ _ _).symm
  analyticOn_H_raw n α := by
    refine (analyticOn_wickMassShellH hm η hC n α).congr (fun z hz => ?_)
    let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
      fun P q => η ^ P.cross * (wickChordWeight m C P α q *
        vladimirov_kernel n z (P.momentum m q))
    have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
      fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
        ((vladimirov_kernel_contDiff n z).continuous.measurable.comp
          (P.measurable_momentum m)))
    have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
      fun P => (integrable_wickChordWeight_mul_vladimirov_kernel hm hC P α hz).const_mul
        (η ^ P.cross)
    have h_congr :
        (fun a : WickSpectralIndex n =>
          (η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)) *
            vladimirov_kernel n z (a.1.momentum m (toChordMom a.1 a.2))) =
        fun a => Φ a.1 (toChordMom a.1 a.2) := by
      ext a
      dsimp [Φ]
      ring
    rw [h_congr, integral_wickSpectralMeasure hΦ_meas hΦ_int, wickMassShellH_eq_sum_integral]
    exact Finset.sum_congr rfl (fun P _ => integral_const_mul (η ^ P.cross) _)
  tendsto_boundary n α f _v hv := by
    have h_rhs :
        (∫ a : WickSpectralIndex n,
          (η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)) *
            minkowskiFourier f (a.1.momentum m (toChordMom a.1 a.2))
          ∂(wickSpectralMeasure n)) =
        wickMassShellW m η C hC n α f := by
      let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
        fun P q => η ^ P.cross * (wickChordWeight m C P α q *
          minkowskiFourier f (P.momentum m q))
      have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
        fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
          ((continuous_minkowskiFourier n f).measurable.comp (P.measurable_momentum m)))
      have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
        fun P => (integrable_wickChordWeight_mul_minkowskiFourier hC P α f).const_mul
          (η ^ P.cross)
      have h_congr :
          (fun a : WickSpectralIndex n =>
            (η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)) *
              minkowskiFourier f (a.1.momentum m (toChordMom a.1 a.2))) =
          fun a => Φ a.1 (toChordMom a.1 a.2) := by
        ext a
        dsimp [Φ]
        ring
      rw [h_congr, integral_wickSpectralMeasure hΦ_meas hΦ_int, wickMassShellW_apply]
      exact Finset.sum_congr rfl (fun P _ => integral_const_mul (η ^ P.cross) _)
    rw [h_rhs]
    refine (tendsto_wickMassShellH_boundary hm η hC n α f hv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => congrArg (· * f x) ?_))
    have hz : tubeBoundaryLine n x _v t ∈ forward_tube_n n :=
      line_mem_forward_tube n x _v hv t ht
    let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
      fun P q => η ^ P.cross * (wickChordWeight m C P α q *
        vladimirov_kernel n (tubeBoundaryLine n x _v t) (P.momentum m q))
    have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
      fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
        ((vladimirov_kernel_contDiff n (tubeBoundaryLine n x _v t)).continuous.measurable.comp
          (P.measurable_momentum m)))
    have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
      fun P => (integrable_wickChordWeight_mul_vladimirov_kernel hm hC P α hz).const_mul
        (η ^ P.cross)
    have h_congr :
        (fun a : WickSpectralIndex n =>
          (η ^ a.1.cross * wickChordWeight m C a.1 α (toChordMom a.1 a.2)) *
            vladimirov_kernel n (tubeBoundaryLine n x _v t)
              (a.1.momentum m (toChordMom a.1 a.2))) =
        fun a => Φ a.1 (toChordMom a.1 a.2) := by
      ext a
      dsimp [Φ]
      ring
    rw [h_congr, integral_wickSpectralMeasure hΦ_meas hΦ_int, wickMassShellH_eq_sum_integral]
    exact (Finset.sum_congr rfl (fun P _ => integral_const_mul (η ^ P.cross) _)).symm

@[simp]
theorem wickTemperedSpectralMeasureFamily_toWightmanFamily {ι : Type*}
    (m : ℝ) (hm : 0 < m) (η : ℂ) (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ)
    (hC : MassShellCoeffData m C) :
    (wickTemperedSpectralMeasureFamily m hm η C hC).toWightmanFamily =
      wickMassShellW m η C hC := by
  ext n α f
  rw [TemperedForwardConeSpectralMeasureFamily.toWightmanFamily_apply, wickMassShellW_apply]
  let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
    fun P q => η ^ P.cross * (wickChordWeight m C P α q * minkowskiFourier f (P.momentum m q))
  have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
    fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
      ((continuous_minkowskiFourier n f).measurable.comp (P.measurable_momentum m)))
  have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
    fun P => (integrable_wickChordWeight_mul_minkowskiFourier hC P α f).const_mul (η ^ P.cross)
  have h_congr :
      (fun a : (wickTemperedSpectralMeasureFamily m hm η C hC).A n =>
        (wickTemperedSpectralMeasureFamily m hm η C hC).ρ n α a *
          minkowskiFourier f ((wickTemperedSpectralMeasureFamily m hm η C hC).p n α a)) =
      fun a => Φ a.1 (toChordMom a.1 a.2) := by
    ext a
    dsimp [wickTemperedSpectralMeasureFamily, Φ]
    ring
  rw [h_congr]
  change (∫ a : WickSpectralIndex n, Φ a.1 (toChordMom a.1 a.2) ∂(wickSpectralMeasure n)) = _
  rw [integral_wickSpectralMeasure hΦ_meas hΦ_int]
  exact Finset.sum_congr rfl (fun P _ => integral_const_mul (η ^ P.cross) _)

theorem wickTemperedSpectralMeasureFamily_H {ι : Type*}
    (m : ℝ) (hm : 0 < m) (η : ℂ) (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ)
    (hC : MassShellCoeffData m C) (n : ℕ) (α : Fin n → ι)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    (wickTemperedSpectralMeasureFamily m hm η C hC).H n α z =
      wickMassShellH m η C n α z := by
  unfold TemperedForwardConeSpectralMeasureFamily.H
  let Φ : ∀ P : ChordPairing n, (P.Chord → Fin 3 → ℝ) → ℂ :=
    fun P q => η ^ P.cross * (wickChordWeight m C P α q *
      vladimirov_kernel n z (P.momentum m q))
  have hΦ_meas : ∀ P : ChordPairing n, Measurable (Φ P) :=
    fun P => measurable_const.mul ((measurable_wickChordWeight hC P α).mul
      ((vladimirov_kernel_contDiff n z).continuous.measurable.comp
        (P.measurable_momentum m)))
  have hΦ_int : ∀ P : ChordPairing n, Integrable (Φ P) volume :=
    fun P => (integrable_wickChordWeight_mul_vladimirov_kernel hm hC P α hz).const_mul
      (η ^ P.cross)
  have h_congr :
      (fun a : (wickTemperedSpectralMeasureFamily m hm η C hC).A n =>
        (wickTemperedSpectralMeasureFamily m hm η C hC).ρ n α a *
          vladimirov_kernel n z ((wickTemperedSpectralMeasureFamily m hm η C hC).p n α a)) =
      fun a => Φ a.1 (toChordMom a.1 a.2) := by
    ext a
    dsimp [wickTemperedSpectralMeasureFamily, Φ]
    ring
  rw [h_congr]
  change (∫ a : WickSpectralIndex n, Φ a.1 (toChordMom a.1 a.2) ∂(wickSpectralMeasure n)) = _
  rw [integral_wickSpectralMeasure hΦ_meas hΦ_int, wickMassShellH_eq_sum_integral]
  exact Finset.sum_congr rfl (fun P _ => integral_const_mul (η ^ P.cross) _)

theorem wickTemperedSpectralMeasureFamily_toSchwingerFamily {ι : Type*}
    (m : ℝ) (hm : 0 < m) (η : ℂ) (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ)
    (hC : MassShellCoeffData m C) (n : ℕ) (α : Fin n → ι)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    (wickTemperedSpectralMeasureFamily m hm η C hC).toSchwingerFamily n α x =
      wickMassShellS m hm η C hC n α x :=
  wickTemperedSpectralMeasureFamily_H m hm η C hC n α (wickEmbedN_mem_forward_tube_n n hx)

theorem wickTemperedSpectralMeasureFamily_tubeCovariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q) :
    TubeCovariant R (wickTemperedSpectralMeasureFamily m hm η C hC).toTubeExtension := by
  intro n A z hz hAz α
  rw [TemperedForwardConeSpectralMeasureFamily.toTubeExtension_H,
      wickTemperedSpectralMeasureFamily_H m hm η C hC n α hAz]
  have h_cov := wickMassShellTubeCovariant R hm η hC hC_cov n A z hz hAz α
  rw [wickMassShellTubeExtension_H] at h_cov
  rw [h_cov]
  refine Finset.sum_congr rfl (fun β _ => congrArg (_ * ·) ?_)
  rw [TemperedForwardConeSpectralMeasureFamily.toTubeExtension_H,
      wickTemperedSpectralMeasureFamily_H m hm η C hC n β hz]

theorem wickTemperedSpectralMeasureFamily_tubePCT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η = 1 ∨ η = -1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    TubePCT η R (wickTemperedSpectralMeasureFamily m hm η C hC).toTubeExtension := by
  intro n α z hz
  rw [TemperedForwardConeSpectralMeasureFamily.toTubeExtension_H,
      wickTemperedSpectralMeasureFamily_H m hm η C hC n α (neg_rev_mem_forward_tube_n n z hz)]
  have h_pct := wickMassShellTubePCT R hm hη hC hC_pct n α z hz
  rw [wickMassShellTubeExtension_H] at h_pct
  rw [h_pct]
  congr 1
  refine Finset.sum_congr rfl (fun β _ => congrArg (_ * ·) ?_)
  rw [TemperedForwardConeSpectralMeasureFamily.toTubeExtension_H,
      wickTemperedSpectralMeasureFamily_H m hm η C hC n (β ∘ Fin.rev) hz]

noncomputable def freeKGTemperedSpectralMeasureFamily {m : ℝ} (hm : 0 < m) :
    TemperedForwardConeSpectralMeasureFamily Unit :=
  wickTemperedSpectralMeasureFamily m hm 1 massiveKGCoeff (massiveKGCoeff_data hm)

noncomputable def freeDiracTemperedSpectralMeasureFamily {m : ℝ} (hm : 0 < m) :
    TemperedForwardConeSpectralMeasureFamily (Fin 2 ⊕ Fin 2) :=
  wickTemperedSpectralMeasureFamily m hm (-1) (diracMassShellCoeff m)
    (diracMassShellCoeff_data hm)

theorem vacFullEuclidOSAxioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    FullEuclidOSAxioms R S η vacS where
  os0_smooth n _ := by
    cases n with
    | zero => exact contDiffOn_const
    | succ _ => exact contDiffOn_const
  os1_translation n _ _ _ _ := by
    cases n <;> rfl
  os1_rotation n _ _ α _ _ := by
    cases n with
    | zero =>
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      subst hα
      simp [vacS_zero]
    | succ _ =>
      simp [vacS_succ]
  os2_hermiticity := (vacOSAxioms R S η).os2_hermiticity
  os2_positivity := vacOSReflectionPositive S
  os3_permutation n π _ _ _ := by
    cases n with
    | zero =>
      have h0 : permInversions π = 0 := by
        unfold permInversions
        simp
      rw [h0, pow_zero, one_mul]
      rfl
    | succ _ =>
      simp [vacS_succ]

def vacForwardConeSpectralFamily (ι : Type*) : ForwardConeSpectralFamily ι where
  m
    | 0 => 1
    | _ + 1 => 0
  c
    | 0, _, _ => 1
    | _ + 1, _, k => Fin.elim0 k
  p
    | 0, _, _ => 0
    | _ + 1, _, k => Fin.elim0 k
  mem_forwardCone
    | 0, _, _ => zero_mem_forwardConeSpectralRegion 0
    | _ + 1, _, k => Fin.elim0 k

@[simp]
lemma vacForwardConeSpectralFamily_H (ι : Type*) :
    (vacForwardConeSpectralFamily ι).H = vacH := by
  ext n α z
  cases n with
  | zero =>
    change ∑ _k : Fin 1, (1 : ℂ) * vladimirov_kernel 0 z 0 = 1
    rw [Fin.sum_univ_one, vladimirov_kernel_zero_p_n, one_mul]
  | succ _ =>
    change ∑ k : Fin 0, _ = 0
    simp

@[simp]
lemma vacForwardConeSpectralFamily_toWightmanFamily (ι : Type*) :
    (vacForwardConeSpectralFamily ι).toWightmanFamily = vacW := by
  ext n α f
  rw [ForwardConeSpectralFamily.toWightmanFamily_apply]
  cases n with
  | zero =>
    change ∑ _k : Fin 1, (1 : ℂ) * minkowskiFourier f 0 = f 0
    rw [Fin.sum_univ_one, one_mul, minkowskiFourier_fin0]
  | succ _ =>
    change ∑ k : Fin 0, _ = 0
    simp

@[simp]
lemma vacForwardConeSpectralFamily_toSchwingerFamily (ι : Type*) :
    (vacForwardConeSpectralFamily ι).toSchwingerFamily = vacS := by
  ext n α x
  rw [ForwardConeSpectralFamily.toSchwingerFamily_apply, vacForwardConeSpectralFamily_H]
  cases n <;> rfl

noncomputable def vacOSReconstructionData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    OSReconstructionData (vacOSAxioms R S η) (vacOSTimeCluster R S) where
  m_spec := 1
  spec := vacSpectralDecomposition R S
  F := vacForwardConeSpectralFamily ι
  schwinger_eq n α x _ := by rw [vacForwardConeSpectralFamily_toSchwingerFamily]
  tube_covariant n A z hz hAz α := by
    change (vacForwardConeSpectralFamily ι).H n α (spinorPhi (A, sl2c_conj A) • z) =
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * (vacForwardConeSpectralFamily ι).H n β z
    simp_rw [vacForwardConeSpectralFamily_H]
    exact vacTubeCovariant R n A z hz hAz α
  tube_pct n α z hz := by
    change (vacForwardConeSpectralFamily ι).H n α (-(z ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) * ∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * (vacForwardConeSpectralFamily ι).H n (β ∘ Fin.rev) z
    simp_rw [vacForwardConeSpectralFamily_H]
    exact vacTubePCT R η n α z hz
  poincare := by
    rw [vacForwardConeSpectralFamily_toWightmanFamily]
    exact vacPoincareCovariant R
  weakLocality := by
    rw [vacForwardConeSpectralFamily_toWightmanFamily]
    exact vacWeakLocality η
  positivity := by
    rw [vacForwardConeSpectralFamily_toWightmanFamily]
    exact vacPositivity S

noncomputable def wickMassShellOSMeasureReconstructionData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R_rep.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hOS : OSAxioms R_rep S η (wickMassShellS m hm η C hC))
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    OSMeasureReconstructionData hOS hcluster where
  Ω_spec := FockOmega M_mode.ν
  instMeasSpec := inferInstance
  spec := wickMassShellOSContinuousSpectralData hm M_mode hC hC_herm
    hOS.toReflectionPositiveData (fun _ _ _ _ => rfl)
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
      hOS.os1_translation hcluster)
  F := wickTemperedSpectralMeasureFamily m hm η C hC
  schwinger_eq n α x hx :=
    (wickTemperedSpectralMeasureFamily_toSchwingerFamily m hm η C hC n α hx).symm
  tube_covariant := wickTemperedSpectralMeasureFamily_tubeCovariant R_rep hm η hC hC_cov
  tube_pct := wickTemperedSpectralMeasureFamily_tubePCT R_rep hm M_mode.hη hC hC_pct
  poincare := by
    rw [wickTemperedSpectralMeasureFamily_toWightmanFamily]
    exact wickMassShellPoincareCovariant R_rep hm η hC hC_cov
  weakLocality := by
    rw [wickTemperedSpectralMeasureFamily_toWightmanFamily]
    exact wickMassShellWeakLocality R_rep hm M_mode.hη hC hC_cov hC_pct
  positivity := by
    rw [wickTemperedSpectralMeasureFamily_toWightmanFamily]
    exact wickMassShellPositivity M_mode hC hC_herm

noncomputable def freeKGOSMeasureReconstructionData {m : ℝ} (hm : 0 < m) :
    OSMeasureReconstructionData (freeKGOSAxioms hm) (freeKGOSTimeCluster hm) :=
  wickMassShellOSMeasureReconstructionData hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])
    (freeKGOSAxioms hm) (freeKGOSTimeCluster hm)

noncomputable def freeDiracOSMeasureReconstructionData {m : ℝ} (hm : 0 < m) :
    OSMeasureReconstructionData (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm) :=
  wickMassShellOSMeasureReconstructionData hm (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)
    (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm)

noncomputable def freeKGForwardConeOSEuclideanTubeBridge {m : ℝ} (hm : 0 < m) :
    ForwardConeOSEuclideanTubeBridge trivialRep trivialStarStructure 1 (freeKGS m hm) :=
  (freeKGOSMeasureReconstructionData hm).toForwardConeOSEuclideanTubeBridge

noncomputable def freeKGForwardConeOSReconstructedWightman {m : ℝ} (hm : 0 < m) :
    ForwardConeOSReconstructedWightman trivialRep trivialStarStructure 1 (freeKGS m hm) :=
  (freeKGOSMeasureReconstructionData hm).toForwardConeOSReconstructedWightman

noncomputable def freeDiracForwardConeOSEuclideanTubeBridge {m : ℝ} (hm : 0 < m) :
    ForwardConeOSEuclideanTubeBridge diracRep diracStarStructure (-1) (freeDiracS m hm) :=
  (freeDiracOSMeasureReconstructionData hm).toForwardConeOSEuclideanTubeBridge

noncomputable def freeDiracForwardConeOSReconstructedWightman {m : ℝ} (hm : 0 < m) :
    ForwardConeOSReconstructedWightman diracRep diracStarStructure (-1) (freeDiracS m hm) :=
  (freeDiracOSMeasureReconstructionData hm).toForwardConeOSReconstructedWightman

noncomputable def wickMassShellWightmanAxioms
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) (S : StarStructure R_rep)
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R_rep.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    WightmanAxioms R_rep S η where
  WData := wightmanPositiveDataOfPositivity S (wickMassShellW m η C hC)
    (wickMassShellPositivity M_mode hC hC_herm)
  E := wickMassShellTubeExtension m hm η C hC
  positivity := wickMassShellPositivity M_mode hC hC_herm
  poincare := wickMassShellPoincareCovariant R_rep hm η hC hC_cov
  spectrum := wickMassShell_forwardConeSpectrumCondition hm η hC
  weakLocality := wickMassShellWeakLocality R_rep hm M_mode.hη hC hC_cov hC_pct
  tube_covariant := wickMassShellTubeCovariant R_rep hm η hC hC_cov
  tube_pct := wickMassShellTubePCT R_rep hm M_mode.hη hC hC_pct
  cyclic := wightmanVacuumCyclic _

noncomputable def wickMassShellWightmanAxiomsWithUniqueVacuum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) (S : StarStructure R_rep)
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R_rep.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    WightmanAxiomsWithUniqueVacuum R_rep S η where
  toWightmanAxioms :=
    wickMassShellWightmanAxioms R_rep S hm M_mode hC hC_cov hC_herm hC_pct
  vacuumNormalized := wickMassShellWightmanVacuumNormalized M_mode hC hC_herm
  cluster _ ha := wickMassShellWightmanClusterAlong hm M_mode hC hC_herm _ rfl ha
  vacuumUnique := wickMassShellWightmanVacuumUnique hm M_mode hC hC_herm _ rfl _

noncomputable def freeKGWightmanAxioms {m : ℝ} (hm : 0 < m) :
    WightmanAxioms trivialRep trivialStarStructure 1 :=
  wickMassShellWightmanAxioms trivialRep trivialStarStructure hm (kgModeData hm)
    (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

noncomputable def freeDiracWightmanAxioms {m : ℝ} (hm : 0 < m) :
    WightmanAxioms diracRep diracStarStructure (-1) :=
  wickMassShellWightmanAxioms diracRep diracStarStructure hm (diracModeData hm)
    (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)

noncomputable def freeKGWightmanAxiomsWithUniqueVacuum {m : ℝ} (hm : 0 < m) :
    WightmanAxiomsWithUniqueVacuum trivialRep trivialStarStructure 1 :=
  wickMassShellWightmanAxiomsWithUniqueVacuum trivialRep trivialStarStructure hm
    (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

noncomputable def freeDiracWightmanAxiomsWithUniqueVacuum {m : ℝ} (hm : 0 < m) :
    WightmanAxiomsWithUniqueVacuum diracRep diracStarStructure (-1) :=
  wickMassShellWightmanAxiomsWithUniqueVacuum diracRep diracStarStructure hm
    (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)

theorem freeKGClusterAlong {m : ℝ} (hm : 0 < m) {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    WightmanClusterAlong (freeKGWightmanAxioms hm).WData a :=
  (freeKGWightmanAxiomsWithUniqueVacuum hm).cluster a ha

theorem freeDiracClusterAlong {m : ℝ} (hm : 0 < m) {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    WightmanClusterAlong (freeDiracWightmanAxioms hm).WData a :=
  (freeDiracWightmanAxiomsWithUniqueVacuum hm).cluster a ha


end

end QFT
