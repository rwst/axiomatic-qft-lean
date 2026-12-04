import QFT.OS.Bridge
import QFT.FreeField.Fock
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Extend

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace FourierTransform
open scoped ContDiff
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix

namespace QFT

noncomputable section

def velocityVec (m : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (massShellEnergy m p)⁻¹ • p

@[simp]
lemma velocityVec_apply (m : ℝ) (p : Fin 3 → ℝ) (j : Fin 3) :
    velocityVec m p j = (massShellEnergy m p)⁻¹ * p j := rfl

lemma contDiff_massShellSpatialSq :
    ContDiff ℝ (⊤ : ℕ∞) massShellSpatialSq := by
  unfold massShellSpatialSq
  have hc : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (p j) ^ 2) :=
    fun j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff).pow 2
  exact ((hc 0).add (hc 1)).add (hc 2)

lemma contDiff_massShellEnergy {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ (⊤ : ℕ∞) (massShellEnergy m) := by
  unfold massShellEnergy
  refine ContDiff.sqrt (contDiff_const.add contDiff_massShellSpatialSq) fun p => ?_
  have hpos : 0 < m ^ 2 + massShellSpatialSq p :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (massShellSpatialSq_nonneg p)
  exact hpos.ne'

lemma contDiff_velocityVec {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ (⊤ : ℕ∞) (velocityVec m) := by
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (massShellEnergy m p)⁻¹) :=
    (contDiff_massShellEnergy hm).inv fun p => (massShellEnergy_pos hm p).ne'
  exact hinv.smul contDiff_id

lemma sum_sq_velocityVec_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (∑ j : Fin 3, (velocityVec m p j) ^ 2) =
      massShellSpatialSq p / (massShellEnergy m p) ^ 2 := by
  have he_ne : massShellEnergy m p ≠ 0 := (massShellEnergy_pos hm p).ne'
  rw [Fin.sum_univ_three]
  unfold massShellSpatialSq velocityVec
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [he_ne]

lemma one_sub_sum_sq_velocityVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    1 - (∑ j : Fin 3, (velocityVec m p j) ^ 2) = m ^ 2 / (massShellEnergy m p) ^ 2 := by
  have he_ne : massShellEnergy m p ≠ 0 := (massShellEnergy_pos hm p).ne'
  rw [sum_sq_velocityVec_eq hm p]
  have hsq := massShellEnergy_sq m p
  field_simp [he_ne]
  linarith

lemma sum_sq_velocityVec_lt_one {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ∑ j : Fin 3, (velocityVec m p j) ^ 2 < 1 := by
  have hdiff : 0 < 1 - ∑ j : Fin 3, (velocityVec m p j) ^ 2 := by
    rw [one_sub_sum_sq_velocityVec hm p]
    exact div_pos (sq_pos_of_pos hm) (sq_pos_of_pos (massShellEnergy_pos hm p))
  linarith

lemma abs_velocityVec_apply_lt_one {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (j : Fin 3) :
    |velocityVec m p j| < 1 := by
  have h_sq_le : (velocityVec m p j) ^ 2 ≤ ∑ k : Fin 3, (velocityVec m p k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (velocityVec m p k)) (Finset.mem_univ j)
  have h_sq_lt : (velocityVec m p j) ^ 2 < 1 := h_sq_le.trans_lt (sum_sq_velocityVec_lt_one hm p)
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

lemma norm_velocityVec_lt_one {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ‖velocityVec m p‖ < 1 := by
  have hnn : ‖velocityVec m p‖₊ < 1 := by
    rw [Pi.nnNorm_def, Finset.sup_lt_iff (by norm_num : (0 : NNReal) < 1)]
    intro j _
    exact_mod_cast abs_velocityVec_apply_lt_one hm p j
  exact_mod_cast hnn

lemma norm_velocityVec_le_one {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ‖velocityVec m p‖ ≤ 1 :=
  (norm_velocityVec_lt_one hm p).le

lemma velocityVec_injective {m : ℝ} (hm : 0 < m) :
    Function.Injective (velocityVec m) := by
  intro p q hpq
  have he_p : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have he_q : 0 < massShellEnergy m q := massShellEnergy_pos hm q
  have h_inv_sq : m ^ 2 / (massShellEnergy m p) ^ 2 = m ^ 2 / (massShellEnergy m q) ^ 2 := by
    rw [← one_sub_sum_sq_velocityVec hm p, ← one_sub_sum_sq_velocityVec hm q, hpq]
  have hm_sq_ne : m ^ 2 ≠ 0 := (sq_pos_of_pos hm).ne'
  have h_eq_sq : (massShellEnergy m p) ^ 2 = (massShellEnergy m q) ^ 2 := by
    have hinv : ((massShellEnergy m p) ^ 2)⁻¹ = ((massShellEnergy m q) ^ 2)⁻¹ := by
      simpa [div_eq_mul_inv, hm_sq_ne] using h_inv_sq
    exact inv_injective hinv
  have h_eq_e : massShellEnergy m p = massShellEnergy m q := by
    nlinarith [he_p, he_q]
  calc p = (massShellEnergy m p) • velocityVec m p := by
        dsimp [velocityVec]
        rw [smul_smul, mul_inv_cancel₀ he_p.ne', one_smul]
    _ = (massShellEnergy m q) • velocityVec m q := by rw [h_eq_e, hpq]
    _ = q := by
        dsimp [velocityVec]
        rw [smul_smul, mul_inv_cancel₀ he_q.ne', one_smul]

structure SmoothWavepacket where
  amp : (Fin 3 → ℝ) → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) amp
  compactSupport : HasCompactSupport amp

def velocitySupport (m : ℝ) (f : SmoothWavepacket) : Set (Fin 3 → ℝ) :=
  velocityVec m '' tsupport f.amp

lemma isCompact_velocitySupport {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) :
    IsCompact (velocitySupport m f) :=
  f.compactSupport.isCompact.image (contDiff_velocityVec hm).continuous

lemma exists_velocitySupport_norm_bound {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) :
    ∃ vmax : ℝ, 0 ≤ vmax ∧ vmax < 1 ∧ ∀ v ∈ velocitySupport m f, ‖v‖ ≤ vmax := by
  by_cases hne : (velocitySupport m f).Nonempty
  · obtain ⟨v₀, hv₀, hv₀_max⟩ :=
      (isCompact_velocitySupport hm f).exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨p₀, _, rfl⟩ := hv₀
    refine ⟨‖velocityVec m p₀‖, norm_nonneg _, norm_velocityVec_lt_one hm p₀, ?_⟩
    intro v hv
    exact hv₀_max hv
  · refine ⟨0, le_rfl, zero_lt_one, fun v hv => False.elim (hne ⟨v, hv⟩)⟩

def VelocityDisjoint (m : ℝ) (f₁ f₂ : SmoothWavepacket) : Prop :=
  Disjoint (velocitySupport m f₁) (velocitySupport m f₂)

lemma velocityDisjoint_iff_tsupport_disjoint {m : ℝ} (hm : 0 < m) (f₁ f₂ : SmoothWavepacket) :
    VelocityDisjoint m f₁ f₂ ↔ Disjoint (tsupport f₁.amp) (tsupport f₂.amp) :=
  Set.disjoint_image_iff (velocityVec_injective hm)

lemma exists_pos_sep_of_velocityDisjoint {m : ℝ} (hm : 0 < m)
    {f₁ f₂ : SmoothWavepacket} (hdisj : VelocityDisjoint m f₁ f₂) :
    ∃ d_sep : ℝ, 0 < d_sep ∧
      ∀ v₁ ∈ velocitySupport m f₁, ∀ v₂ ∈ velocitySupport m f₂, d_sep ≤ ‖v₁ - v₂‖ := by
  by_cases h1 : (velocitySupport m f₁).Nonempty
  · by_cases h2 : (velocitySupport m f₂).Nonempty
    · have hc_prod : IsCompact (velocitySupport m f₁ ×ˢ velocitySupport m f₂) :=
        (isCompact_velocitySupport hm f₁).prod (isCompact_velocitySupport hm f₂)
      have hne_prod : (velocitySupport m f₁ ×ˢ velocitySupport m f₂).Nonempty := h1.prod h2
      let distFn : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun q => ‖q.1 - q.2‖
      have hcont : Continuous distFn :=
        continuous_norm.comp (continuous_fst.sub continuous_snd)
      obtain ⟨q₀, hq₀, hq₀_min⟩ := hc_prod.exists_isMinOn hne_prod hcont.continuousOn
      obtain ⟨d_sep, hd_eq⟩ : ∃ d : ℝ, d = distFn q₀ := ⟨_, rfl⟩
      have hpos : 0 < d_sep := by
        rw [hd_eq]
        refine lt_of_le_of_ne (norm_nonneg _) ?_
        intro hz
        have heq : q₀.1 = q₀.2 := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
        have hmem1 : q₀.1 ∈ velocitySupport m f₁ := hq₀.1
        have hmem2 : q₀.1 ∈ velocitySupport m f₂ := heq ▸ hq₀.2
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
      refine ⟨d_sep, hpos, fun v₁ hv₁ v₂ hv₂ => ?_⟩
      rw [hd_eq]
      exact hq₀_min (a := (v₁, v₂)) ⟨hv₁, hv₂⟩
    · refine ⟨1, zero_lt_one, fun _ _ v₂ hv₂ => ?_⟩
      exact (h2 ⟨v₂, hv₂⟩).elim
  · refine ⟨1, zero_lt_one, fun v₁ hv₁ _ _ => ?_⟩
    exact (h1 ⟨v₁, hv₁⟩).elim

noncomputable def bumpWavepacket (c : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) : SmoothWavepacket where
  amp x := ((({ rIn := r, rOut := 2 * r, rIn_pos := hr, rIn_lt_rOut := by linarith } :
    ContDiffBump c) x : ℝ) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp
    ({ rIn := r, rOut := 2 * r, rIn_pos := hr, rIn_lt_rOut := by linarith } :
      ContDiffBump c).contDiff
  compactSupport :=
    ({ rIn := r, rOut := 2 * r, rIn_pos := hr, rIn_lt_rOut := by linarith } :
      ContDiffBump c).hasCompactSupport.comp_left Complex.ofReal_zero

@[simp]
lemma bumpWavepacket_apply_center (c : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) :
    (bumpWavepacket c r hr).amp c = 1 := by
  let b : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have hb : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)
  dsimp [bumpWavepacket]
  change ((b c : ℝ) : ℂ) = 1
  rw [hb]
  simp

lemma tsupport_bumpWavepacket_subset (c : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) :
    tsupport (bumpWavepacket c r hr).amp ⊆ Metric.closedBall c (2 * r) := by
  let b : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have hsub : Function.support (bumpWavepacket c r hr).amp ⊆ Metric.closedBall c (2 * r) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Metric.mem_closedBall, not_le] at hnot
    have hz : b x = 0 := ContDiffBump.zero_of_le_dist b hnot.le
    exact hx (by dsimp [bumpWavepacket]; rw [hz]; simp)
  exact closure_minimal hsub Metric.isClosed_closedBall

def massShellGapDelta (m M : ℝ) : ℝ :=
  min (m ^ 2) (M ^ 2 - m ^ 2) / 4

lemma massShellGapDelta_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < massShellGapDelta m M := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hM2 : 0 < M ^ 2 - m ^ 2 := by nlinarith
  unfold massShellGapDelta
  positivity

lemma massShellGapDelta_four_le_sub {m M : ℝ} :
    4 * massShellGapDelta m M ≤ M ^ 2 - m ^ 2 := by
  unfold massShellGapDelta
  linarith [min_le_right (m ^ 2) (M ^ 2 - m ^ 2)]

lemma massShellGapDelta_four_le_sq {m M : ℝ} :
    4 * massShellGapDelta m M ≤ m ^ 2 := by
  unfold massShellGapDelta
  linarith [min_le_left (m ^ 2) (M ^ 2 - m ^ 2)]

def posEnergyStep (m q0 : ℝ) : ℝ :=
  Real.smoothTransition ((4 / m) * q0 - 1)

lemma contDiff_posEnergyStep (m : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (posEnergyStep m) := by
  unfold posEnergyStep
  refine (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ?_
  exact ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma posEnergyStep_nonneg (m q0 : ℝ) : 0 ≤ posEnergyStep m q0 :=
  Real.smoothTransition.nonneg _

lemma posEnergyStep_le_one (m q0 : ℝ) : posEnergyStep m q0 ≤ 1 :=
  Real.smoothTransition.le_one _

lemma posEnergyStep_eq_one_of_ge {m q0 : ℝ} (hm : 0 < m) (hq : m / 2 ≤ q0) :
    posEnergyStep m q0 = 1 := by
  unfold posEnergyStep
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 2 ≤ (4 / m) * q0 := by
    have h_mul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4 / m)
    have h_eq : (4 / m) * (m / 2) = 2 := by
      field_simp [hm.ne']
      norm_num
    linarith
  linarith

lemma posEnergyStep_eq_zero_of_le {m q0 : ℝ} (hm : 0 < m) (hq : q0 ≤ m / 4) :
    posEnergyStep m q0 = 0 := by
  unfold posEnergyStep
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : (4 / m) * q0 ≤ 1 := by
    have h_mul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4 / m)
    have h_eq : (4 / m) * (m / 4) = 1 := by field_simp [hm.ne']
    linarith
  linarith

def massSqBump (m M : ℝ) (hm : 0 < m) (hM : m < M) : ContDiffBump (m ^ 2) where
  rIn := massShellGapDelta m M
  rOut := 2 * massShellGapDelta m M
  rIn_pos := massShellGapDelta_pos hm hM
  rIn_lt_rOut := by linarith [massShellGapDelta_pos hm hM]

def massShellCutoff (m M : ℝ) (hm : 0 < m) (hM : m < M) (q : Fin 4 → ℝ) : ℝ :=
  posEnergyStep m (q 0) * massSqBump m M hm hM (minkowskiInner q q)

lemma contDiff_minkowskiInner_self :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => minkowskiInner q q) := by
  have hc : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q μ) :=
    fun μ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have heq : (fun q : Fin 4 → ℝ => minkowskiInner q q) =
      fun q => q 0 * q 0 - q 1 * q 1 - q 2 * q 2 - q 3 * q 3 := by
    ext q
    rw [minkowskiInner_explicit]
  rw [heq]
  exact ((((hc 0).mul (hc 0)).sub ((hc 1).mul (hc 1))).sub
    ((hc 2).mul (hc 2))).sub ((hc 3).mul (hc 3))

lemma contDiff_massShellCutoff (m M : ℝ) (hm : 0 < m) (hM : m < M) :
    ContDiff ℝ (⊤ : ℕ∞) (massShellCutoff m M hm hM) := by
  unfold massShellCutoff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => posEnergyStep m (q 0)) :=
    (contDiff_posEnergyStep m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Fin 4 → ℝ => massSqBump m M hm hM (minkowskiInner q q)) :=
    (massSqBump m M hm hM).contDiff.comp contDiff_minkowskiInner_self
  exact h1.mul h2

lemma massShellCutoff_nonneg (m M : ℝ) (hm : 0 < m) (hM : m < M) (q : Fin 4 → ℝ) :
    0 ≤ massShellCutoff m M hm hM q :=
  mul_nonneg (posEnergyStep_nonneg m (q 0)) (massSqBump m M hm hM).nonneg

lemma massShellCutoff_le_one (m M : ℝ) (hm : 0 < m) (hM : m < M) (q : Fin 4 → ℝ) :
    massShellCutoff m M hm hM q ≤ 1 :=
  ((mul_le_mul_of_nonneg_right (posEnergyStep_le_one m (q 0))
    (massSqBump m M hm hM).nonneg).trans_eq (one_mul _)).trans
    (massSqBump m M hm hM).le_one

lemma massShellCutoff_massShellVec (m M : ℝ) (hm : 0 < m) (hM : m < M) (k : Fin 3 → ℝ) :
    massShellCutoff m M hm hM (massShellVec m k) = 1 := by
  unfold massShellCutoff
  have h0 : m / 2 ≤ massShellVec m k 0 := by
    change m / 2 ≤ massShellEnergy m k
    linarith [massShellEnergy_ge_mass hm k]
  have hs1 : posEnergyStep m (massShellVec m k 0) = 1 := posEnergyStep_eq_one_of_ge hm h0
  have hs2 : massSqBump m M hm hM (minkowskiInner (massShellVec m k) (massShellVec m k)) = 1 := by
    rw [minkowskiInner_massShellVec_self]
    exact (massSqBump m M hm hM).one_of_mem_closedBall
      (Metric.mem_closedBall_self (massShellGapDelta_pos hm hM).le)
  rw [hs1, hs2, mul_one]

lemma massShellCutoff_eq_zero_of_le (m M : ℝ) (hm : 0 < m) (hM : m < M)
    {q : Fin 4 → ℝ} (hq : q 0 ≤ m / 4) :
    massShellCutoff m M hm hM q = 0 := by
  unfold massShellCutoff
  rw [posEnergyStep_eq_zero_of_le hm hq, zero_mul]

lemma massShellCutoff_eq_zero_of_ge_threshold (m M : ℝ) (hm : 0 < m) (hM : m < M)
    {q : Fin 4 → ℝ} (hq : M ^ 2 ≤ minkowskiInner q q) :
    massShellCutoff m M hm hM q = 0 := by
  unfold massShellCutoff
  have hdist : (massSqBump m M hm hM).rOut ≤ dist (minkowskiInner q q) (m ^ 2) := by
    have hd := massShellGapDelta_four_le_sub (m := m) (M := M)
    have hpos := massShellGapDelta_pos hm hM
    change 2 * massShellGapDelta m M ≤ |minkowskiInner q q - m ^ 2|
    have hnonneg : 0 ≤ minkowskiInner q q - m ^ 2 := by nlinarith
    rw [abs_of_nonneg hnonneg]
    linarith
  rw [ContDiffBump.zero_of_le_dist _ hdist, mul_zero]

lemma massShellCutoff_support_bounds {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {q : Fin 4 → ℝ} (hq : massShellCutoff m M hm hM q ≠ 0) :
    m / 4 < q 0 ∧
      |minkowskiInner q q - m ^ 2| ≤ 2 * massShellGapDelta m M ∧
      minkowskiInner q q < M ^ 2 := by
  have h0 : m / 4 < q 0 := by
    by_contra hnot
    exact hq (massShellCutoff_eq_zero_of_le m M hm hM (not_lt.mp hnot))
  have h_bump : massSqBump m M hm hM (minkowskiInner q q) ≠ 0 := by
    intro hb
    exact hq (by unfold massShellCutoff; rw [hb, mul_zero])
  have h_lt : dist (minkowskiInner q q) (m ^ 2) < 2 * massShellGapDelta m M := by
    by_contra hnot
    exact h_bump (ContDiffBump.zero_of_le_dist _ (not_lt.mp hnot))
  have h_abs : |minkowskiInner q q - m ^ 2| < 2 * massShellGapDelta m M := by
    simpa [Real.dist_eq] using h_lt
  have h_sub := massShellGapDelta_four_le_sub (m := m) (M := M)
  have h_pos := massShellGapDelta_pos hm hM
  have h_lt_M : minkowskiInner q q < M ^ 2 := by
    have := abs_lt.mp h_abs
    linarith
  exact ⟨h0, h_abs.le, h_lt_M⟩

lemma massShellCutoff_eq_one_near_massShell {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {q : Fin 4 → ℝ} (hq0 : m / 2 ≤ q 0)
    (hq_sq : |minkowskiInner q q - m ^ 2| ≤ massShellGapDelta m M) :
    massShellCutoff m M hm hM q = 1 := by
  unfold massShellCutoff
  have h1 : posEnergyStep m (q 0) = 1 := posEnergyStep_eq_one_of_ge hm hq0
  have h2 : massSqBump m M hm hM (minkowskiInner q q) = 1 := by
    refine (massSqBump m M hm hM).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hq_sq
  rw [h1, h2, mul_one]

def timeModMomAmp (m : ℝ) (base : (Fin 4 → ℝ) → ℂ) (t : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  base q * Complex.exp (Complex.I * (((q 0 - massShellEnergy m (spatialPart q)) * t : ℝ) : ℂ))

lemma contDiff_spatialPart : ContDiff ℝ (⊤ : ℕ∞) spatialPart := by
  refine contDiff_pi.mpr fun j => ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ).contDiff

lemma contDiff_timeModMomAmp {m : ℝ} (hm : 0 < m) {base : (Fin 4 → ℝ) → ℂ}
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (timeModMomAmp m base t) := by
  unfold timeModMomAmp
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
  have hce : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => massShellEnergy m (spatialPart q)) :=
    (contDiff_massShellEnergy hm).comp contDiff_spatialPart
  have hph : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Fin 4 → ℝ => (q 0 - massShellEnergy m (spatialPart q)) * t) :=
    (hc0.sub hce).mul contDiff_const
  exact h_sm.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hph)))

lemma hasCompactSupport_timeModMomAmp (m : ℝ) {base : (Fin 4 → ℝ) → ℂ}
    (h_supp : HasCompactSupport base) (t : ℝ) :
    HasCompactSupport (timeModMomAmp m base t) := by
  change HasCompactSupport (fun q : Fin 4 → ℝ => base q *
    Complex.exp (Complex.I * (((q 0 - massShellEnergy m (spatialPart q)) * t : ℝ) : ℂ)))
  exact h_supp.mul_right

lemma tsupport_timeModMomAmp_subset (m : ℝ) (base : (Fin 4 → ℝ) → ℂ) (t : ℝ) :
    tsupport (timeModMomAmp m base t) ⊆ tsupport base := by
  refine tsupport_mul_subset_left

lemma norm_timeModMomAmp (m : ℝ) (base : (Fin 4 → ℝ) → ℂ) (t : ℝ) (q : Fin 4 → ℝ) :
    ‖timeModMomAmp m base t q‖ = ‖base q‖ := by
  unfold timeModMomAmp
  have h_im : Complex.I * (((q 0 - massShellEnergy m (spatialPart q)) * t : ℝ) : ℂ) =
      (((q 0 - massShellEnergy m (spatialPart q)) * t : ℝ) : ℂ) * Complex.I := by
    ring
  rw [norm_mul, h_im, Complex.norm_exp_ofReal_mul_I, mul_one]

def momNegArgCLE : (Fin 1 → Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) where
  toFun p := -(p 0)
  invFun q _ := -q
  left_inv p := by
    ext i μ
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  right_inv q := by
    ext μ
    simp
  map_add' p₁ p₂ := by
    ext μ
    simp
    ring
  map_smul' c p := by simp [smul_neg]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
lemma momNegArgCLE_apply (p : Fin 1 → Fin 4 → ℝ) :
    momNegArgCLE p = -(p 0) := rfl

@[simp]
lemma momNegArgCLE_symm_apply (q : Fin 4 → ℝ) (i : Fin 1) :
    momNegArgCLE.symm q i = -q := rfl

def timeModMomSchwartz (m : ℝ) (hm : 0 < m) (base : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (h_supp : HasCompactSupport base) (t : ℝ) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  ((hasCompactSupport_timeModMomAmp m h_supp t).comp_homeomorph
      momNegArgCLE.toHomeomorph).toSchwartzMap
    ((contDiff_timeModMomAmp hm h_sm t).comp momNegArgCLE.contDiff)

@[simp]
lemma timeModMomSchwartz_apply (m : ℝ) (hm : 0 < m) (base : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (h_supp : HasCompactSupport base) (t : ℝ)
    (p : Fin 1 → Fin 4 → ℝ) :
    timeModMomSchwartz m hm base h_sm h_supp t p = timeModMomAmp m base t (-(p 0)) := rfl

def timeModTestFn (m : ℝ) (hm : 0 < m) (base : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (h_supp : HasCompactSupport base) (t : ℝ) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  invMinkowskiFourierCLM 1 (timeModMomSchwartz m hm base h_sm h_supp t)

lemma minkowskiFourier_timeModTestFn (m : ℝ) (hm : 0 < m) (base : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (h_supp : HasCompactSupport base) (t : ℝ)
    (q : Fin 4 → ℝ) :
    minkowskiFourier (timeModTestFn m hm base h_sm h_supp t) (fun _ => -q) =
      timeModMomAmp m base t q := by
  unfold timeModTestFn
  rw [minkowskiFourier_invMinkowskiFourierCLM_one, timeModMomSchwartz_apply]
  simp

def haagRuelleBaseAmp (m M : ℝ) (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket)
    (q : Fin 4 → ℝ) : ℂ :=
  f.amp (spatialPart q) * (massShellCutoff m M hm hM q : ℂ)

def haagRuelleDerivBaseAmp (m M : ℝ) (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket)
    (q : Fin 4 → ℝ) : ℂ :=
  (Complex.I * ((q 0 - massShellEnergy m (spatialPart q) : ℝ) : ℂ)) *
    haagRuelleBaseAmp m M hm hM f q

lemma contDiff_haagRuelleBaseAmp (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) :
    ContDiff ℝ (⊤ : ℕ∞) (haagRuelleBaseAmp m M hm hM f) :=
  (f.smooth.comp contDiff_spatialPart).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_massShellCutoff m M hm hM))

lemma contDiff_haagRuelleDerivBaseAmp (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) :
    ContDiff ℝ (⊤ : ℕ∞) (haagRuelleDerivBaseAmp m M hm hM f) := by
  unfold haagRuelleDerivBaseAmp
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
  have hce : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => massShellEnergy m (spatialPart q)) :=
    (contDiff_massShellEnergy hm).comp contDiff_spatialPart
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hc0.sub hce))).mul
    (contDiff_haagRuelleBaseAmp m M hm hM f)

lemma hasCompactSupport_haagRuelleBaseAmp (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) :
    HasCompactSupport (haagRuelleBaseAmp m M hm hM f) := by
  obtain ⟨Rf, hRf⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 3 → ℝ) |>.mp
    f.compactSupport.isCompact.isBounded
  let Rf' : ℝ := max Rf 0
  let R0 : ℝ := Real.sqrt (M ^ 2 + 3 * Rf' ^ 2)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin 4 → ℝ) (max R0 Rf')) fun q hq => ?_
  rw [Function.mem_support] at hq
  have hf_ne : f.amp (spatialPart q) ≠ 0 := by
    intro hz
    exact hq (by unfold haagRuelleBaseAmp; rw [hz, zero_mul])
  have hc_ne : massShellCutoff m M hm hM q ≠ 0 := by
    intro hz
    exact hq (by unfold haagRuelleBaseAmp; rw [hz]; simp)
  have hsp_norm : ‖spatialPart q‖ ≤ Rf' := by
    have hmem : spatialPart q ∈ tsupport f.amp := subset_tsupport _ (Function.mem_support.mpr hf_ne)
    have hball : dist (spatialPart q) 0 < Rf := hRf hmem
    rw [dist_zero_right] at hball
    exact hball.le.trans (le_max_left _ _)
  have hsp_sq : ∀ j : Fin 3, (spatialPart q j) ^ 2 ≤ Rf' ^ 2 := by
    intro j
    have h1 : |spatialPart q j| ≤ ‖spatialPart q‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (spatialPart q) j
    have h2 : |spatialPart q j| ≤ Rf' := h1.trans hsp_norm
    nlinarith [sq_abs (spatialPart q j), abs_nonneg (spatialPart q j)]
  obtain ⟨hq0_pos, _, hq_lt_M⟩ := massShellCutoff_support_bounds hm hM hc_ne
  have hq0_nonneg : 0 ≤ q 0 := by linarith
  have hq0_sq : (q 0) ^ 2 ≤ M ^ 2 + 3 * Rf' ^ 2 := by
    have hm_exp : minkowskiInner q q =
        (q 0) ^ 2 - (spatialPart q 0) ^ 2 - (spatialPart q 1) ^ 2 - (spatialPart q 2) ^ 2 := by
      rw [minkowskiInner_explicit]
      simp [spatialPart]
      ring
    linarith [hsp_sq 0, hsp_sq 1, hsp_sq 2]
  have hq0_le : |q 0| ≤ R0 := by
    rw [abs_of_nonneg hq0_nonneg]
    calc q 0 = Real.sqrt ((q 0) ^ 2) := (Real.sqrt_sq hq0_nonneg).symm
      _ ≤ Real.sqrt (M ^ 2 + 3 * Rf' ^ 2) := Real.sqrt_le_sqrt hq0_sq
  rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ max R0 Rf')]
  intro μ
  fin_cases μ
  · simpa [Real.norm_eq_abs] using hq0_le.trans (le_max_left _ _)
  · have h_j := (norm_le_pi_norm (spatialPart q) 0).trans hsp_norm
    exact h_j.trans (le_max_right _ _)
  · have h_j := (norm_le_pi_norm (spatialPart q) 1).trans hsp_norm
    exact h_j.trans (le_max_right _ _)
  · have h_j := (norm_le_pi_norm (spatialPart q) 2).trans hsp_norm
    exact h_j.trans (le_max_right _ _)

lemma hasCompactSupport_haagRuelleDerivBaseAmp (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) :
    HasCompactSupport (haagRuelleDerivBaseAmp m M hm hM f) := by
  change HasCompactSupport (fun q : Fin 4 → ℝ =>
    (Complex.I * ((q 0 - massShellEnergy m (spatialPart q) : ℝ) : ℂ)) *
      haagRuelleBaseAmp m M hm hM f q)
  exact (hasCompactSupport_haagRuelleBaseAmp m M hm hM f).mul_left

lemma tsupport_haagRuelleBaseAmp_spatialPart_subset (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) :
    spatialPart '' tsupport (haagRuelleBaseAmp m M hm hM f) ⊆ tsupport f.amp := by
  rintro _ ⟨q, hq, rfl⟩
  have hsub : tsupport (haagRuelleBaseAmp m M hm hM f) ⊆
      tsupport (fun q' => f.amp (spatialPart q')) := tsupport_mul_subset_left
  exact tsupport_comp_subset_preimage f.amp contDiff_spatialPart.continuous (hsub hq)

lemma tsupport_haagRuelleDerivBaseAmp_subset (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) :
    tsupport (haagRuelleDerivBaseAmp m M hm hM f) ⊆
      tsupport (haagRuelleBaseAmp m M hm hM f) :=
  tsupport_mul_subset_right

def haagRuelleTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModTestFn m hm (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) t

def haagRuelleDerivTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModTestFn m hm (haagRuelleDerivBaseAmp m M hm hM f)
    (contDiff_haagRuelleDerivBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleDerivBaseAmp m M hm hM f) t

lemma minkowskiFourier_haagRuelleTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (t : ℝ) (q : Fin 4 → ℝ) :
    minkowskiFourier (haagRuelleTestFn m M hm hM f t) (fun _ => -q) =
      timeModMomAmp m (haagRuelleBaseAmp m M hm hM f) t q :=
  minkowskiFourier_timeModTestFn m hm (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) t q

lemma minkowskiFourier_haagRuelleTestFn_massShell (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (t : ℝ) (k : Fin 3 → ℝ) :
    minkowskiFourier (haagRuelleTestFn m M hm hM f t) (fun _ => -massShellVec m k) = f.amp k := by
  rw [minkowskiFourier_haagRuelleTestFn]
  unfold timeModMomAmp haagRuelleBaseAmp
  have hsp : spatialPart (massShellVec m k) = k := by
    ext j
    fin_cases j <;> rfl
  have h0 : massShellVec m k 0 = massShellEnergy m k := rfl
  rw [hsp, h0, sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      massShellCutoff_massShellVec m M hm hM k]
  simp

lemma minkowskiFourier_haagRuelleDerivTestFn_massShell (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (t : ℝ) (k : Fin 3 → ℝ) :
    minkowskiFourier (haagRuelleDerivTestFn m M hm hM f t) (fun _ => -massShellVec m k) = 0 := by
  unfold haagRuelleDerivTestFn
  rw [minkowskiFourier_timeModTestFn]
  unfold timeModMomAmp haagRuelleDerivBaseAmp
  have hsp : spatialPart (massShellVec m k) = k := by
    ext j
    fin_cases j <;> rfl
  have h0 : massShellVec m k 0 = massShellEnergy m k := rfl
  rw [hsp, h0, sub_self]
  simp

lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let φ : ℝ → ℂ := fun u => Complex.exp (((u : ℝ) : ℂ) * Complex.I)
  have hderiv : ∀ u : ℝ, HasDerivAt φ (Complex.exp (((u : ℝ) : ℂ) * Complex.I) * Complex.I) u := by
    intro u
    have h_in : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ) * Complex.I) (1 * Complex.I) u :=
      (Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt.mul_const Complex.I
    refine ((Complex.hasDerivAt_exp (((u : ℝ) : ℂ) * Complex.I)).scomp u h_in).congr_deriv ?_
    ring
  have hbd := (convex_univ : Convex ℝ Set.univ).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hderiv u).differentiableAt)
    (fun u _ => by
      rw [(hderiv u).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    (Set.mem_univ 0) (Set.mem_univ θ)
  have h0 : φ 0 = 1 := by simp [φ]
  rw [h0, one_mul, Real.norm_eq_abs, sub_zero] at hbd
  exact hbd

lemma deriv_diffQuoKernel {h : ℝ} (hh : h ≠ 0) (a : ℝ) :
    HasDerivAt
      (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)) - 1) -
        Complex.I * (u : ℂ))
      (Complex.I * (Complex.exp (Complex.I * ((h * a : ℝ) : ℂ)) - 1)) a := by
  have h_re : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 a :=
    Complex.ofRealCLM.hasFDerivAt (x := a) |>.hasDerivAt
  have h_arg : HasDerivAt (fun u : ℝ => Complex.I * ((h : ℂ) * (u : ℂ)))
      (Complex.I * ((h : ℂ) * 1)) a := by
    simpa using (h_re.const_mul (h : ℂ)).const_mul Complex.I
  have h_exp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((h * a : ℝ) : ℂ)) * (Complex.I * ((h : ℂ) * 1))) a := by
    have h_eq : (fun u : ℝ => Complex.exp (Complex.I * ((h * u : ℝ) : ℂ))) =
        fun u : ℝ => Complex.exp (Complex.I * ((h : ℂ) * (u : ℂ))) := by
      ext u
      simp [Complex.ofReal_mul]
    rw [h_eq]
    exact h_arg.cexp.congr_deriv (by rw [Complex.ofReal_mul])
  have h_sub := ((h_exp.sub_const 1).const_mul ((h⁻¹ : ℝ) : ℂ)).sub (h_re.const_mul Complex.I)
  refine h_sub.congr_deriv ?_
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  simp only [Complex.ofReal_inv]
  field_simp [hh_c]

lemma iteratedDeriv_const_mul_exp_mul (c d : ℂ) (n : ℕ) (a : ℝ) :
    iteratedDeriv n (fun u : ℝ => c * Complex.exp ((u : ℂ) * d)) a =
      c * d ^ n * Complex.exp ((a : ℂ) * d) := by
  induction n generalizing c a with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have h_fn : deriv (fun v : ℝ => c * Complex.exp ((v : ℂ) * d)) =
        fun u : ℝ => (c * d) * Complex.exp ((u : ℂ) * d) := by
      ext u
      have h_in : HasDerivAt (fun v : ℝ => (v : ℂ) * d) (1 * d) u :=
        (Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt.mul_const d
      have hd := ((Complex.hasDerivAt_exp ((u : ℂ) * d)).scomp u h_in).const_mul c
      change deriv (fun y : ℝ => c * (Complex.exp ∘ fun v : ℝ => (v : ℂ) * d) y) u = _
      rw [hd.deriv]
      ring
    rw [h_fn, ih (c * d) a, pow_succ']
    ring

lemma norm_iteratedDeriv_diffQuoKernel_le {h : ℝ} (hh : h ≠ 0) (hh1 : |h| ≤ 1)
    (i : ℕ) (a : ℝ) :
    ‖iteratedDeriv i
      (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)) - 1) -
        Complex.I * (u : ℂ)) a‖ ≤ |h| * (a ^ 2 + |a| + 1) := by
  let g : ℝ → ℂ := fun u =>
    ((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)) - 1) - Complex.I * (u : ℂ)
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ g u :=
    fun u => (deriv_diffQuoKernel hh u).differentiableAt
  have hg_deriv : ∀ u : ℝ, deriv g u =
      Complex.I * (Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)) - 1) :=
    fun u => (deriv_diffQuoKernel hh u).deriv
  have h1_le : ∀ u : ℝ, ‖deriv g u‖ ≤ |h| * |u| := by
    intro u
    rw [hg_deriv u, norm_mul, Complex.norm_I, one_mul]
    have h_eq : Complex.I * ((h * u : ℝ) : ℂ) = (((h * u : ℝ) : ℂ)) * Complex.I := by ring
    rw [h_eq]
    calc ‖Complex.exp (((h * u : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |h * u| :=
          norm_exp_ofReal_mul_I_sub_one_le (h * u)
      _ = |h| * |u| := abs_mul h u
  rcases i with _ | _ | n
  · rw [iteratedDeriv_zero]
    have hbd := (convex_uIcc 0 a).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hdiff u)
      (fun u hu => by
        have hu_le : |u| ≤ |a| := by
          rcases Set.mem_uIcc.mp hu with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [abs_of_nonneg h0]
            exact h1.trans (le_abs_self a)
          · rw [abs_of_nonpos h1]
            exact (neg_le_neg h0).trans (neg_le_abs a)
        calc ‖deriv g u‖ ≤ |h| * |u| := h1_le u
          _ ≤ |h| * |a| := mul_le_mul_of_nonneg_left hu_le (abs_nonneg h))
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hbd
    have h_sq : |h| * |a| * |a| = |h| * a ^ 2 := by
      rw [mul_assoc, ← sq, sq_abs]
    rw [h_sq] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (by linarith [abs_nonneg a]) (abs_nonneg h))
  · rw [iteratedDeriv_one]
    exact (h1_le a).trans (mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg a]) (abs_nonneg h))
  · change ‖iteratedDeriv (n + 2) g a‖ ≤ _
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hg'_eq : deriv g = fun u : ℝ => Complex.I * Complex.exp ((u : ℂ) * (Complex.I * (h : ℂ))) -
        Complex.I := by
      ext u
      rw [hg_deriv u, mul_sub, mul_one, Complex.ofReal_mul]
      ring_nf
    have hg''_eq : deriv (deriv g) = fun u : ℝ =>
        (Complex.I * (Complex.I * (h : ℂ))) * Complex.exp ((u : ℂ) * (Complex.I * (h : ℂ))) := by
      ext u
      rw [hg'_eq]
      have h_in : HasDerivAt (fun v : ℝ => (v : ℂ) * (Complex.I * (h : ℂ)))
          (1 * (Complex.I * (h : ℂ))) u :=
        (Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt.mul_const (Complex.I * (h : ℂ))
      have hd :=
        (((Complex.hasDerivAt_exp ((u : ℂ) * (Complex.I * (h : ℂ)))).scomp u h_in).const_mul
          Complex.I).sub_const Complex.I
      change deriv (fun x : ℝ => Complex.I *
        (Complex.exp ∘ fun v : ℝ => (v : ℂ) * (Complex.I * (h : ℂ))) x - Complex.I) u = _
      rw [hd.deriv]
      ring
    rw [hg''_eq, iteratedDeriv_const_mul_exp_mul]
    have h_norm_e : ‖Complex.exp ((a : ℂ) * (Complex.I * (h : ℂ)))‖ = 1 := by
      have heq : (a : ℂ) * (Complex.I * (h : ℂ)) = (((a * h : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
      h_norm_e, mul_one, ← pow_succ']
    have h_pow : |h| ^ (n + 1) ≤ |h| := by
      calc |h| ^ (n + 1) = |h| * |h| ^ n := by rw [pow_succ']
        _ ≤ |h| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg h) hh1) (abs_nonneg h)
        _ = |h| := mul_one _
    exact h_pow.trans (le_mul_of_one_le_right (abs_nonneg h)
      (by linarith [sq_nonneg a, abs_nonneg a]))

lemma contDiff_diffQuoKernel (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ =>
      ((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)) - 1) -
        Complex.I * (u : ℂ)) := by
  have hc_u : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  have h_arg : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Complex.I * (((h : ℂ) * (u : ℂ)))) :=
    contDiff_const.mul (contDiff_const.mul hc_u)
  simp_rw [Complex.ofReal_mul]
  exact (contDiff_const.mul ((Complex.contDiff_exp.comp h_arg).sub contDiff_const)).sub
    (contDiff_const.mul hc_u)

theorem tendsto_timeModTestFn_deriv {m : ℝ} (hm : 0 < m)
    {base : (Fin 4 → ℝ) → ℂ} (h_sm : ContDiff ℝ (⊤ : ℕ∞) base)
    (h_supp : HasCompactSupport base) (t : ℝ) :
    Tendsto
      (fun h : ℝ =>
        h⁻¹ • (timeModTestFn m hm base h_sm h_supp (t + h) -
          timeModTestFn m hm base h_sm h_supp t))
      (𝓝[≠] 0)
      (𝓝 (timeModTestFn m hm
        (fun q => (Complex.I * ((q 0 - massShellEnergy m (spatialPart q) : ℝ) : ℂ)) * base q)
        (by
          have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q 0) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
          have hce : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => massShellEnergy m (spatialPart q)) :=
            (contDiff_massShellEnergy hm).comp contDiff_spatialPart
          exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hc0.sub hce))).mul h_sm)
        (h_supp.mul_left) t)) := by
  let base' : (Fin 4 → ℝ) → ℂ :=
    fun q => (Complex.I * ((q 0 - massShellEnergy m (spatialPart q) : ℝ) : ℂ)) * base q
  have h_sm' : ContDiff ℝ (⊤ : ℕ∞) base' := by
    have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
    have hce : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => massShellEnergy m (spatialPart q)) :=
      (contDiff_massShellEnergy hm).comp contDiff_spatialPart
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hc0.sub hce))).mul h_sm
  have h_supp' : HasCompactSupport base' := h_supp.mul_left
  let M : ℝ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    timeModMomSchwartz m hm base h_sm h_supp
  let Md : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    timeModMomSchwartz m hm base' h_sm' h_supp' t
  have h_mom_tend : Tendsto (fun h : ℝ => h⁻¹ • (M (t + h) - M t) - Md) (𝓝[≠] 0) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ (Fin 1 → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0]
    rintro ⟨l, k⟩ ε hε
    let K_p : Set (Fin 1 → Fin 4 → ℝ) := momNegArgCLE.symm '' tsupport base
    have hK_comp : IsCompact K_p := h_supp.isCompact.image momNegArgCLE.symm.continuous
    obtain ⟨R_m, hRm_sub⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 1 → Fin 4 → ℝ) |>.mp
      hK_comp.isBounded
    let R : ℝ := max R_m 1
    have hR_pos : 0 < R := by positivity
    let B_m : Set (Fin 1 → Fin 4 → ℝ) := Metric.closedBall 0 R
    have hB_comp : IsCompact B_m := isCompact_closedBall 0 R
    have hB_ne : B_m.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
    let a_fn : (Fin 1 → Fin 4 → ℝ) → ℝ :=
      fun p => -(p 0 0) - massShellEnergy m (spatialPart (-(p 0)))
    have ha_cd : ContDiff ℝ (⊤ : ℕ∞) a_fn := by
      let h_proj0 : (Fin 1 → Fin 4 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 4 → ℝ) 0)
      have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => -(p 0 0)) :=
        h_proj0.contDiff.neg
      have hce : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : Fin 1 → Fin 4 → ℝ => massShellEnergy m (spatialPart (-(p 0)))) :=
        (contDiff_massShellEnergy hm).comp (contDiff_spatialPart.comp momNegArgCLE.contDiff)
      exact hc0.sub hce
    obtain ⟨p_a, _, hp_a⟩ := hB_comp.exists_isMaxOn hB_ne
      (continuous_abs.comp ha_cd.continuous).continuousOn
    let A_max : ℝ := |a_fn p_a| ^ 2 + |a_fn p_a| + 1
    have hD_exists : ∃ D : ℝ, 1 ≤ D ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ p ∈ B_m, ‖iteratedFDeriv ℝ i a_fn p‖ ≤ D ^ i := by
      have h_each : ∀ i : Fin (k + 1), ∃ M_i : ℝ, 0 ≤ M_i ∧
          ∀ p ∈ B_m, ‖iteratedFDeriv ℝ i.val a_fn p‖ ≤ M_i := by
        intro i
        have hc_i : Continuous (iteratedFDeriv ℝ i.val a_fn) :=
          ha_cd.continuous_iteratedFDeriv (mod_cast le_top)
        obtain ⟨p_i, _, hp_i⟩ := hB_comp.exists_isMaxOn hB_ne
          (continuous_norm.comp hc_i).continuousOn
        exact ⟨‖iteratedFDeriv ℝ i.val a_fn p_i‖, norm_nonneg _, fun p hp => hp_i hp⟩
      choose M_fn hM_nn hM_le using h_each
      have hsum_nn : 0 ≤ ∑ j : Fin (k + 1), M_fn j := Finset.sum_nonneg (fun j _ => hM_nn j)
      let D : ℝ := 1 + ∑ i : Fin (k + 1), M_fn i
      have hD1 : 1 ≤ D := by dsimp [D]; linarith
      refine ⟨D, hD1, fun i hi1 hik p hp => ?_⟩
      let fi : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hik⟩
      have h1 : ‖iteratedFDeriv ℝ i a_fn p‖ ≤ M_fn fi := hM_le fi p hp
      have h2 : M_fn fi ≤ D := by
        have h_single : M_fn fi ≤ ∑ j : Fin (k + 1), M_fn j :=
          Finset.single_le_sum (fun j _ => hM_nn j) (Finset.mem_univ fi)
        dsimp [D]
        linarith
      have h3 : D ≤ D ^ i := by
        calc D = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi1
      exact h1.trans (h2.trans h3)
    obtain ⟨D, hD1, hD_le⟩ := hD_exists
    let C_k : ℝ := ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * SchwartzMap.seminorm ℝ l (k - j) (M t) *
        ((Nat.factorial j : ℝ) * A_max * D ^ j)
    let K_all : ℝ := max C_k 1
    have hK_pos : 0 < K_all := by positivity
    have h_bd : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ 1 →
        SchwartzMap.seminorm ℝ l k (h⁻¹ • (M (t + h) - M t) - Md) ≤ K_all * |h| := by
      intro h hh hh1
      refine SchwartzMap.seminorm_le_bound ℝ l k _ (mul_nonneg hK_pos.le (abs_nonneg h)) fun p => ?_
      by_cases hp_in : ‖p‖ ≤ R
      · have hpB : p ∈ B_m := by simpa [B_m, Metric.mem_closedBall, dist_zero_right] using hp_in
        let g_h : ℝ → ℂ := fun u =>
          ((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((h * u : ℝ) : ℂ)) - 1) -
            Complex.I * (u : ℂ)
        have h_eq : ((h⁻¹ • (M (t + h) - M t) - Md : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
              (Fin 1 → Fin 4 → ℝ) → ℂ) =
            fun q => (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) q * g_h (a_fn q) := by
          ext q
          simp only [_root_.sub_apply, _root_.smul_apply, M, Md, timeModMomSchwartz_apply,
            timeModMomAmp, base', a_fn, g_h, Complex.real_smul]
          have h0_eq : (-q 0) 0 = -(q 0 0) := rfl
          change ((h⁻¹ : ℝ) : ℂ) * (base (-q 0) * Complex.exp _ -
              base (-q 0) * Complex.exp _) - _ = _
          rw [h0_eq]
          simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add,
            mul_add, Complex.exp_add]
          ring_nf
        rw [h_eq]
        have hM_cd : ContDiff ℝ k (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) := (M t).smooth k
        have hg_cd : ContDiff ℝ k (g_h ∘ a_fn) :=
          ((contDiff_diffQuoKernel h).comp ha_cd).of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
        have h_mul_le := norm_iteratedFDeriv_mul_le hM_cd hg_cd p le_rfl
        have hg_comp_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (g_h ∘ a_fn) p‖ ≤
            ((Nat.factorial j : ℝ) * (|h| * A_max) * D ^ j) := by
          intro j hjk
          refine norm_iteratedFDeriv_comp_le (contDiff_diffQuoKernel h) ha_cd
            (mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) p ?_ ?_
          · intro i _
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            have hi1 := norm_iteratedDeriv_diffQuoKernel_le hh hh1 i (a_fn p)
            have ha_le : |a_fn p| ≤ |a_fn p_a| := hp_a hpB
            have hpoly_le : (a_fn p) ^ 2 + |a_fn p| + 1 ≤ A_max := by
              have hsq : (a_fn p) ^ 2 ≤ |a_fn p_a| ^ 2 := by
                rw [← sq_abs (a_fn p)]
                exact pow_le_pow_left₀ (abs_nonneg _) ha_le 2
              dsimp [A_max]
              linarith
            exact hi1.trans (mul_le_mul_of_nonneg_left hpoly_le (abs_nonneg h))
          · intro i hi1 hij
            exact hD_le i hi1 (hij.trans hjk) p hpB
        calc ‖p‖ ^ l * ‖iteratedFDeriv ℝ k (fun q => (M t q) * g_h (a_fn q)) p‖
            ≤ ‖p‖ ^ l * ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) p‖ *
                  ‖iteratedFDeriv ℝ (k - j) (g_h ∘ a_fn) p‖ :=
              mul_le_mul_of_nonneg_left h_mul_le (pow_nonneg (norm_nonneg _) l)
          _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                (‖p‖ ^ l * ‖iteratedFDeriv ℝ j (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) p‖) *
                  ‖iteratedFDeriv ℝ (k - j) (g_h ∘ a_fn) p‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                (‖p‖ ^ l * ‖iteratedFDeriv ℝ (k - j) (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) p‖) *
                  ‖iteratedFDeriv ℝ j (g_h ∘ a_fn) p‖ := by
              have h_ref := Finset.sum_range_reflect
                (fun j => (k.choose j : ℝ) *
                  (‖p‖ ^ l * ‖iteratedFDeriv ℝ (k - j) (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) p‖) *
                  ‖iteratedFDeriv ℝ j (g_h ∘ a_fn) p‖) (k + 1)
              refine le_of_eq ?_
              rw [← h_ref]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hk_sub : k + 1 - 1 - j = k - j := by omega
              rw [hk_sub, Nat.sub_sub_self hj_le, Nat.choose_symm hj_le]
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * SchwartzMap.seminorm ℝ l (k - j) (M t) *
                  ((Nat.factorial j : ℝ) * (|h| * A_max) * D ^ j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hM_sem := (M t).le_seminorm ℝ l (k - j) p
              have h_prod := mul_le_mul hM_sem (hg_comp_bd j hj_le) (norm_nonneg _)
                (apply_nonneg _ _)
              calc (k.choose j : ℝ) *
                    (‖p‖ ^ l * ‖iteratedFDeriv ℝ (k - j) (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) p‖) *
                      ‖iteratedFDeriv ℝ j (g_h ∘ a_fn) p‖
                  = (k.choose j : ℝ) *
                      ((‖p‖ ^ l * ‖iteratedFDeriv ℝ (k - j) (M t : (Fin 1 → Fin 4 → ℝ) → ℂ) p‖) *
                        ‖iteratedFDeriv ℝ j (g_h ∘ a_fn) p‖) := by ring
                _ ≤ (k.choose j : ℝ) *
                      (SchwartzMap.seminorm ℝ l (k - j) (M t) *
                        ((Nat.factorial j : ℝ) * (|h| * A_max) * D ^ j)) :=
                    mul_le_mul_of_nonneg_left h_prod (Nat.cast_nonneg _)
                _ = _ := by ring
          _ = C_k * |h| := by
              dsimp [C_k]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ K_all * |h| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h)
      · have hp_gt : R < ‖p‖ := lt_of_not_ge hp_in
        have h_ev0 : (((h⁻¹ • (M (t + h) - M t) - Md : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
              (Fin 1 → Fin 4 → ℝ) → ℂ)) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := by
          filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hp_gt] with q hq
          have hq_not_base : -(q 0) ∉ tsupport base := by
            intro hmem
            have hqK : q ∈ K_p := ⟨-(q 0), hmem, by
              ext i ν
              rw [Subsingleton.elim i 0]
              change -(-(q 0) ν) = q 0 ν
              ring⟩
            have hq_lt := hRm_sub hqK
            rw [Metric.mem_ball, dist_zero_right] at hq_lt
            have hR_lt : R < ‖q‖ := hq
            have : R_m ≤ R := le_max_left _ _
            linarith only [hq_lt, hR_lt, this]
          have hb0 : base (-(q 0)) = 0 := image_eq_zero_of_notMem_tsupport hq_not_base
          simp only [_root_.sub_apply, _root_.smul_apply, M, Md, timeModMomSchwartz_apply,
            timeModMomAmp, base', hb0, zero_mul, mul_zero, sub_zero, smul_zero]
        have h_id0 : iteratedFDeriv ℝ k
            (((h⁻¹ • (M (t + h) - M t) - Md : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
              (Fin 1 → Fin 4 → ℝ) → ℂ)) p = 0 := by
          rw [(h_ev0.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
          simp
        rw [h_id0, norm_zero, mul_zero]
        exact mul_nonneg hK_pos.le (abs_nonneg h)
    let δ : ℝ := min 1 (ε / (2 * K_all))
    have hδ_pos : 0 < δ := by positivity
    have h_nhds : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)
    refine Filter.mem_of_superset (Filter.inter_mem h_nhds self_mem_nhdsWithin) ?_
    rintro h ⟨hh_ball, hh_ne⟩
    have hh_abs : |h| < δ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh_ball
    have hh1 : |h| ≤ 1 := (hh_abs.le).trans (min_le_left _ _)
    dsimp only [Set.mem_ofPred_eq]
    rw [SchwartzMap.schwartzSeminormFamily_apply, sub_zero]
    calc SchwartzMap.seminorm ℝ l k (h⁻¹ • (M (t + h) - M t) - Md)
        ≤ K_all * |h| := h_bd hh_ne hh1
      _ < K_all * (ε / (2 * K_all)) := mul_lt_mul_of_pos_left
          (hh_abs.trans_le (min_le_right _ _)) hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  have h_mom_lim : Tendsto (fun h : ℝ => h⁻¹ • (M (t + h) - M t)) (𝓝[≠] 0) (𝓝 Md) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact h_mom_tend
  have h_inv_lim := ((invMinkowskiFourierCLM 1).continuous.tendsto Md).comp h_mom_lim
  refine h_inv_lim.congr fun h => ?_
  dsimp [Function.comp_def, M, Md, timeModTestFn]
  have h1 : (invMinkowskiFourierCLM 1) (h⁻¹ • (M (t + h) - M t)) =
      h⁻¹ • (invMinkowskiFourierCLM 1) (M (t + h) - M t) :=
    ((invMinkowskiFourierCLM 1).restrictScalars ℝ).map_smul h⁻¹ _
  rw [h1, map_sub]

theorem tendsto_haagRuelleTestFn_timeDeriv (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (t : ℝ) :
    Tendsto
      (fun h : ℝ => h⁻¹ • (haagRuelleTestFn m M hm hM f (t + h) - haagRuelleTestFn m M hm hM f t))
      (𝓝[≠] 0)
      (𝓝 (haagRuelleDerivTestFn m M hm hM f t)) :=
  tendsto_timeModTestFn_deriv hm (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) t

lemma invMinkowskiFourierCLM_one_apply
    (G : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (x : Fin 1 → Fin 4 → ℝ) :
    (invMinkowskiFourierCLM 1 G) x =
      (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) *
        ∫ q : Fin 4 → ℝ, G (fun _ => -q) *
          Complex.exp (-(Complex.I * (minkowskiInner q (x 0) : ℂ))) := by
  let e1 := (piSpaceEquiv 1).symm.trans (minkowskiFlipEquiv 1)
  let e2 := (posScaledMomentumEquivN 1).trans (piSpaceEquiv 1)
  let V := EuclideanSpace ℝ (Fin 1 × Fin 4)
  let ψ : SchwartzMap V ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e2.symm G
  have h_val : (invMinkowskiFourierCLM 1 G) x =
      (FourierTransform.fourier (ψ : V → ℂ)) (-piSpaceEquiv 1 (minkowskiFlipFun 1 x)) := by
    change ((schwartzCompCLE e1).symm
      ((schwartzFourierCLE V).symm ((schwartzCompCLE e2).symm G))) x = _
    have h_s1 : ∀ (φ : SchwartzMap V ℂ), ((schwartzCompCLE e1).symm φ) x = φ (e1.symm x) :=
      fun _ => rfl
    rw [h_s1]
    have h_e1 : e1.symm x = piSpaceEquiv 1 (minkowskiFlipFun 1 x) := by
      simp [e1, minkowskiFlipEquiv]
    rw [h_e1]
    have h_four : ∀ u : V, (((schwartzFourierCLE V).symm ψ : SchwartzMap V ℂ) : V → ℂ) u =
        𝓕 (ψ : V → ℂ) (-u) := by
      intro u
      change ((SchwartzMap.fourierTransformCLM ℂ ψ : SchwartzMap V ℂ) : V → ℂ) (-u) = _
      rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
    exact h_four _
  rw [h_val, Real.fourier_eq]
  have h_inner_eq : ∀ w : V,
      -inner ℝ w (-piSpaceEquiv 1 (minkowskiFlipFun 1 x)) =
        inner ℝ (piSpaceEquiv 1 (minkowskiFlipFun 1 x)) w := by
    intro w
    rw [inner_neg_right, neg_neg, real_inner_comm]
  have h_eq1 : (∫ w : V, Real.fourierChar (-inner ℝ w (-piSpaceEquiv 1 (minkowskiFlipFun 1 x))) •
        ψ w) =
      ∫ q' : Fin 1 → Fin 4 → ℝ,
        G ((2 * Real.pi) • q') *
          Complex.exp (2 * Real.pi * Complex.I *
            (∑ k : Fin 1, minkowskiInner (q' k) (x k) : ℝ)) := by
    have h_mp := measurePreserving_piSpaceEquiv_n 1
    have h_emb : MeasurableEmbedding (piSpaceEquiv 1) :=
      (piSpaceEquiv 1).toHomeomorph.measurableEmbedding
    rw [← MeasurePreserving.integral_comp h_mp h_emb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q' => ?_)
    dsimp only
    rw [h_inner_eq, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    have h_psi : ψ (piSpaceEquiv 1 q') = G ((2 * Real.pi) • q') := rfl
    rw [h_psi]
    congr 1
    rw [inner_piSpaceEquiv_minkowskiFlip_n 1 q' x]
    push_cast
    ring_nf
  rw [h_eq1]
  have h_smul_int : (∫ q' : Fin 1 → Fin 4 → ℝ,
        G ((2 * Real.pi) • q') *
          Complex.exp (2 * Real.pi * Complex.I *
            (∑ k : Fin 1, minkowskiInner (q' k) (x k) : ℝ))) =
      (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) *
        ∫ p : Fin 1 → Fin 4 → ℝ,
          G p * Complex.exp (Complex.I * (minkowskiInner (p 0) (x 0) : ℂ)) := by
    let H : (Fin 1 → Fin 4 → ℝ) → ℂ := fun p =>
      G p * Complex.exp (Complex.I * (minkowskiInner (p 0) (x 0) : ℂ))
    have h_H_eq : (fun q' : Fin 1 → Fin 4 → ℝ =>
          G ((2 * Real.pi) • q') *
            Complex.exp (2 * Real.pi * Complex.I *
              (∑ k : Fin 1, minkowskiInner (q' k) (x k) : ℝ))) =
        fun q' => H ((2 * Real.pi) • q') := by
      ext q'
      dsimp [H]
      congr 2
      rw [Fin.sum_univ_one]
      simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h_H_eq]
    have h_sc := Measure.integral_comp_smul_of_nonneg (μ := volume) H (2 * Real.pi)
      (hR := (by positivity : 0 ≤ 2 * Real.pi))
    have h_finrank : Module.finrank ℝ (Fin 1 → Fin 4 → ℝ) = 4 := by
      rw [(piSpaceEquiv 1).toLinearEquiv.finrank_eq]
      simp
    rw [h_finrank] at h_sc
    rw [h_sc]
    simp only [Complex.real_smul, inv_pow]
    push_cast
    rfl
  rw [h_smul_int]
  refine congrArg ((((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) * ·) ?_
  have h_neg : (∫ p : Fin 1 → Fin 4 → ℝ,
        G p * Complex.exp (Complex.I * (minkowskiInner (p 0) (x 0) : ℂ))) =
      ∫ p : Fin 1 → Fin 4 → ℝ,
        G (-p) * Complex.exp (Complex.I * (minkowskiInner ((-p) 0) (x 0) : ℂ)) :=
    (integral_neg_eq_self (μ := volume)
      (fun p : Fin 1 → Fin 4 → ℝ =>
        G p * Complex.exp (Complex.I * (minkowskiInner (p 0) (x 0) : ℂ)))).symm
  rw [h_neg]
  let eu := (MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)).symm
  have h_mp := (volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)).symm
  refine Eq.trans (h_mp.integral_comp eu.measurableEmbedding
    (fun p : Fin 1 → Fin 4 → ℝ =>
      G (-p) * Complex.exp (Complex.I * (minkowskiInner ((-p) 0) (x 0) : ℂ)))).symm ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  have h_eu_val : ((MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)).symm q) =
      fun _ : Fin 1 => q := rfl
  rw [h_eu_val]
  have h_m : minkowskiInner (-q) (x 0) = -minkowskiInner q (x 0) := by
    simp only [minkowskiInner_explicit, Pi.neg_apply]
    ring
  refine congrArg (G (-fun _ : Fin 1 => q) * ·) ?_
  change Complex.exp (Complex.I * (minkowskiInner (-q) (x 0) : ℂ)) =
    Complex.exp (-(Complex.I * (minkowskiInner q (x 0) : ℂ)))
  rw [h_m]
  simp only [Complex.ofReal_neg, mul_neg]

def minkMetricSign : Fin 4 → ℝ
  | 0 => 1
  | _ => -1

lemma minkowskiInner_single_right (q : Fin 4 → ℝ) (μ : Fin 4) :
    minkowskiInner q (Pi.single μ 1) = minkMetricSign μ * q μ := by
  rw [minkowskiInner_explicit]
  fin_cases μ <;> simp [minkMetricSign]

def momCoordBaseStep (μ : Fin 4) (base : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) : ℂ :=
  (-Complex.I * ((minkMetricSign μ * q μ : ℝ) : ℂ)) * base q

lemma contDiff_momCoordBaseStep (μ : Fin 4) {base : (Fin 4 → ℝ) → ℂ}
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) :
    ContDiff ℝ (⊤ : ℕ∞) (momCoordBaseStep μ base) := by
  unfold momCoordBaseStep
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q μ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hq))).mul h_sm

lemma hasCompactSupport_momCoordBaseStep (μ : Fin 4) {base : (Fin 4 → ℝ) → ℂ}
    (h_supp : HasCompactSupport base) :
    HasCompactSupport (momCoordBaseStep μ base) := by
  change HasCompactSupport
    (fun q : Fin 4 → ℝ => (-Complex.I * ((minkMetricSign μ * q μ : ℝ) : ℂ)) * base q)
  exact h_supp.mul_left

lemma tsupport_momCoordBaseStep_subset (μ : Fin 4) (base : (Fin 4 → ℝ) → ℂ) :
    tsupport (momCoordBaseStep μ base) ⊆ tsupport base :=
  tsupport_mul_subset_right

def momCoordBase (α : List (Fin 4)) (base : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  α.foldl (fun acc μ => momCoordBaseStep μ acc) base

lemma contDiff_momCoordBase (α : List (Fin 4)) {base : (Fin 4 → ℝ) → ℂ}
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) :
    ContDiff ℝ (⊤ : ℕ∞) (momCoordBase α base) := by
  induction α generalizing base with
  | nil => exact h_sm
  | cons μ α ih => exact ih (contDiff_momCoordBaseStep μ h_sm)

lemma hasCompactSupport_momCoordBase (α : List (Fin 4)) {base : (Fin 4 → ℝ) → ℂ}
    (h_supp : HasCompactSupport base) :
    HasCompactSupport (momCoordBase α base) := by
  induction α generalizing base with
  | nil => exact h_supp
  | cons μ α ih => exact ih (hasCompactSupport_momCoordBaseStep μ h_supp)

lemma tsupport_momCoordBase_subset (α : List (Fin 4)) (base : (Fin 4 → ℝ) → ℂ) :
    tsupport (momCoordBase α base) ⊆ tsupport base := by
  induction α generalizing base with
  | nil => exact Set.Subset.rfl
  | cons μ α ih => exact (ih _).trans (tsupport_momCoordBaseStep_subset μ base)

def iterMinkCoordDeriv (α : List (Fin 4)) (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  α.foldl (fun acc μ => schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) acc) g

lemma schwartzDirDerivCLM_single_timeModTestFn {m : ℝ} (hm : 0 < m)
    {base : (Fin 4 → ℝ) → ℂ} (h_sm : ContDiff ℝ (⊤ : ℕ∞) base)
    (h_supp : HasCompactSupport base) (t : ℝ) (μ : Fin 4) :
    schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) (timeModTestFn m hm base h_sm h_supp t) =
      timeModTestFn m hm (momCoordBaseStep μ base) (contDiff_momCoordBaseStep μ h_sm)
        (hasCompactSupport_momCoordBaseStep μ h_supp) t := by
  apply minkowskiFourier_injective
  intro p
  have hp_eq : p = fun _ : Fin 1 => -(-(p 0)) := by
    ext i ν
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  rw [hp_eq, minkowskiFourier_schwartzDirDerivCLM, minkowskiFourier_timeModTestFn,
      minkowskiFourier_timeModTestFn]
  unfold timeModMomAmp momCoordBaseStep
  rw [Fin.sum_univ_one]
  have hs0 : minkSingleVec 1 0 μ 0 = Pi.single μ 1 := by
    ext ν
    simp [minkSingleVec]
  rw [hs0]
  have hm_neg2 : minkowskiInner (-(-(p 0))) (Pi.single μ 1) =
      -(minkowskiInner (-(p 0)) (Pi.single μ 1)) := by
    simp [minkowskiInner_explicit]
    ring
  rw [hm_neg2, minkowskiInner_single_right]
  push_cast
  ring

lemma iterMinkCoordDeriv_timeModTestFn {m : ℝ} (hm : 0 < m) (α : List (Fin 4))
    {base : (Fin 4 → ℝ) → ℂ} (h_sm : ContDiff ℝ (⊤ : ℕ∞) base)
    (h_supp : HasCompactSupport base) (t : ℝ) :
    iterMinkCoordDeriv α (timeModTestFn m hm base h_sm h_supp t) =
      timeModTestFn m hm (momCoordBase α base) (contDiff_momCoordBase α h_sm)
        (hasCompactSupport_momCoordBase α h_supp) t := by
  induction α generalizing base with
  | nil => rfl
  | cons μ α ih =>
    unfold iterMinkCoordDeriv momCoordBase
    simp only [List.foldl_cons]
    rw [schwartzDirDerivCLM_single_timeModTestFn]
    exact ih (contDiff_momCoordBaseStep μ h_sm) (hasCompactSupport_momCoordBaseStep μ h_supp)

lemma vec_one_eq_sum_minkSingleVec (v : Fin 1 → Fin 4 → ℝ) :
    v = ∑ μ : Fin 4, (v 0 μ) • minkSingleVec 1 0 μ := by
  ext i ν
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [Finset.sum_apply, Finset.sum_apply]
  have h_ite : (∑ μ : Fin 4, (v 0 μ • minkSingleVec 1 0 μ) 0 ν) =
      ∑ μ : Fin 4, if μ = ν then v 0 ν else 0 := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, minkSingleVec_apply, ↓reduceIte]
    by_cases hμ : ν = μ
    · subst hμ; simp
    · have hμ' : μ ≠ ν := fun h => hμ h.symm
      simp [hμ, hμ']
  rw [h_ite, Finset.sum_ite_eq']
  simp

lemma natCast_le_top_enat_coe (i : ℕ) :
    (i : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma top_enat_coe_add_one_le :
    ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

lemma norm_iteratedFDeriv_apply_le_sum_iterMinkCoordDeriv
    (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (k : ℕ)
    (x : Fin 1 → Fin 4 → ℝ) (m_v : Fin k → (Fin 1 → Fin 4 → ℝ)) :
    ‖iteratedFDeriv ℝ k (g : (Fin 1 → Fin 4 → ℝ) → ℂ) x m_v‖ ≤
      (∑ α : Fin k → Fin 4, ‖(iterMinkCoordDeriv (List.ofFn α) g) x‖) *
        ∏ i : Fin k, ‖m_v i‖ := by
  induction k generalizing g with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    have h_list : ∀ α : Fin 0 → Fin 4, List.ofFn α = [] := fun α => by simp
    rw [Finset.univ_unique, Finset.sum_singleton, h_list]
    simp [iterMinkCoordDeriv]
  | succ k ih =>
    rw [iteratedFDeriv_succ_apply_right]
    let v : Fin 1 → Fin 4 → ℝ := m_v (Fin.last k)
    let L_v : ((Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ v
    have h_comm : (iteratedFDeriv ℝ k (fderiv ℝ (g : (Fin 1 → Fin 4 → ℝ) → ℂ)) x
          (Fin.init m_v)) v =
        iteratedFDeriv ℝ k (L_v ∘ fderiv ℝ (g : (Fin 1 → Fin 4 → ℝ) → ℂ)) x
          (Fin.init m_v) := by
      have h_fcd : ContDiff ℝ (k : ℕ) (fderiv ℝ (g : (Fin 1 → Fin 4 → ℝ) → ℂ)) :=
        ((g.smooth (k + 1)).fderiv_right (by simp))
      change L_v _ = _
      rw [L_v.iteratedFDeriv_comp_left h_fcd.contDiffAt le_rfl]
      rfl
    rw [h_comm]
    have h_lin_fn : (L_v ∘ fderiv ℝ (g : (Fin 1 → Fin 4 → ℝ) → ℂ)) =
        fun y : Fin 1 → Fin 4 → ℝ => ∑ μ : Fin 4, (v 0 μ) •
          ((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
            (Fin 1 → Fin 4 → ℝ) → ℂ) y) := by
      ext y
      simp only [Function.comp_def, L_v, ContinuousLinearMap.apply_apply]
      conv_lhs => rw [vec_one_eq_sum_minkSingleVec v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, schwartzDirDerivCLM_apply]
    have h_diff_each : ∀ μ : Fin 4, ContDiff ℝ k
        (fun y : Fin 1 → Fin 4 → ℝ => (v 0 μ) •
          ((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
            (Fin 1 → Fin 4 → ℝ) → ℂ) y)) := by
      intro μ
      exact ContDiff.const_smul (v 0 μ)
        (((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g).smooth (⊤ : ℕ∞)).of_le
          (natCast_le_top_enat_coe k))
    have h_sum_eval : iteratedFDeriv ℝ k (L_v ∘ fderiv ℝ (g : (Fin 1 → Fin 4 → ℝ) → ℂ)) x =
        ∑ μ : Fin 4, iteratedFDeriv ℝ k
          (fun y : Fin 1 → Fin 4 → ℝ => (v 0 μ) •
            ((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
              (Fin 1 → Fin 4 → ℝ) → ℂ) y)) x := by
      rw [h_lin_fn, iteratedFDeriv_sum (fun μ _ => h_diff_each μ), Finset.sum_apply]
    rw [h_sum_eval]
    simp only [_root_.sum_apply]
    calc ‖∑ μ : Fin 4, iteratedFDeriv ℝ k
            (fun y => (v 0 μ) • ((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
              (Fin 1 → Fin 4 → ℝ) → ℂ) y)) x (Fin.init m_v)‖
        ≤ ∑ μ : Fin 4, ‖iteratedFDeriv ℝ k
            (fun y => (v 0 μ) • ((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
              (Fin 1 → Fin 4 → ℝ) → ℂ) y)) x (Fin.init m_v)‖ := norm_sum_le _ _
      _ = ∑ μ : Fin 4, |v 0 μ| *
            ‖iteratedFDeriv ℝ k
              (schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
                (Fin 1 → Fin 4 → ℝ) → ℂ) x (Fin.init m_v)‖ := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            have h_cd_mu : ContDiffAt ℝ k
                ((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g :
                  (Fin 1 → Fin 4 → ℝ) → ℂ)) x :=
              (((schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g).smooth (⊤ : ℕ∞)).of_le
                (natCast_le_top_enat_coe k)).contDiffAt
            change ‖iteratedFDeriv ℝ k ((v 0 μ) • (schwartzDirDerivCLM 1
              (minkSingleVec 1 0 μ) g : (Fin 1 → Fin 4 → ℝ) → ℂ)) x (Fin.init m_v)‖ = _
            rw [iteratedFDeriv_const_smul_apply h_cd_mu, _root_.smul_apply,
              norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ μ : Fin 4, ‖v‖ *
            ((∑ β : Fin k → Fin 4,
              ‖(iterMinkCoordDeriv (List.ofFn β)
                (schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g)) x‖) *
              ∏ i : Fin k, ‖Fin.init m_v i‖) := by
            refine Finset.sum_le_sum fun μ _ => ?_
            have hv0 : |v 0 μ| ≤ ‖v‖ :=
              (Real.norm_eq_abs (v 0 μ) ▸ norm_le_pi_norm (v 0) μ).trans (norm_le_pi_norm v 0)
            exact mul_le_mul hv0
              (ih (schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g) (Fin.init m_v))
              (norm_nonneg _) (norm_nonneg v)
      _ = (∑ μ : Fin 4, ∑ β : Fin k → Fin 4,
            ‖(iterMinkCoordDeriv (μ :: List.ofFn β) g) x‖) *
            ((∏ i : Fin k, ‖Fin.init m_v i‖) * ‖v‖) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_mul]
            have h_fold : ∀ β : Fin k → Fin 4,
                iterMinkCoordDeriv (μ :: List.ofFn β) g =
                  iterMinkCoordDeriv (List.ofFn β)
                    (schwartzDirDerivCLM 1 (minkSingleVec 1 0 μ) g) :=
              fun _ => rfl
            simp_rw [h_fold]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
      _ = (∑ α : Fin (k + 1) → Fin 4, ‖(iterMinkCoordDeriv (List.ofFn α) g) x‖) *
            ∏ i : Fin (k + 1), ‖m_v i‖ := by
            have h_prod : (∏ i : Fin k, ‖Fin.init m_v i‖) * ‖v‖ = ∏ i : Fin (k + 1), ‖m_v i‖ := by
              rw [Fin.prod_univ_castSucc]
              rfl
            have h_sum_eq : (∑ α : Fin (k + 1) → Fin 4,
                  ‖(iterMinkCoordDeriv (List.ofFn α) g) x‖) =
                ∑ μ : Fin 4, ∑ β : Fin k → Fin 4,
                  ‖(iterMinkCoordDeriv (μ :: List.ofFn β) g) x‖ := by
              rw [← Fintype.sum_prod_type']
              refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 4)).symm _ _
                fun α => ?_
              have h_cons : List.ofFn α = List.ofFn (Fin.cons (α 0) (fun i => α i.succ)) := by
                congr 1
                ext i
                refine Fin.cases rfl (fun j => rfl) i
              rw [h_cons, List.ofFn_succ]
              rfl
            rw [h_prod, h_sum_eq]

lemma norm_iteratedFDeriv_le_sum_iterMinkCoordDeriv
    (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (k : ℕ) (x : Fin 1 → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ k (g : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ ≤
      ∑ α : Fin k → Fin 4, ‖(iterMinkCoordDeriv (List.ofFn α) g) x‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun m_v => norm_iteratedFDeriv_apply_le_sum_iterMinkCoordDeriv g k x m_v

lemma exists_smoothCutoff_compact_nhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K₀ : Set E) (hK₀ : IsCompact K₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      (∀ q : E, 0 ≤ b q ∧ b q ≤ 1) ∧
      (∀ q ∈ K₀, b q = 1) ∧
      (∀ q ∈ tsupport b, ∃ c ∈ K₀, dist q c ≤ 2 * δ / 3) := by
  classical
  have hcov : K₀ ⊆ ⋃ c : K₀, Metric.ball c.1 (δ / 3) :=
    fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs_cov⟩ := hK₀.elim_finite_subcover
    (fun c : K₀ => Metric.ball c.1 (δ / 3)) (fun _ => Metric.isOpen_ball) hcov
  let mkBump : ContDiffBump (0 : E) := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  let bumpAt : E → E → ℝ := fun c q => mkBump (q - c)
  have h_bump_cd : ∀ c : E, ContDiff ℝ (⊤ : ℕ∞) (bumpAt c) := fun c =>
    mkBump.contDiff.comp (contDiff_id.sub contDiff_const)
  let b : E → ℝ := fun q => 1 - ∏ c ∈ s, (1 - bumpAt c.1 q)
  have h_prod_cd : ∀ s' : Finset K₀,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : E => ∏ c ∈ s', (1 - bumpAt c.1 q)) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s'' ha ih =>
      have h_eq : (fun q : E => ∏ c ∈ insert a s'', (1 - bumpAt c.1 q)) =
          fun q => (1 - bumpAt a.1 q) * ∏ c ∈ s'', (1 - bumpAt c.1 q) := by
        ext q
        exact Finset.prod_insert ha
      rw [h_eq]
      exact (contDiff_const.sub (h_bump_cd a.1)).mul ih
  have h_b_cd : ContDiff ℝ (⊤ : ℕ∞) b := contDiff_const.sub (h_prod_cd s)
  have h_b_bounds : ∀ q : E, 0 ≤ b q ∧ b q ≤ 1 := by
    intro q
    have h_factor_nn : ∀ c ∈ s, 0 ≤ 1 - bumpAt c.1 q := fun c _ => by
      linarith [mkBump.le_one (x := q - c.1)]
    have h_factor_le : ∀ c ∈ s, 1 - bumpAt c.1 q ≤ 1 := fun c _ => by
      linarith [mkBump.nonneg (x := q - c.1)]
    have h_prod_nn : 0 ≤ ∏ c ∈ s, (1 - bumpAt c.1 q) := Finset.prod_nonneg h_factor_nn
    have h_prod_le : (∏ c ∈ s, (1 - bumpAt c.1 q)) ≤ 1 :=
      Finset.prod_le_one₀ h_factor_nn h_factor_le
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have h_b_one : ∀ q ∈ K₀, b q = 1 := by
    intro q hq
    have hq_u := hs_cov hq
    simp only [Set.mem_iUnion, exists_prop] at hq_u
    rcases hq_u with ⟨c, hc_s, hq_ball⟩
    have hc_one : bumpAt c.1 q = 1 := by
      refine mkBump.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hq_ball.le
    have h_prod0 : (∏ c' ∈ s, (1 - bumpAt c'.1 q)) = 0 :=
      Finset.prod_eq_zero hc_s (by rw [hc_one, sub_self])
    dsimp [b]
    rw [h_prod0, sub_zero]
  let K_ext : Set E := ⋃ c ∈ s, Metric.closedBall c.1 (2 * δ / 3)
  have hK_ext_compact : IsCompact K_ext :=
    s.isCompact_biUnion fun c _ => isCompact_closedBall c.1 (2 * δ / 3)
  have hK_ext_closed : IsClosed K_ext := hK_ext_compact.isClosed
  have h_supp_sub : Function.support b ⊆ K_ext := by
    intro q hq
    by_contra hnot
    have h_all : ∀ c ∈ s, bumpAt c.1 q = 0 := by
      intro c hc
      have h_nb : q ∉ Metric.closedBall c.1 (2 * δ / 3) :=
        fun hmem => hnot (Set.mem_biUnion hc hmem)
      rw [Metric.mem_closedBall, not_le] at h_nb
      refine mkBump.zero_of_le_dist ?_
      rw [dist_zero_right, ← dist_eq_norm]
      exact h_nb.le
    have h_prod1 : (∏ c ∈ s, (1 - bumpAt c.1 q)) = 1 :=
      Finset.prod_eq_one fun c hc => by rw [h_all c hc, sub_zero]
    exact hq (by dsimp [b]; rw [h_prod1, sub_self])
  have h_tsupp_sub : tsupport b ⊆ K_ext := closure_minimal h_supp_sub hK_ext_closed
  have h_b_supp : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact hK_ext_compact h_supp_sub
  refine ⟨b, h_b_cd, h_b_supp, h_b_bounds, h_b_one, fun q hq => ?_⟩
  have hmem := h_tsupp_sub hq
  simp only [K_ext, Set.mem_iUnion, exists_prop] at hmem
  rcases hmem with ⟨c, _, hq_ball⟩
  exact ⟨c.1, c.2, hq_ball⟩

def hrPhase (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  minkowskiInner q x0 - (q 0 - massShellEnergy m (spatialPart q)) * t

def expHrPhase (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (hrPhase m x0 t q : ℂ)))

lemma norm_expHrPhase (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (q : Fin 4 → ℝ) :
    ‖expHrPhase m x0 t q‖ = 1 := by
  unfold expHrPhase
  have h_eq : -(Complex.I * (hrPhase m x0 t q : ℂ)) =
      ((-hrPhase m x0 t q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h_eq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma contDiff_hrPhase {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hrPhase m x0 t) := by
  unfold hrPhase
  have hc : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => q μ) :=
    fun μ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have hmink : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => minkowskiInner q x0) := by
    have heq : (fun q : Fin 4 → ℝ => minkowskiInner q x0) =
        fun q => q 0 * x0 0 - q 1 * x0 1 - q 2 * x0 2 - q 3 * x0 3 := by
      ext q
      rw [minkowskiInner_explicit]
    rw [heq]
    exact ((((hc 0).mul contDiff_const).sub ((hc 1).mul contDiff_const)).sub
      ((hc 2).mul contDiff_const)).sub ((hc 3).mul contDiff_const)
  have hce : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => massShellEnergy m (spatialPart q)) :=
    (contDiff_massShellEnergy hm).comp contDiff_spatialPart
  exact hmink.sub (((hc 0).sub hce).mul contDiff_const)

lemma contDiff_expHrPhase {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (expHrPhase m x0 t) := by
  unfold expHrPhase
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_hrPhase hm x0 t))).neg)

lemma timeModTestFn_apply (m : ℝ) (hm : 0 < m) (u : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u) (t : ℝ)
    (x : Fin 1 → Fin 4 → ℝ) :
    (timeModTestFn m hm u h_sm h_supp t) x =
      (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) *
        ∫ q : Fin 4 → ℝ, u q * expHrPhase m (x 0) t q := by
  unfold timeModTestFn
  rw [invMinkowskiFourierCLM_one_apply]
  refine congrArg ((((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [timeModMomSchwartz_apply]
  simp only [neg_neg, timeModMomAmp, expHrPhase, hrPhase, mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

def hrPhaseGrad (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ
  | 0, _ => x0 0 - t
  | 1, q => velocityVec m (spatialPart q) 0 * t - x0 1
  | 2, q => velocityVec m (spatialPart q) 1 * t - x0 2
  | 3, q => velocityVec m (spatialPart q) 2 * t - x0 3

def spacetimeScale (x0 : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  1 + |t| + |x0 0| + ‖spatialPart x0‖

lemma one_le_spacetimeScale (x0 : Fin 4 → ℝ) (t : ℝ) :
    1 ≤ spacetimeScale x0 t := by
  unfold spacetimeScale
  linarith [abs_nonneg t, abs_nonneg (x0 0), norm_nonneg (spatialPart x0)]

lemma spacetimeScale_pos (x0 : Fin 4 → ℝ) (t : ℝ) :
    0 < spacetimeScale x0 t :=
  lt_of_lt_of_le zero_lt_one (one_le_spacetimeScale x0 t)

def normPhaseGrad (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (μ : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  (spacetimeScale x0 t)⁻¹ * hrPhaseGrad m x0 t μ q

lemma hrPhaseGrad_eq_scale_mul_normPhaseGrad (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ)
    (μ : Fin 4) (q : Fin 4 → ℝ) :
    hrPhaseGrad m x0 t μ q = spacetimeScale x0 t * normPhaseGrad m x0 t μ q := by
  unfold normPhaseGrad
  have hs : spacetimeScale x0 t ≠ 0 := (spacetimeScale_pos x0 t).ne'
  field_simp [hs]

lemma abs_hrPhaseGrad_le_spacetimeScale {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    (μ : Fin 4) (q : Fin 4 → ℝ) :
    |hrPhaseGrad m x0 t μ q| ≤ spacetimeScale x0 t := by
  unfold spacetimeScale
  fin_cases μ
  · change |x0 0 - t| ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖
    calc |x0 0 - t| ≤ |x0 0| + |t| := abs_sub _ _
      _ ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖ := by linarith [norm_nonneg (spatialPart x0)]
  · change |velocityVec m (spatialPart q) 0 * t - x0 1| ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖
    have hv : |velocityVec m (spatialPart q) 0| ≤ 1 :=
      (abs_velocityVec_apply_lt_one hm (spatialPart q) 0).le
    have hx : |x0 1| ≤ ‖spatialPart x0‖ := by
      simpa [Real.norm_eq_abs, spatialPart] using norm_le_pi_norm (spatialPart x0) 0
    calc |velocityVec m (spatialPart q) 0 * t - x0 1|
        ≤ |velocityVec m (spatialPart q) 0 * t| + |x0 1| := abs_sub _ _
      _ = |velocityVec m (spatialPart q) 0| * |t| + |x0 1| := by rw [abs_mul]
      _ ≤ 1 * |t| + ‖spatialPart x0‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg t)) hx
      _ ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖ := by linarith [abs_nonneg (x0 0)]
  · change |velocityVec m (spatialPart q) 1 * t - x0 2| ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖
    have hv : |velocityVec m (spatialPart q) 1| ≤ 1 :=
      (abs_velocityVec_apply_lt_one hm (spatialPart q) 1).le
    have hx : |x0 2| ≤ ‖spatialPart x0‖ := by
      simpa [Real.norm_eq_abs, spatialPart] using norm_le_pi_norm (spatialPart x0) 1
    calc |velocityVec m (spatialPart q) 1 * t - x0 2|
        ≤ |velocityVec m (spatialPart q) 1 * t| + |x0 2| := abs_sub _ _
      _ = |velocityVec m (spatialPart q) 1| * |t| + |x0 2| := by rw [abs_mul]
      _ ≤ 1 * |t| + ‖spatialPart x0‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg t)) hx
      _ ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖ := by linarith [abs_nonneg (x0 0)]
  · change |velocityVec m (spatialPart q) 2 * t - x0 3| ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖
    have hv : |velocityVec m (spatialPart q) 2| ≤ 1 :=
      (abs_velocityVec_apply_lt_one hm (spatialPart q) 2).le
    have hx : |x0 3| ≤ ‖spatialPart x0‖ := by
      simpa [Real.norm_eq_abs, spatialPart] using norm_le_pi_norm (spatialPart x0) 2
    calc |velocityVec m (spatialPart q) 2 * t - x0 3|
        ≤ |velocityVec m (spatialPart q) 2 * t| + |x0 3| := abs_sub _ _
      _ = |velocityVec m (spatialPart q) 2| * |t| + |x0 3| := by rw [abs_mul]
      _ ≤ 1 * |t| + ‖spatialPart x0‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg t)) hx
      _ ≤ 1 + |t| + |x0 0| + ‖spatialPart x0‖ := by linarith [abs_nonneg (x0 0)]

lemma abs_normPhaseGrad_le_one {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    (μ : Fin 4) (q : Fin 4 → ℝ) :
    |normPhaseGrad m x0 t μ q| ≤ 1 := by
  unfold normPhaseGrad
  have hs : 0 < spacetimeScale x0 t := spacetimeScale_pos x0 t
  rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_one₀ hs]
  exact abs_hrPhaseGrad_le_spacetimeScale hm x0 t μ q

lemma contDiff_normPhaseGrad {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ) (μ : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (normPhaseGrad m x0 t μ) := by
  unfold normPhaseGrad
  refine contDiff_const.mul ?_
  fin_cases μ
  · exact contDiff_const
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.comp
      ((contDiff_velocityVec hm).comp contDiff_spatialPart)).mul contDiff_const).sub contDiff_const
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.comp
      ((contDiff_velocityVec hm).comp contDiff_spatialPart)).mul contDiff_const).sub contDiff_const
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.comp
      ((contDiff_velocityVec hm).comp contDiff_spatialPart)).mul contDiff_const).sub contDiff_const

lemma hasDerivAt_hrPhase_single {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    (μ : Fin 4) (q : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single μ 1))
      (hrPhaseGrad m x0 t μ q) 0 := by
  fin_cases μ
  · change HasDerivAt (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 0 1))
      (hrPhaseGrad m x0 t 0 q) 0
    have h_eq : (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 0 1)) =
        fun s => hrPhase m x0 t q + s * (x0 0 - t) := by
      ext s
      have hsp : spatialPart (q + s • Pi.single 0 1) = spatialPart q := by
        ext j
        fin_cases j <;> simp [spatialPart]
      unfold hrPhase
      rw [hsp, minkowskiInner_explicit, minkowskiInner_explicit]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, mul_one]
      ring
    rw [h_eq]
    dsimp [hrPhaseGrad]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x0 0 - t)).const_add (hrPhase m x0 t q)
  · change HasDerivAt (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 1 1))
      (hrPhaseGrad m x0 t 1 q) 0
    have hsp : ∀ s : ℝ, spatialPart (q + s • Pi.single 1 1) =
        spatialPart q + s • Pi.single 0 1 := by
      intro s
      ext j
      fin_cases j <;> simp [spatialPart]
    have h_line : HasDerivAt (fun s : ℝ => spatialPart q + s • Pi.single (0 : Fin 3) (1 : ℝ))
        (Pi.single (0 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 3) (1 : ℝ))).const_add
        (spatialPart q)
    have h_mf : HasFDerivAt (massShellEnergy m) (massShellEnergyDerivCLM m (spatialPart q))
        (spatialPart q + (0 : ℝ) • Pi.single (0 : Fin 3) 1) := by
      simpa using hasFDerivAt_massShellEnergy hm (spatialPart q)
    have h_en := h_mf.comp_hasDerivAt 0 h_line
    have hd_en : massShellEnergyDerivCLM m (spatialPart q) (Pi.single 0 1) =
        velocityVec m (spatialPart q) 0 := by
      simp [massShellEnergyDerivCLM, velocityVec, spatialPart]
    rw [hd_en] at h_en
    have h_eq : (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 1 1)) =
        fun s => (minkowskiInner q x0 - q 0 * t) +
          (t * massShellEnergy m (spatialPart q + s • Pi.single 0 1) - s * x0 1) := by
      ext s
      unfold hrPhase
      rw [hsp s, minkowskiInner_explicit]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one]
      rw [minkowskiInner_explicit]
      ring
    rw [h_eq]
    have hd_all := ((h_en.const_mul t).sub ((hasDerivAt_id (0 : ℝ)).mul_const (x0 1))).const_add
      (minkowskiInner q x0 - q 0 * t)
    refine hd_all.congr_deriv ?_
    change t * velocityVec m (spatialPart q) 0 - 1 * x0 1 = hrPhaseGrad m x0 t 1 q
    dsimp [hrPhaseGrad]
    ring
  · change HasDerivAt (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 2 1))
      (hrPhaseGrad m x0 t 2 q) 0
    have hsp : ∀ s : ℝ, spatialPart (q + s • Pi.single 2 1) =
        spatialPart q + s • Pi.single 1 1 := by
      intro s
      ext j
      fin_cases j <;> simp [spatialPart]
    have h_line : HasDerivAt (fun s : ℝ => spatialPart q + s • Pi.single (1 : Fin 3) (1 : ℝ))
        (Pi.single (1 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (1 : Fin 3) (1 : ℝ))).const_add
        (spatialPart q)
    have h_mf : HasFDerivAt (massShellEnergy m) (massShellEnergyDerivCLM m (spatialPart q))
        (spatialPart q + (0 : ℝ) • Pi.single (1 : Fin 3) 1) := by
      simpa using hasFDerivAt_massShellEnergy hm (spatialPart q)
    have h_en := h_mf.comp_hasDerivAt 0 h_line
    have hd_en : massShellEnergyDerivCLM m (spatialPart q) (Pi.single 1 1) =
        velocityVec m (spatialPart q) 1 := by
      simp [massShellEnergyDerivCLM, velocityVec, spatialPart]
    rw [hd_en] at h_en
    have h_eq : (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 2 1)) =
        fun s => (minkowskiInner q x0 - q 0 * t) +
          (t * massShellEnergy m (spatialPart q + s • Pi.single 1 1) - s * x0 2) := by
      ext s
      unfold hrPhase
      rw [hsp s, minkowskiInner_explicit]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one]
      rw [minkowskiInner_explicit]
      ring
    rw [h_eq]
    have hd_all := ((h_en.const_mul t).sub ((hasDerivAt_id (0 : ℝ)).mul_const (x0 2))).const_add
      (minkowskiInner q x0 - q 0 * t)
    refine hd_all.congr_deriv ?_
    change t * velocityVec m (spatialPart q) 1 - 1 * x0 2 = hrPhaseGrad m x0 t 2 q
    dsimp [hrPhaseGrad]
    ring
  · change HasDerivAt (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 3 1))
      (hrPhaseGrad m x0 t 3 q) 0
    have hsp : ∀ s : ℝ, spatialPart (q + s • Pi.single 3 1) =
        spatialPart q + s • Pi.single 2 1 := by
      intro s
      ext j
      fin_cases j <;> simp [spatialPart]
    have h_line : HasDerivAt (fun s : ℝ => spatialPart q + s • Pi.single (2 : Fin 3) (1 : ℝ))
        (Pi.single (2 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (2 : Fin 3) (1 : ℝ))).const_add
        (spatialPart q)
    have h_mf : HasFDerivAt (massShellEnergy m) (massShellEnergyDerivCLM m (spatialPart q))
        (spatialPart q + (0 : ℝ) • Pi.single (2 : Fin 3) 1) := by
      simpa using hasFDerivAt_massShellEnergy hm (spatialPart q)
    have h_en := h_mf.comp_hasDerivAt 0 h_line
    have hd_en : massShellEnergyDerivCLM m (spatialPart q) (Pi.single 2 1) =
        velocityVec m (spatialPart q) 2 := by
      simp [massShellEnergyDerivCLM, velocityVec, spatialPart]
    rw [hd_en] at h_en
    have h_eq : (fun s : ℝ => hrPhase m x0 t (q + s • Pi.single 3 1)) =
        fun s => (minkowskiInner q x0 - q 0 * t) +
          (t * massShellEnergy m (spatialPart q + s • Pi.single 2 1) - s * x0 3) := by
      ext s
      unfold hrPhase
      rw [hsp s, minkowskiInner_explicit]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one]
      rw [minkowskiInner_explicit]
      ring
    rw [h_eq]
    have hd_all := ((h_en.const_mul t).sub ((hasDerivAt_id (0 : ℝ)).mul_const (x0 3))).const_add
      (minkowskiInner q x0 - q 0 * t)
    refine hd_all.congr_deriv ?_
    change t * velocityVec m (spatialPart q) 2 - 1 * x0 3 = hrPhaseGrad m x0 t 3 q
    dsimp [hrPhaseGrad]
    ring

def smoothClampPos (c y : ℝ) : ℝ :=
  Real.smoothTransition ((2 / c) * y - 1) * y +
    (1 - Real.smoothTransition ((2 / c) * y - 1)) * (c / 2)

def smoothInv (c y : ℝ) : ℝ :=
  (smoothClampPos c y)⁻¹

lemma contDiff_smoothClampPos (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothClampPos c) := by
  unfold smoothClampPos
  have htr : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.smoothTransition ((2 / c) * y - 1)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (htr.mul contDiff_id).add ((contDiff_const.sub htr).mul contDiff_const)

lemma half_le_smoothClampPos {c : ℝ} (hc : 0 < c) (y : ℝ) :
    c / 2 ≤ smoothClampPos c y := by
  unfold smoothClampPos
  set w : ℝ := Real.smoothTransition ((2 / c) * y - 1)
  have hw0 : 0 ≤ w := Real.smoothTransition.nonneg _
  have hw1 : w ≤ 1 := Real.smoothTransition.le_one _
  by_cases hy : y ≤ c / 2
  · have harg : (2 / c) * y - 1 ≤ 0 := by
      have h1 : (2 / c) * y ≤ (2 / c) * (c / 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      have h2 : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
      linarith
    have hw_z : w = 0 := Real.smoothTransition.zero_of_nonpos harg
    rw [hw_z]
    ring_nf
    exact le_rfl
  · have hy' : c / 2 ≤ y := (not_le.mp hy).le
    calc c / 2 = w * (c / 2) + (1 - w) * (c / 2) := by ring
      _ ≤ w * y + (1 - w) * (c / 2) := by
          linarith [mul_le_mul_of_nonneg_left hy' hw0]

lemma contDiff_smoothInv {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothInv c) := by
  unfold smoothInv
  refine (contDiff_smoothClampPos c).inv fun y => ?_
  have hpos : 0 < c / 2 := half_pos hc
  exact (hpos.trans_le (half_le_smoothClampPos hc y)).ne'

lemma smoothInv_eq_inv_of_le {c y : ℝ} (hc : 0 < c) (hy : c ≤ y) :
    smoothInv c y = y⁻¹ := by
  unfold smoothInv smoothClampPos
  have harg : 1 ≤ (2 / c) * y - 1 := by
    have h1 : (2 / c) * c ≤ (2 / c) * y := mul_le_mul_of_nonneg_left hy (by positivity)
    have h2 : (2 / c) * c = 2 := by field_simp [hc.ne']
    linarith
  rw [Real.smoothTransition.one_of_one_le harg]
  ring_nf

def regDenom (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (b_K : (Fin 4 → ℝ) → ℝ)
    (q : Fin 4 → ℝ) : ℝ :=
  (∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2) + (1 - b_K q) ^ 2

lemma contDiff_regDenom {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K) :
    ContDiff ℝ (⊤ : ℕ∞) (regDenom m x0 t b_K) := by
  unfold regDenom
  have h0 : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Fin 4 → ℝ => ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2) := by
    simp_rw [Fin.sum_univ_four]
    exact ((((contDiff_normPhaseGrad hm x0 t 0).pow 2).add
      ((contDiff_normPhaseGrad hm x0 t 1).pow 2)).add
      ((contDiff_normPhaseGrad hm x0 t 2).pow 2)).add
      ((contDiff_normPhaseGrad hm x0 t 3).pow 2)
  exact h0.add ((contDiff_const.sub hb_cd).pow 2)

lemma regDenom_bounds {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_bd : ∀ q, 0 ≤ b_K q ∧ b_K q ≤ 1)
    {c₀ : ℝ}
    (h_nonstat : ∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2)
    (q : Fin 4 → ℝ) :
    min (c₀ ^ 2) (1 / 4) ≤ regDenom m x0 t b_K q ∧ regDenom m x0 t b_K q ≤ 5 := by
  have h_top : regDenom m x0 t b_K q ≤ 5 := by
    unfold regDenom
    have h_each : ∀ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2 ≤ 1 := fun μ => by
      have ha := abs_normPhaseGrad_le_one hm x0 t μ q
      rw [← sq_abs]
      nlinarith [abs_nonneg (normPhaseGrad m x0 t μ q)]
    have h_sum : ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2 ≤ 4 := by
      have := Finset.sum_le_sum (fun μ (_ : μ ∈ Finset.univ) => h_each μ)
      simpa using this
    have hb_sq : (1 - b_K q) ^ 2 ≤ 1 := by
      rcases hb_bd q with ⟨h0, h1⟩
      nlinarith
    linarith
  have h_bot : min (c₀ ^ 2) (1 / 4) ≤ regDenom m x0 t b_K q := by
    unfold regDenom
    by_cases hbq : b_K q ≤ 1 / 2
    · have h1 : (1 / 4 : ℝ) ≤ (1 - b_K q) ^ 2 := by nlinarith
      have h2 : 0 ≤ ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (min_le_right _ _).trans (by linarith)
    · have hbq_pos : 0 < b_K q := by linarith [not_le.mp hbq]
      have hq_mem : q ∈ tsupport b_K := subset_tsupport _ (Function.mem_support.mpr hbq_pos.ne')
      have h_ns := h_nonstat q hq_mem
      exact (min_le_left _ _).trans (le_add_of_le_of_nonneg h_ns (sq_nonneg _))
  exact ⟨h_bot, h_top⟩

def ibpCoeff (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (b_K : (Fin 4 → ℝ) → ℝ)
    (c_min : ℝ) (μ : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  normPhaseGrad m x0 t μ q * smoothInv c_min (regDenom m x0 t b_K q)

def normIBPOp (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ) (b_K : (Fin 4 → ℝ) → ℝ)
    (c_min : ℝ) (v : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) : ℂ :=
  ∑ μ : Fin 4, fderiv ℝ (fun q' => ((ibpCoeff m x0 t b_K c_min μ q' : ℝ) : ℂ) * v q') q
    (Pi.single μ 1)

lemma contDiff_ibpCoeff {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K)
    {c_min : ℝ} (hc_min : 0 < c_min) (μ : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (ibpCoeff m x0 t b_K c_min μ) := by
  unfold ibpCoeff
  exact (contDiff_normPhaseGrad hm x0 t μ).mul
    ((contDiff_smoothInv hc_min).comp (contDiff_regDenom hm x0 t hb_cd))

lemma contDiff_normIBPOp {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K)
    {c_min : ℝ} (hc_min : 0 < c_min) {v : (Fin 4 → ℝ) → ℂ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (normIBPOp m x0 t b_K c_min v) := by
  unfold normIBPOp
  have h_each : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q =>
      fderiv ℝ (fun q' => ((ibpCoeff m x0 t b_K c_min μ q' : ℝ) : ℂ) * v q') q
        (Pi.single μ 1)) := by
    intro μ
    have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Fin 4 → ℝ =>
        ((ibpCoeff m x0 t b_K c_min μ q' : ℝ) : ℂ) * v q') :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_ibpCoeff hm x0 t hb_cd hc_min μ)).mul hv_cd
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))).contDiff.comp
      (hprod.fderiv_right top_enat_coe_add_one_le)
  simp_rw [Fin.sum_univ_four]
  exact (((h_each 0).add (h_each 1)).add (h_each 2)).add (h_each 3)

lemma tsupport_normIBPOp_subset (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ)
    (b_K : (Fin 4 → ℝ) → ℝ) (c_min : ℝ) (v : (Fin 4 → ℝ) → ℂ) :
    tsupport (normIBPOp m x0 t b_K c_min v) ⊆ tsupport v := by
  refine closure_minimal ?_ isClosed_closure
  intro q hq
  rw [Function.mem_support] at hq
  by_contra hnot
  have h_ev0 : v =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have h_all0 : ∀ μ : Fin 4,
      fderiv ℝ (fun q' => ((ibpCoeff m x0 t b_K c_min μ q' : ℝ) : ℂ) * v q') q
        (Pi.single μ 1) = 0 := by
    intro μ
    have h_fev : (fun q' : Fin 4 → ℝ => ((ibpCoeff m x0 t b_K c_min μ q' : ℝ) : ℂ) * v q') =ᶠ[𝓝 q]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [h_ev0] with q' hq'
      rw [hq', mul_zero]
    rw [h_fev.fderiv_eq]
    simp
  exact hq (by unfold normIBPOp; simp [h_all0])

lemma hasCompactSupport_normIBPOp (m : ℝ) (x0 : Fin 4 → ℝ) (t : ℝ)
    (b_K : (Fin 4 → ℝ) → ℝ) (c_min : ℝ) {v : (Fin 4 → ℝ) → ℂ}
    (hv_supp : HasCompactSupport v) :
    HasCompactSupport (normIBPOp m x0 t b_K c_min v) := by
  refine HasCompactSupport.of_support_subset_isCompact hv_supp.isCompact ?_
  exact subset_tsupport _ |>.trans (tsupport_normIBPOp_subset m x0 t b_K c_min v)

lemma integral_hrPhase_ibp_coord {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    (μ : Fin 4) {F : (Fin 4 → ℝ) → ℂ} (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : HasCompactSupport F) :
    (∫ q : Fin 4 → ℝ,
      (fderiv ℝ F q (Pi.single μ 1) +
        F q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ))) *
        expHrPhase m x0 t q) = 0 := by
  let e_μ : Fin 4 → ℝ := Pi.single μ 1
  let G : (Fin 4 → ℝ) → ℂ := fun q => F q * expHrPhase m x0 t q
  let φ : ℝ → ℂ := fun s => ∫ q : Fin 4 → ℝ, G (q + s • e_μ)
  have hφ_const : ∀ s : ℝ, φ s = φ 0 := fun s => by
    dsimp [φ]
    rw [MeasureTheory.integral_add_right_eq_self G (s • e_μ)]
    simp
  have hd_const : HasDerivAt φ 0 0 :=
    (hasDerivAt_const (0 : ℝ) (φ 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hφ_const)
  let H_der : (Fin 4 → ℝ) → ℂ := fun q =>
    (fderiv ℝ F q e_μ + F q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ))) *
      expHrPhase m x0 t q
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 4 → ℝ) |>.mp
    hF_supp.isCompact.isBounded
  let R' : ℝ := max R 0
  let B_big : Set (Fin 4 → ℝ) := Metric.closedBall 0 (R' + 1)
  have hB_comp : IsCompact B_big := isCompact_closedBall 0 (R' + 1)
  have hB_ne : B_big.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := hF_cd.mul (contDiff_expHrPhase hm x0 t)
  have hF'_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => fderiv ℝ F q e_μ) :=
    (ContinuousLinearMap.apply ℝ ℂ e_μ).contDiff.comp (hF_cd.fderiv_right top_enat_coe_add_one_le)
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H_der := by
    have h_gr : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => hrPhaseGrad m x0 t μ q) := by
      have h_eq : (fun q => hrPhaseGrad m x0 t μ q) =
          fun q => spacetimeScale x0 t * normPhaseGrad m x0 t μ q :=
        funext (hrPhaseGrad_eq_scale_mul_normPhaseGrad m x0 t μ)
      rw [h_eq]
      exact contDiff_const.mul (contDiff_normPhaseGrad hm x0 t μ)
    exact (hF'_cd.add (hF_cd.mul (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp h_gr)))).mul (contDiff_expHrPhase hm x0 t)
  obtain ⟨q_max, _, hq_max⟩ := hB_comp.exists_isMaxOn hB_ne
    (continuous_norm.comp hH_cd.continuous).continuousOn
  let M_bd : ℝ := ‖H_der q_max‖
  have hM_nn : 0 ≤ M_bd := norm_nonneg _
  let bound : (Fin 4 → ℝ) → ℝ := Set.indicator B_big (fun _ => M_bd)
  have h_bound_int : Integrable bound volume :=
    (integrableOn_const (hs := hB_comp.measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h_nhds : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hG_supp : HasCompactSupport G := hF_supp.mul_right
  have hd_int : HasDerivAt φ (∫ q : Fin 4 → ℝ, H_der q) 0 := by
    have hd0 : (∫ q : Fin 4 → ℝ, H_der q) = ∫ q : Fin 4 → ℝ, H_der (q + (0 : ℝ) • e_μ) := by
      simp
    rw [hd0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
      (F := fun s q => G (q + s • e_μ)) (F' := fun s q => H_der (q + s • e_μ))
      (bound := bound) h_nhds ?_ ?_ ?_ ?_ h_bound_int ?_).2
    · filter_upwards [h_nhds] with s _
      exact (hG_cd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · simpa using hG_cd.continuous.integrable_of_hasCompactSupport hG_supp
    · simp only [zero_smul, add_zero]
      exact hH_cd.continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun q s hs => ?_
      have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have he_norm : ‖e_μ‖ ≤ 1 := by
        dsimp [e_μ]
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro ν
        by_cases hν : ν = μ <;> simp [hν]
      by_cases hq_mem : q ∈ B_big
      · simp only [bound, Set.indicator_of_mem hq_mem]
        by_cases h_in : q + s • e_μ ∈ B_big
        · exact hq_max h_in
        · have h_not_supp : q + s • e_μ ∉ tsupport F := by
            intro hm
            have hb := hR hm
            rw [Metric.mem_ball, dist_zero_right] at hb
            exact h_in (Metric.mem_closedBall.mpr
              (by rw [dist_zero_right]; exact hb.le.trans (by linarith [le_max_left R 0])))
          have h_ev0 : F =ᶠ[𝓝 (q + s • e_μ)] (fun _ => (0 : ℂ)) :=
            notMem_tsupport_iff_eventuallyEq.mp h_not_supp
          have hF0 : F (q + s • e_μ) = 0 := h_ev0.self_of_nhds
          have hdF0 : fderiv ℝ F (q + s • e_μ) = 0 := by rw [h_ev0.fderiv_eq]; simp
          have hH0 : H_der (q + s • e_μ) = 0 := by simp [H_der, hF0, hdF0]
          rw [hH0, norm_zero]
          exact hM_nn
      · simp only [bound, Set.indicator_of_notMem hq_mem]
        have hq_gt : R' + 1 < ‖q‖ := by
          by_contra hle
          exact hq_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact not_lt.mp hle))
        have h_qs_gt : R' < ‖q + s • e_μ‖ := by
          have htri := norm_le_add_norm_add q (s • e_μ)
          have hsn : ‖s • e_μ‖ ≤ 1 / 2 := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |s| * ‖e_μ‖ ≤ (1 / 2) * 1 :=
                  mul_le_mul hs_abs he_norm (norm_nonneg _) (by norm_num)
              _ = 1 / 2 := mul_one _
          linarith
        have h_not_supp : q + s • e_μ ∉ tsupport F := by
          intro hm
          have hb := hR hm
          rw [Metric.mem_ball, dist_zero_right] at hb
          have := le_max_left R 0
          linarith
        have h_ev0 : F =ᶠ[𝓝 (q + s • e_μ)] (fun _ => (0 : ℂ)) :=
          notMem_tsupport_iff_eventuallyEq.mp h_not_supp
        have hF0 : F (q + s • e_μ) = 0 := h_ev0.self_of_nhds
        have hdF0 : fderiv ℝ F (q + s • e_μ) = 0 := by rw [h_ev0.fderiv_eq]; simp
        have hH0 : H_der (q + s • e_μ) = 0 := by simp [H_der, hF0, hdF0]
        rw [hH0, norm_zero]
    · refine Filter.Eventually.of_forall fun q s _ => ?_
      have h_line : HasDerivAt (fun u : ℝ => q + u • e_μ) e_μ s := by
        simpa using ((hasDerivAt_id s).smul_const e_μ).const_add q
      have h_F_u : HasDerivAt (fun u : ℝ => F (q + u • e_μ))
          (fderiv ℝ F (q + s • e_μ) e_μ) s :=
        (hF_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h_line
      have h_ph_u : HasDerivAt (fun u : ℝ => hrPhase m x0 t (q + u • e_μ))
          (hrPhaseGrad m x0 t μ (q + s • e_μ)) s := by
        let tr : ℝ → ℝ := fun v => v - s
        have h_sh : HasDerivAt tr 1 s := by
          simpa [tr] using (hasDerivAt_id s).sub_const s
        have h_ph0 : HasDerivAt
            (fun v : ℝ => hrPhase m x0 t ((q + s • e_μ) + v • Pi.single μ 1))
            (hrPhaseGrad m x0 t μ (q + s • e_μ)) (tr s) := by
          simpa [tr, sub_self] using hasDerivAt_hrPhase_single hm x0 t μ (q + s • e_μ)
        have hc := h_ph0.comp s h_sh
        have h_eq : ((fun v => hrPhase m x0 t ((q + s • e_μ) + v • Pi.single μ 1)) ∘ tr) =
            fun u => hrPhase m x0 t (q + u • e_μ) := by
          ext u
          dsimp [Function.comp_def, tr, e_μ]
          congr 1
          rw [sub_smul]
          abel
        rw [h_eq, mul_one] at hc
        exact hc
      have h_arg_u := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h_ph_u).const_mul
        Complex.I).neg
      have h_exp_u : HasDerivAt (fun u : ℝ => expHrPhase m x0 t (q + u • e_μ))
          (expHrPhase m x0 t (q + s • e_μ) *
            (-(Complex.I * ((hrPhaseGrad m x0 t μ (q + s • e_μ) : ℝ) : ℂ)))) s := by
        have h_raw := (Complex.hasDerivAt_exp _).scomp s h_arg_u
        refine h_raw.congr_deriv ?_
        rw [smul_eq_mul, mul_comm]
        simp only [expHrPhase, Function.comp_def, Pi.neg_apply, Complex.ofRealCLM_apply]
      refine (h_F_u.mul h_exp_u).congr_deriv ?_
      dsimp [H_der]
      ring
  exact (hd_int.unique hd_const).trans rfl

lemma integral_hrPhase_ibp_step {m : ℝ} (hm : 0 < m) (x0 : Fin 4 → ℝ) (t : ℝ)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K)
    (hb_bd : ∀ q, 0 ≤ b_K q ∧ b_K q ≤ 1)
    {c₀ c_min : ℝ} (hc₀ : 0 < c₀) (hc_min_def : c_min = min (c₀ ^ 2) (1 / 4))
    (h_nonstat : ∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2)
    {v : (Fin 4 → ℝ) → ℂ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (hv_supp : HasCompactSupport v)
    (hv_one : ∀ q ∈ tsupport v, b_K q = 1) :
    (∫ q : Fin 4 → ℝ, v q * expHrPhase m x0 t q) =
      (-Complex.I * ((spacetimeScale x0 t)⁻¹ : ℂ)) *
        ∫ q : Fin 4 → ℝ, normIBPOp m x0 t b_K c_min v q * expHrPhase m x0 t q := by
  have hc_min_pos : 0 < c_min := by rw [hc_min_def]; positivity
  let F : Fin 4 → (Fin 4 → ℝ) → ℂ := fun μ q =>
    ((ibpCoeff m x0 t b_K c_min μ q : ℝ) : ℂ) * v q
  have hF_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (F μ) := fun μ =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_ibpCoeff hm x0 t hb_cd hc_min_pos μ)).mul hv_cd
  have hF_supp : ∀ μ : Fin 4, HasCompactSupport (F μ) := fun μ => hv_supp.mul_left
  have h_sum_zero : (∑ μ : Fin 4, ∫ q : Fin 4 → ℝ,
      (fderiv ℝ (F μ) q (Pi.single μ 1) +
        F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ))) *
        expHrPhase m x0 t q) = 0 :=
    Finset.sum_eq_zero fun μ _ => integral_hrPhase_ibp_coord hm x0 t μ (hF_cd μ) (hF_supp μ)
  have h_pt_id : ∀ q : Fin 4 → ℝ,
      (∑ μ : Fin 4,
        (fderiv ℝ (F μ) q (Pi.single μ 1) +
          F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ))) *
          expHrPhase m x0 t q) =
      normIBPOp m x0 t b_K c_min v q * expHrPhase m x0 t q -
        Complex.I * ((spacetimeScale x0 t : ℝ) : ℂ) * (v q * expHrPhase m x0 t q) := by
    intro q
    rw [Finset.sum_congr rfl fun μ _ => add_mul _ _ _]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have h_n : (∑ μ : Fin 4, fderiv ℝ (F μ) q (Pi.single μ 1)) =
        normIBPOp m x0 t b_K c_min v q := rfl
    rw [h_n]
    by_cases hqv : q ∈ tsupport v
    · have hbq : b_K q = 1 := hv_one q hqv
      have hreg_ge : c_min ≤ regDenom m x0 t b_K q := by
        rw [hc_min_def]
        exact (regDenom_bounds hm x0 t hb_bd h_nonstat q).1
      have h_inv_eq : smoothInv c_min (regDenom m x0 t b_K q) =
          (∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2)⁻¹ := by
        rw [smoothInv_eq_inv_of_le hc_min_pos hreg_ge]
        unfold regDenom
        rw [hbq, sub_self, zero_pow two_ne_zero, add_zero]
      have hsum_nz : ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2 ≠ 0 := by
        have h_pos : 0 < regDenom m x0 t b_K q := hc_min_pos.trans_le hreg_ge
        have h_eq : regDenom m x0 t b_K q = ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2 := by
          unfold regDenom; rw [hbq, sub_self, zero_pow two_ne_zero, add_zero]
        linarith
      have h_alg : (∑ μ : Fin 4, ((ibpCoeff m x0 t b_K c_min μ q : ℝ) : ℂ) *
            ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ)) = ((spacetimeScale x0 t : ℝ) : ℂ) := by
        have h_each : ∀ μ : Fin 4,
            ((ibpCoeff m x0 t b_K c_min μ q : ℝ) : ℂ) * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ) =
              ((spacetimeScale x0 t : ℝ) : ℂ) *
                (((normPhaseGrad m x0 t μ q) ^ 2 *
                  (∑ ν : Fin 4, (normPhaseGrad m x0 t ν q) ^ 2)⁻¹ : ℝ) : ℂ) := by
          intro μ
          dsimp [ibpCoeff]
          rw [h_inv_eq, hrPhaseGrad_eq_scale_mul_normPhaseGrad m x0 t μ q]
          push_cast
          ring
        rw [Finset.sum_congr rfl fun μ _ => h_each μ, ← Finset.mul_sum]
        have h_real : (∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2 *
            (∑ ν : Fin 4, (normPhaseGrad m x0 t ν q) ^ 2)⁻¹) = 1 := by
          rw [← Finset.sum_mul, mul_inv_cancel₀ hsum_nz]
        rw [← Complex.ofReal_sum, h_real, Complex.ofReal_one, mul_one]
      have h_lhs : (∑ μ : Fin 4, F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ)) *
            expHrPhase m x0 t q) =
          -(Complex.I * ((spacetimeScale x0 t : ℝ) : ℂ) * (v q * expHrPhase m x0 t q)) := by
        have h_term : ∀ μ : Fin 4,
            F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ)) * expHrPhase m x0 t q =
              (-(Complex.I * (v q * expHrPhase m x0 t q))) *
                (((ibpCoeff m x0 t b_K c_min μ q : ℝ) : ℂ) *
                  ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ)) := by
          intro μ
          dsimp [F]
          ring
        rw [Finset.sum_congr rfl fun μ _ => h_term μ, ← Finset.mul_sum, h_alg]
        ring
      rw [h_lhs, sub_eq_add_neg]
    · have hv0 : v q = 0 := image_eq_zero_of_notMem_tsupport hqv
      have hz1 : (∑ μ : Fin 4, F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ)) *
          expHrPhase m x0 t q) = 0 := by
        simp [F, hv0]
      have hz2 : -(Complex.I * ((spacetimeScale x0 t : ℝ) : ℂ) * (v q * expHrPhase m x0 t q)) =
          0 := by
        simp [hv0]
      rw [hz1, sub_eq_add_neg, hz2]
  have h_int_F : ∀ μ : Fin 4, Integrable (fun q : Fin 4 → ℝ =>
      fderiv ℝ (F μ) q (Pi.single μ 1) * expHrPhase m x0 t q) volume := by
    intro μ
    have h_df : ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (F μ) q (Pi.single μ 1)) :=
      ((hF_cd μ).fderiv_right top_enat_coe_add_one_le).clm_apply contDiff_const
    have h_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q =>
        fderiv ℝ (F μ) q (Pi.single μ 1) * expHrPhase m x0 t q) :=
      h_df.mul (contDiff_expHrPhase hm x0 t)
    have h_supp : HasCompactSupport (fun q => fderiv ℝ (F μ) q (Pi.single μ 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact (hF_supp μ).isCompact ?_
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hnot
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hz : fderiv ℝ (F μ) q = 0 := by rw [hev.fderiv_eq]; simp
      exact hq (by rw [hz]; simp)
    exact h_cd.continuous.integrable_of_hasCompactSupport h_supp.mul_right
  have h_int_v : Integrable (fun q : Fin 4 → ℝ => v q * expHrPhase m x0 t q) volume :=
    (hv_cd.mul (contDiff_expHrPhase hm x0 t)).continuous.integrable_of_hasCompactSupport
      hv_supp.mul_right
  have h_int_ibp : Integrable (fun q : Fin 4 → ℝ =>
      normIBPOp m x0 t b_K c_min v q * expHrPhase m x0 t q) volume :=
    ((contDiff_normIBPOp hm x0 t hb_cd hc_min_pos hv_cd).mul
      (contDiff_expHrPhase hm x0 t)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normIBPOp m x0 t b_K c_min hv_supp).mul_right
  have h_int_diff : (∫ q : Fin 4 → ℝ,
      normIBPOp m x0 t b_K c_min v q * expHrPhase m x0 t q) -
      Complex.I * ((spacetimeScale x0 t : ℝ) : ℂ) *
        ∫ q : Fin 4 → ℝ, v q * expHrPhase m x0 t q = 0 := by
    rw [← integral_const_mul, ← integral_sub h_int_ibp (h_int_v.const_mul _)]
    have h_int_each : ∀ μ ∈ Finset.univ, Integrable (fun q : Fin 4 → ℝ =>
        (fderiv ℝ (F μ) q (Pi.single μ 1) +
          F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ))) *
          expHrPhase m x0 t q) volume := by
      intro μ _
      have h_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ =>
          (fderiv ℝ (F μ) q (Pi.single μ 1) +
            F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ))) *
            expHrPhase m x0 t q) := by
        have h_gr : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 4 → ℝ => hrPhaseGrad m x0 t μ q) := by
          have heq : (fun q => hrPhaseGrad m x0 t μ q) =
              fun q => spacetimeScale x0 t * normPhaseGrad m x0 t μ q :=
            funext (hrPhaseGrad_eq_scale_mul_normPhaseGrad m x0 t μ)
          rw [heq]
          exact contDiff_const.mul (contDiff_normPhaseGrad hm x0 t μ)
        have h_df : ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (F μ) q (Pi.single μ 1)) :=
          ((hF_cd μ).fderiv_right top_enat_coe_add_one_le).clm_apply contDiff_const
        exact (h_df.add ((hF_cd μ).mul (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp h_gr)))).mul (contDiff_expHrPhase hm x0 t)
      have h_supp : HasCompactSupport (fun q : Fin 4 → ℝ =>
          (fderiv ℝ (F μ) q (Pi.single μ 1) +
            F μ q * (-Complex.I * ((hrPhaseGrad m x0 t μ q : ℝ) : ℂ)))) := by
        refine HasCompactSupport.of_support_subset_isCompact (hF_supp μ).isCompact ?_
        intro q hq
        rw [Function.mem_support] at hq
        by_contra hnot
        have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hz1 : F μ q = 0 := hev.self_of_nhds
        have hz2 : fderiv ℝ (F μ) q = 0 := by rw [hev.fderiv_eq]; simp
        exact hq (by simp [hz1, hz2])
      exact h_cd.continuous.integrable_of_hasCompactSupport h_supp.mul_right
    rw [← integral_finsetSum _ h_int_each] at h_sum_zero
    rw [← h_sum_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => (h_pt_id q).symm)
  have h_eq_mul : Complex.I * ((spacetimeScale x0 t : ℝ) : ℂ) *
      ∫ q : Fin 4 → ℝ, v q * expHrPhase m x0 t q =
      ∫ q : Fin 4 → ℝ, normIBPOp m x0 t b_K c_min v q * expHrPhase m x0 t q :=
    (sub_eq_zero.mp h_int_diff).symm
  have hs_ne : ((spacetimeScale x0 t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (spacetimeScale_pos x0 t).ne'
  calc (∫ q : Fin 4 → ℝ, v q * expHrPhase m x0 t q)
      = (-Complex.I * ((spacetimeScale x0 t)⁻¹ : ℂ)) *
          (Complex.I * ((spacetimeScale x0 t : ℝ) : ℂ) *
            ∫ q : Fin 4 → ℝ, v q * expHrPhase m x0 t q) := by
          field_simp [hs_ne]
          simp [Complex.I_sq]
    _ = (-Complex.I * ((spacetimeScale x0 t)⁻¹ : ℂ)) *
          ∫ q : Fin 4 → ℝ, normIBPOp m x0 t b_K c_min v q * expHrPhase m x0 t q := by
          rw [h_eq_mul]

private lemma iteratedFDeriv_normPhaseGrad_succ_eq {m : ℝ} (hm : 0 < m)
    (x0 : Fin 4 → ℝ) (t : ℝ) (j : Fin 3) (r : ℕ) (q : Fin 4 → ℝ) :
    iteratedFDeriv ℝ (r + 1) (normPhaseGrad m x0 t j.succ) q =
      iteratedFDeriv ℝ (r + 1)
        (((spacetimeScale x0 t)⁻¹ * t) • fun q' => velocityVec m (spatialPart q') j) q := by
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Fin 4 → ℝ => velocityVec m (spatialPart q') j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
      ((contDiff_velocityVec hm).comp contDiff_spatialPart)
  let α_sc : ℝ := (spacetimeScale x0 t)⁻¹ * t
  let v_j : (Fin 4 → ℝ) → ℝ := fun q' => velocityVec m (spatialPart q') j
  have h_eq : normPhaseGrad m x0 t j.succ =
      (α_sc • v_j) - (fun _ : Fin 4 → ℝ => (spacetimeScale x0 t)⁻¹ * x0 j.succ) := by
    ext q'
    fin_cases j <;> (simp [normPhaseGrad, hrPhaseGrad, v_j, α_sc, smul_eq_mul]; ring)
  rw [h_eq]
  have h_cd_sm : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (α_sc • v_j) :=
    (contDiff_const.smul hv_cd).of_le (natCast_le_top_enat_coe (r + 1))
  rw [iteratedFDeriv_sub_apply h_cd_sm.contDiffAt contDiff_const.contDiffAt,
    iteratedFDeriv_const_succ, sub_zero]

lemma exists_uniform_ibpCoeff_deriv_bound {m : ℝ} (hm : 0 < m)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K)
    (hb_bd : ∀ q, 0 ≤ b_K q ∧ b_K q ≤ 1)
    {c₀ c_min : ℝ} (hc₀ : 0 < c₀) (hc_min_def : c_min = min (c₀ ^ 2) (1 / 4))
    (R_b : ℝ) (hRb : 0 ≤ R_b) (M : ℕ) :
    ∃ K_c : ℝ, 0 ≤ K_c ∧
      ∀ (x0 : Fin 4 → ℝ) (t : ℝ),
        (∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2) →
        ∀ (μ : Fin 4) (i : ℕ), i ≤ M → ∀ q ∈ Metric.closedBall (0 : Fin 4 → ℝ) R_b,
          ‖iteratedFDeriv ℝ i (fun q' => (ibpCoeff m x0 t b_K c_min μ q' : ℂ)) q‖ ≤ K_c := by
  have hc_min_pos : 0 < c_min := by rw [hc_min_def]; positivity
  let B : Set (Fin 4 → ℝ) := Metric.closedBall 0 R_b
  have hB_comp : IsCompact B := isCompact_closedBall 0 R_b
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hRb⟩
  let v_fn : Fin 3 → (Fin 4 → ℝ) → ℝ := fun j q => velocityVec m (spatialPart q) j
  have hv_cd : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (v_fn j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
      ((contDiff_velocityVec hm).comp contDiff_spatialPart)
  have h_v_bd : ∀ (j : Fin 3) (i : Fin (M + 1)), ∃ M_v : ℝ, 0 ≤ M_v ∧
      ∀ q ∈ B, ‖iteratedFDeriv ℝ i.val (v_fn j) q‖ ≤ M_v := by
    intro j i
    have hc : Continuous (iteratedFDeriv ℝ i.val (v_fn j)) :=
      (hv_cd j).continuous_iteratedFDeriv (mod_cast le_top)
    obtain ⟨q₀, _, hq₀⟩ := hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn
    exact ⟨‖iteratedFDeriv ℝ i.val (v_fn j) q₀‖, norm_nonneg _, fun q hq => hq₀ hq⟩
  choose M_v hMv_nn hMv_le using h_v_bd
  obtain ⟨M_np, hMnp_def⟩ : ∃ M_np : ℝ, M_np = 1 + ∑ j : Fin 3, ∑ i : Fin (M + 1), M_v j i :=
    ⟨_, rfl⟩
  have hMnp_nn : 0 ≤ M_np := by
    have : 0 ≤ ∑ j : Fin 3, ∑ i : Fin (M + 1), M_v j i :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hMv_nn j i
    linarith [hMnp_def]
  have hMnp_one : 1 ≤ M_np := by
    have : 0 ≤ ∑ j : Fin 3, ∑ i : Fin (M + 1), M_v j i :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hMv_nn j i
    linarith [hMnp_def]
  have h_np_bd : ∀ (x0 : Fin 4 → ℝ) (t : ℝ) (μ : Fin 4) (i : ℕ), i ≤ M →
      ∀ q ∈ B, ‖iteratedFDeriv ℝ i (normPhaseGrad m x0 t μ) q‖ ≤ M_np := by
    intro x0 t μ i hiM q hq
    rcases i with _ | r
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (abs_normPhaseGrad_le_one hm x0 t μ q).trans hMnp_one
    · have h_step : ∀ (j : Fin 3),
          ‖iteratedFDeriv ℝ (r + 1) (normPhaseGrad m x0 t j.succ) q‖ ≤ M_np := by
        intro j
        let α_sc : ℝ := (spacetimeScale x0 t)⁻¹ * t
        have hα_abs : |α_sc| ≤ 1 := by
          dsimp [α_sc]
          have hs : 0 < spacetimeScale x0 t := spacetimeScale_pos x0 t
          have ht_le : |t| ≤ spacetimeScale x0 t := by
            unfold spacetimeScale
            linarith [abs_nonneg (x0 0), norm_nonneg (spatialPart x0)]
          rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_one₀ hs]
          exact ht_le
        rw [iteratedFDeriv_normPhaseGrad_succ_eq hm x0 t j r q,
          iteratedFDeriv_const_smul_apply
            (((hv_cd j).of_le (natCast_le_top_enat_coe (r + 1))).contDiffAt),
          norm_smul, Real.norm_eq_abs]
        let fr : Fin (M + 1) := ⟨r + 1, Nat.lt_succ_of_le hiM⟩
        have h1 : ‖iteratedFDeriv ℝ (r + 1) (v_fn j) q‖ ≤ M_v j fr := hMv_le j fr q hq
        have h2 : M_v j fr ≤ M_np := by
          have h_s1 : M_v j fr ≤ ∑ i' : Fin (M + 1), M_v j i' :=
            Finset.single_le_sum (fun i' _ => hMv_nn j i') (Finset.mem_univ fr)
          have h_s2 : (∑ i' : Fin (M + 1), M_v j i') ≤
              ∑ j' : Fin 3, ∑ i' : Fin (M + 1), M_v j' i' :=
            Finset.single_le_sum
              (fun j' _ => Finset.sum_nonneg fun i' _ => hMv_nn j' i') (Finset.mem_univ j)
          linarith [hMnp_def]
        calc |α_sc| * ‖iteratedFDeriv ℝ (r + 1) (v_fn j) q‖
            ≤ 1 * M_np := mul_le_mul hα_abs (h1.trans h2) (norm_nonneg _) zero_le_one
          _ = M_np := one_mul _
      refine Fin.cases ?_ h_step μ
      have h_eq : normPhaseGrad m x0 t 0 = fun _ => (spacetimeScale x0 t)⁻¹ * (x0 0 - t) := rfl
      rw [h_eq, iteratedFDeriv_const_succ, norm_zero]
      exact hMnp_nn
  let M_b : Fin (M + 1) → ℝ := fun i =>
    let hc : Continuous (iteratedFDeriv ℝ i.val (fun q' : Fin 4 → ℝ => 1 - b_K q')) :=
      (contDiff_const.sub hb_cd).continuous_iteratedFDeriv (natCast_le_top_enat_coe i.val)
    ‖iteratedFDeriv ℝ i.val (fun q' : Fin 4 → ℝ => 1 - b_K q')
      ((hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn).choose)‖
  have hMb_le : ∀ (i : ℕ) (hi : i ≤ M) (q : Fin 4 → ℝ), q ∈ B →
      ‖iteratedFDeriv ℝ i (fun q' : Fin 4 → ℝ => 1 - b_K q') q‖ ≤
        M_b ⟨i, Nat.lt_succ_of_le hi⟩ := by
    intro i hi q hq
    let hc : Continuous (iteratedFDeriv ℝ i (fun q' : Fin 4 → ℝ => 1 - b_K q')) :=
      (contDiff_const.sub hb_cd).continuous_iteratedFDeriv (natCast_le_top_enat_coe i)
    exact (hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn).choose_spec.2 hq
  let M_b_max : ℝ := ∑ i : Fin (M + 1), M_b i
  have hMb_all : ∀ i ≤ M, ∀ q ∈ B,
      ‖iteratedFDeriv ℝ i (fun q' : Fin 4 → ℝ => 1 - b_K q') q‖ ≤ M_b_max := by
    intro i hi q hq
    refine (hMb_le i hi q hq).trans ?_
    exact Finset.single_le_sum (fun (j : Fin (M + 1)) _ => (norm_nonneg _ : 0 ≤ M_b j))
      (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (M + 1)))
  let B_pow : ℝ := ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np * M_np
  let B_oneb : ℝ := ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_b_max * M_b_max
  let D_reg : ℝ := 1 + 4 * (∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np ^ 2) +
    (∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_b_max ^ 2)
  have hD_reg_one : 1 ≤ D_reg := by
    have h1 : 0 ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np ^ 2 :=
      Finset.sum_nonneg fun j _ => by positivity
    have h2 : 0 ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_b_max ^ 2 :=
      Finset.sum_nonneg fun j _ => by positivity
    dsimp [D_reg]
    linarith
  have h_reg_bd : ∀ (x0 : Fin 4 → ℝ) (t : ℝ) (i : ℕ), i ≤ M → ∀ q ∈ B,
      ‖iteratedFDeriv ℝ i (regDenom m x0 t b_K) q‖ ≤ D_reg := by
    intro x0 t i hi q hq
    have h_sq_np : ∀ μ : Fin 4,
        ‖iteratedFDeriv ℝ i (fun q' => (normPhaseGrad m x0 t μ q') ^ 2) q‖ ≤
          ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np ^ 2 := by
      intro μ
      have h_mul : (fun q' => (normPhaseGrad m x0 t μ q') ^ 2) =
          fun q' => normPhaseGrad m x0 t μ q' * normPhaseGrad m x0 t μ q' := by
        ext q'; ring
      rw [h_mul]
      have hl := norm_iteratedFDeriv_mul_le (contDiff_normPhaseGrad hm x0 t μ)
        (contDiff_normPhaseGrad hm x0 t μ) q (natCast_le_top_enat_coe i)
      refine hl.trans ?_
      have h_sum1 : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (normPhaseGrad m x0 t μ) q‖ *
              ‖iteratedFDeriv ℝ (i - j) (normPhaseGrad m x0 t μ) q‖) ≤
          ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_np ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h_p := mul_le_mul (h_np_bd x0 t μ j (hj_le.trans hi) q hq)
          (h_np_bd x0 t μ (i - j) ((Nat.sub_le i j).trans hi) q hq)
          (norm_nonneg _) hMnp_nn
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (normPhaseGrad m x0 t μ) q‖ *
              ‖iteratedFDeriv ℝ (i - j) (normPhaseGrad m x0 t μ) q‖
            = (i.choose j : ℝ) * (‖iteratedFDeriv ℝ j (normPhaseGrad m x0 t μ) q‖ *
                ‖iteratedFDeriv ℝ (i - j) (normPhaseGrad m x0 t μ) q‖) := by ring
          _ ≤ (i.choose j : ℝ) * (M_np * M_np) :=
              mul_le_mul_of_nonneg_left h_p (Nat.cast_nonneg _)
          _ = (i.choose j : ℝ) * M_np ^ 2 := by ring
      refine h_sum1.trans ?_
      have h_choose_le : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) ≤ (M.choose j : ℝ) := by
        intro j _
        exact Nat.cast_le.mpr (Nat.choose_le_choose j hi)
      calc (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_np ^ 2)
          ≤ ∑ j ∈ Finset.range (i + 1), (M.choose j : ℝ) * M_np ^ 2 :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_right (h_choose_le j hj) (sq_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hi)) (fun _ _ _ => by positivity)
    have h_sq_b : ‖iteratedFDeriv ℝ i (fun q' => (1 - b_K q') ^ 2) q‖ ≤
        ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_b_max ^ 2 := by
      have h_mul : (fun q' => (1 - b_K q') ^ 2) = fun q' => (1 - b_K q') * (1 - b_K q') := by
        ext q'; ring
      rw [h_mul]
      have hl := norm_iteratedFDeriv_mul_le ((contDiff_const (c := (1 : ℝ))).sub hb_cd)
        ((contDiff_const (c := (1 : ℝ))).sub hb_cd) q (natCast_le_top_enat_coe i)
      refine hl.trans ?_
      have h_Mb_nn : 0 ≤ M_b_max := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h_sum1 : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun q' => 1 - b_K q') q‖ *
              ‖iteratedFDeriv ℝ (i - j) (fun q' => 1 - b_K q') q‖) ≤
          ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_b_max ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h_p := mul_le_mul (hMb_all j (hj_le.trans hi) q hq)
          (hMb_all (i - j) ((Nat.sub_le i j).trans hi) q hq) (norm_nonneg _) h_Mb_nn
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' => 1 - b_K q') q‖ *
              ‖iteratedFDeriv ℝ (i - j) (fun q' => 1 - b_K q') q‖
            = (i.choose j : ℝ) * (‖iteratedFDeriv ℝ j (fun q' => 1 - b_K q') q‖ *
                ‖iteratedFDeriv ℝ (i - j) (fun q' => 1 - b_K q') q‖) := by ring
          _ ≤ (i.choose j : ℝ) * (M_b_max * M_b_max) :=
              mul_le_mul_of_nonneg_left h_p (Nat.cast_nonneg _)
          _ = (i.choose j : ℝ) * M_b_max ^ 2 := by ring
      refine h_sum1.trans ?_
      calc (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_b_max ^ 2)
          ≤ ∑ j ∈ Finset.range (i + 1), (M.choose j : ℝ) * M_b_max ^ 2 :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.choose_le_choose j hi)) (sq_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_b_max ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hi)) (fun _ _ _ => by positivity)
    have h_add_reg : iteratedFDeriv ℝ i (regDenom m x0 t b_K) q =
        iteratedFDeriv ℝ i (fun q' => ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q') ^ 2) q +
          iteratedFDeriv ℝ i (fun q' => (1 - b_K q') ^ 2) q := by
      have h_cd1 : ContDiff ℝ i (fun q' : Fin 4 → ℝ =>
          ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q') ^ 2) := by
        simp_rw [Fin.sum_univ_four]
        exact (((((contDiff_normPhaseGrad hm x0 t 0).pow 2).add
          ((contDiff_normPhaseGrad hm x0 t 1).pow 2)).add
          ((contDiff_normPhaseGrad hm x0 t 2).pow 2)).add
          ((contDiff_normPhaseGrad hm x0 t 3).pow 2)).of_le (natCast_le_top_enat_coe i)
      have h_cd2 : ContDiff ℝ i (fun q' : Fin 4 → ℝ => (1 - b_K q') ^ 2) :=
        ((contDiff_const.sub hb_cd).pow 2).of_le (natCast_le_top_enat_coe i)
      exact iteratedFDeriv_add_apply h_cd1.contDiffAt h_cd2.contDiffAt
    have h_sum_sq : iteratedFDeriv ℝ i
        (fun q' : Fin 4 → ℝ => ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q') ^ 2) q =
        ∑ μ : Fin 4, iteratedFDeriv ℝ i (fun q' => (normPhaseGrad m x0 t μ q') ^ 2) q := by
      have h_each : ∀ μ : Fin 4,
          ContDiff ℝ i (fun q' : Fin 4 → ℝ => (normPhaseGrad m x0 t μ q') ^ 2) :=
        fun μ => ((contDiff_normPhaseGrad hm x0 t μ).pow 2).of_le (natCast_le_top_enat_coe i)
      rw [iteratedFDeriv_sum (fun μ _ => h_each μ), Finset.sum_apply]
    rw [h_add_reg]
    calc ‖iteratedFDeriv ℝ i (fun q' => ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q') ^ 2) q +
            iteratedFDeriv ℝ i (fun q' => (1 - b_K q') ^ 2) q‖
        ≤ ‖iteratedFDeriv ℝ i (fun q' => ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q') ^ 2) q‖ +
            ‖iteratedFDeriv ℝ i (fun q' => (1 - b_K q') ^ 2) q‖ := norm_add_le _ _
      _ ≤ (∑ μ : Fin 4, ‖iteratedFDeriv ℝ i (fun q' => (normPhaseGrad m x0 t μ q') ^ 2) q‖) +
            ‖iteratedFDeriv ℝ i (fun q' => (1 - b_K q') ^ 2) q‖ := by
          rw [h_sum_sq]
          linarith [norm_sum_le Finset.univ
            (fun μ => iteratedFDeriv ℝ i (fun q' => (normPhaseGrad m x0 t μ q') ^ 2) q)]
      _ ≤ 4 * (∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np ^ 2) +
            (∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_b_max ^ 2) := by
          have h4 := Finset.sum_le_sum (fun μ (_ : μ ∈ Finset.univ) => h_sq_np μ)
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
          exact add_le_add h4 h_sq_b
      _ ≤ D_reg := by dsimp [D_reg]; linarith
  let K_si_each : Fin (M + 1) → ℝ := fun r =>
    let hc : Continuous (iteratedFDeriv ℝ r.val (smoothInv c_min)) :=
      (contDiff_smoothInv hc_min_pos).continuous_iteratedFDeriv (natCast_le_top_enat_coe r.val)
    ‖iteratedFDeriv ℝ r.val (smoothInv c_min)
      (((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 5)).exists_isMaxOn
        ⟨0, by norm_num, by norm_num⟩ (continuous_norm.comp hc).continuousOn).choose)‖
  let K_si : ℝ := ∑ r : Fin (M + 1), K_si_each r
  have hKsi_nn : 0 ≤ K_si := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKsi_le : ∀ r ≤ M, ∀ y ∈ Set.Icc (0 : ℝ) 5,
      ‖iteratedFDeriv ℝ r (smoothInv c_min) y‖ ≤ K_si := by
    intro r hr y hy
    let hc : Continuous (iteratedFDeriv ℝ r (smoothInv c_min)) :=
      (contDiff_smoothInv hc_min_pos).continuous_iteratedFDeriv (natCast_le_top_enat_coe r)
    have h1 : ‖iteratedFDeriv ℝ r (smoothInv c_min) y‖ ≤ K_si_each ⟨r, Nat.lt_succ_of_le hr⟩ :=
      ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 5)).exists_isMaxOn
        ⟨0, by norm_num, by norm_num⟩ (continuous_norm.comp hc).continuousOn).choose_spec.2 hy
    exact h1.trans (Finset.single_le_sum
      (fun (r' : Fin (M + 1)) _ => (norm_nonneg _ : 0 ≤ K_si_each r'))
      (Finset.mem_univ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (M + 1))))
  let M_si_comp : ℝ := (Nat.factorial M : ℝ) * K_si * D_reg ^ M
  have hMsi_nn : 0 ≤ M_si_comp :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsi_nn) (pow_nonneg (by linarith) _)
  let K_c : ℝ := ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * M_np * M_si_comp
  refine ⟨K_c, Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMnp_nn) hMsi_nn,
    fun x0 t h_ns μ i hiM q hq => ?_⟩
  have h_si_bd : ∀ j ≤ i, ‖iteratedFDeriv ℝ j
      (fun q' => smoothInv c_min (regDenom m x0 t b_K q')) q‖ ≤ M_si_comp := by
    intro j hji
    have hjM : j ≤ M := hji.trans hiM
    have h_comp := norm_iteratedFDeriv_comp_le (contDiff_smoothInv hc_min_pos)
      (contDiff_regDenom hm x0 t hb_cd) (natCast_le_top_enat_coe j) q
      (fun r hr => by
        have hrb := regDenom_bounds hm x0 t hb_bd h_ns q
        have h0_le : 0 ≤ regDenom m x0 t b_K q :=
          le_trans (le_min (sq_nonneg c₀) (by norm_num)) hrb.1
        exact hKsi_le r (hr.trans hjM) _ ⟨h0_le, hrb.2⟩)
      (fun r hr1 hrj => by
        have hD_pow : D_reg ≤ D_reg ^ r := by
          calc D_reg = D_reg ^ 1 := (pow_one D_reg).symm
            _ ≤ D_reg ^ r := pow_le_pow_right₀ hD_reg_one hr1
        exact (h_reg_bd x0 t r (hrj.trans hjM) q hq).trans hD_pow)
    refine h_comp.trans ?_
    have h_fac : (Nat.factorial j : ℝ) ≤ (Nat.factorial M : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hjM)
    have h_pow : D_reg ^ j ≤ D_reg ^ M := pow_le_pow_right₀ hD_reg_one hjM
    exact mul_le_mul (mul_le_mul h_fac le_rfl hKsi_nn (Nat.cast_nonneg _)) h_pow
      (by positivity) (by positivity)
  have h_re_bd : ‖iteratedFDeriv ℝ i (ibpCoeff m x0 t b_K c_min μ) q‖ ≤ K_c := by
    unfold ibpCoeff
    have hl := norm_iteratedFDeriv_mul_le (contDiff_normPhaseGrad hm x0 t μ)
      ((contDiff_smoothInv hc_min_pos).comp (contDiff_regDenom hm x0 t hb_cd)) q
      (natCast_le_top_enat_coe i)
    refine hl.trans ?_
    have h_s1 : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (normPhaseGrad m x0 t μ) q‖ *
            ‖iteratedFDeriv ℝ (i - j) (fun q' => smoothInv c_min (regDenom m x0 t b_K q')) q‖) ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_np * M_si_comp := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := h_np_bd x0 t μ j (hji.trans hiM) q hq
      have h2 := h_si_bd (i - j) (Nat.sub_le i j)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMnp_nn)
    refine h_s1.trans ?_
    calc (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_np * M_si_comp)
        ≤ ∑ j ∈ Finset.range (i + 1), (M.choose j : ℝ) * M_np * M_si_comp :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose j hiM)) hMnp_nn)
              hMsi_nn
      _ ≤ K_c := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hiM)) (fun _ _ _ => mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) hMnp_nn) hMsi_nn)
  have h_ofReal := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    ((contDiff_ibpCoeff hm x0 t hb_cd hc_min_pos μ).of_le
      (natCast_le_top_enat_coe i)).contDiffAt le_rfl (x := q)
  have h_clm_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      simp [Complex.norm_real]
  calc ‖iteratedFDeriv ℝ i (fun q' => (ibpCoeff m x0 t b_K c_min μ q' : ℂ)) q‖
      ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ i (ibpCoeff m x0 t b_K c_min μ) q‖ := h_ofReal
    _ ≤ 1 * K_c := mul_le_mul h_clm_le h_re_bd (norm_nonneg _) zero_le_one
    _ = K_c := one_mul _


end

end QFT
