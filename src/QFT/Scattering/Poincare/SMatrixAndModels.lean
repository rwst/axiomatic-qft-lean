import QFT.Scattering.HaagRuelle
import QFT.Scattering.Poincare.WaveIntertwining

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section
section WaveOperatorIntertwining
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pct_mollerWaveIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell)
    (Ψ : SymmFockHilbert P.mode.ν η) :
    P.pctEquiv hε (mollerWaveIn P.toIsolatedMassShellData Ψ) =
      mollerWaveOut P.toIsolatedMassShellData (P.fockPCTEquiv hε hC_pct Ψ) := by
  let D := P.toIsolatedMassShellData
  let S_gen : Submodule ℂ (SymmFockHilbert D.mode.ν η) :=
    Submodule.span ℂ (Set.range (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1))
  have h_dense : Dense (S_gen : Set (SymmFockHilbert D.mode.ν η)) :=
    dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη
  have h_on_span : ∀ v ∈ S_gen, P.pctEquiv hε (mollerWaveIn D v) =
      mollerWaveOut D (P.fockPCTEquiv hε hC_pct v) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨r, s, f, hf⟩, rfl⟩
      dsimp only
      rw [mollerWaveIn_symmFockMultiParticleVec D r s f hf, pct_haagRuelleInVec P hε r s f hf,
        PoincareIsolatedMassShellData.fockPCTEquiv,
        symmFockPCTEquiv_multiParticleVec P.modeData hε hC_pct r s f, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      exact (mollerWaveOut_symmFockMultiParticleVec D r s' _ _).symm
    · simp
    · intro u w _ _ hu hw
      rw [map_add, map_add, map_add, map_add, hu, hw]
    · intro c u _ hu
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hu]
  have hL_cont : Continuous (fun v => P.pctEquiv hε (mollerWaveIn D v)) :=
    (P.pctEquiv hε).isometry.continuous.comp (mollerWaveIn D).continuous
  have hR_cont : Continuous (fun v => mollerWaveOut D (P.fockPCTEquiv hε hC_pct v)) :=
    (mollerWaveOut D).continuous.comp (P.fockPCTEquiv hε hC_pct).isometry.continuous
  exact h_dense.induction h_on_span (isClosed_eq hL_cont hR_cont) Ψ

lemma lorentz_haagRuelleLimit_of_small
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot] (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0))
    (L : ∀ (r : ℕ), (Fin r → Fin P.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → P.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec P.toIsolatedMassShellData r s f)
      F (𝓝 (L r s f hf)))
    (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j))
    (d_sep : ℝ) (hd_pos : 0 < d_sep)
    (h_sep : ∀ (i j : Fin r), i ≠ j →
      ∀ v₁ ∈ velocitySupport m (f i), ∀ v₂ ∈ velocitySupport m (f j), d_sep ≤ ‖v₁ - v₂‖)
    (A : SL2C)
    (hA_mat : ∀ μ ν : Fin 4,
      |lorentzOfSL2C A μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| ≤
        (d_sep / 12) / (4 * (1 + d_sep / 12)))
    (hA_vel : ∀ (i : Fin r) (p : Fin 3 → ℝ), p ∈ tsupport (f i).amp →
      ‖velocityVec m (massShellBoost m A p) - velocityVec m p‖ ≤ d_sep / 12) :
    P.lorentzEquiv A (L r s f hf) =
      ∑ s' : Fin r → Fin P.mode.ν,
        L r s' (fun i => lorentzModeWavepacket P.modeData A (s' i) (s i) (f i))
          (fun _ _ hij =>
            velocityDisjoint_lorentzModeWavepacket P.modeData A _ _ _ _ (hf hij)) := by
  let D := P.toIsolatedMassShellData
  let r₁ : ℝ := d_sep / 12
  have hr₁ : 0 < r₁ := by positivity
  let Ψ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun i t => lorentzIndexedTest R A (haagRuelleIndexedTest D (s i) (f i) t)
  let Ψ_core : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun i t => lorentzIndexedTest R A (haagRuelleCoreIndexedTest D (s i) (f i) r₁ hr₁ t)
  let Φ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t γ =>
    ∑ b : Fin P.mode.ν, haagRuelleIndexedTest D b
      (lorentzModeWavepacket P.modeData A b (s i) (f i)) t γ
  let Φ_core : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t γ =>
    ∑ b : Fin P.mode.ν, haagRuelleCoreIndexedTest D b
      (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t γ
  have hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i) := fun i =>
    indexedTestPolyGrowth_lorentzIndexedTest R A (indexedTestPolyGrowth_haagRuelle D (s i) (f i))
  have hΨc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ_core i) := fun i =>
    indexedTestPolyGrowth_lorentzIndexedTest R A
      (indexedTestPolyGrowth_haagRuelleCore D (s i) (f i) r₁ hr₁)
  have hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ i) := fun i =>
    indexedTestPolyGrowth_finsetSum (fun b t => haagRuelleIndexedTest D b
      (lorentzModeWavepacket P.modeData A b (s i) (f i)) t)
      fun b => indexedTestPolyGrowth_haagRuelle D b
        (lorentzModeWavepacket P.modeData A b (s i) (f i))
  have hΦc_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ_core i) := fun i =>
    indexedTestPolyGrowth_finsetSum (fun b t => haagRuelleCoreIndexedTest D b
      (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t)
      fun b => indexedTestPolyGrowth_haagRuelleCore D b
        (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁
  have hΨ_tail : ∀ i : Fin r,
      IndexedTestRapidDecay (fun t α => Ψ i t α - Ψ_core i t α) := fun i => by
    have h_eq : (fun t α => Ψ i t α - Ψ_core i t α) = fun t =>
        lorentzIndexedTest R A (haagRuelleTailIndexedTest D (s i) (f i) r₁ hr₁ t) := by
      ext t α x
      dsimp [Ψ, Ψ_core]
      rw [lorentzIndexedTest_sub]
      congr 1
    rw [h_eq]
    exact indexedTestRapidDecay_lorentzIndexedTest R A
      (indexedTestRapidDecay_haagRuelleTail D (s i) (f i) r₁ hr₁)
  have hΦ_tail : ∀ i : Fin r,
      IndexedTestRapidDecay (fun t α => Φ i t α - Φ_core i t α) := fun i => by
    have h_eq : (fun t α => Φ i t α - Φ_core i t α) = fun t γ =>
        ∑ b : Fin P.mode.ν, haagRuelleTailIndexedTest D b
          (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t γ := by
      ext t γ x
      dsimp [Φ, Φ_core]
      rw [schwartzMap_sum_apply, _root_.sub_apply, schwartzMap_sum_apply, schwartzMap_sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← _root_.sub_apply, haagRuelleIndexedTest_sub_core]
    rw [h_eq]
    exact indexedTestRapidDecay_finsetSum (fun b t => haagRuelleTailIndexedTest D b
      (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t)
      fun b => indexedTestRapidDecay_haagRuelleTail D b
        (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁
  have h_cone_lor : ∀ (i : Fin r) (t : ℝ), 1 ≤ |t| → ∀ (α : ι) (x : Fin 1 → Fin 4 → ℝ),
      (x ∈ tsupport (Ψ_core i t α : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
        x ∈ tsupport (Φ_core i t α : (Fin 1 → Fin 4 → ℝ) → ℂ)) →
      |x 0 0 - t| ≤ (2 * r₁) * |t| ∧
        ∃ v ∈ velocitySupport m (f i),
          ‖spatialPart (x 0) - t • v‖ ≤ (2 * r₁) * |t| := by
    intro i t ht α x hx
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
    rcases hx with hxΨ | hxΦ
    · obtain ⟨β, hβ⟩ := tsupport_lorentzIndexedTest_subset R A _ α hxΨ
      have hcore := tsupport_timeModCoreTestFn_subset D.hm
        (dualModeWavepacket D (s i) β (f i)) _ _ _ r₁ hr₁ t hβ
      obtain ⟨ht_bd, v, hv, hsp_bd⟩ := tsupport_velocityConeCutoff_large_time D.hm
        (dualModeWavepacket D (s i) β (f i)) r₁ hr₁ ht hcore
      have hv_orig := velocitySupport_dualModeWavepacket_subset D (s i) β (f i) hv
      obtain ⟨p, hp, rfl⟩ := hv_orig
      let y : Fin 1 → Fin 4 → ℝ := lorentzEquiv 1 A⁻¹ x
      have hx_eq : x 0 = (lorentzOfSL2C A).mulVec (y 0) := by
        have hxy := (lorentzEquiv 1 A).apply_symm_apply x
        have hsymm : (lorentzEquiv 1 A).symm = lorentzEquiv 1 A⁻¹ := by
          ext i μ
          rfl
        rw [hsymm] at hxy
        exact congrFun hxy.symm 0
      have hv_lt : ‖velocityVec m p‖ ≤ 1 := (norm_velocityVec_lt_one D.hm p).le
      have hy0 : |y 0 0| ≤ (1 + r₁) * |t| := by
        have htri : |y 0 0| ≤ |y 0 0 - t| + |t| := by
          calc |y 0 0| = |(y 0 0 - t) + t| := by ring_nf
            _ ≤ |y 0 0 - t| + |t| := abs_add_le _ _
        linarith
      have hysp : ‖spatialPart (y 0)‖ ≤ (1 + r₁) * |t| := by
        have htri : ‖spatialPart (y 0)‖ ≤
            ‖spatialPart (y 0) - t • velocityVec m p‖ + ‖t • velocityVec m p‖ := by
          calc ‖spatialPart (y 0)‖
              = ‖(spatialPart (y 0) - t • velocityVec m p) + t • velocityVec m p‖ := by
                congr 1; abel
            _ ≤ ‖spatialPart (y 0) - t • velocityVec m p‖ + ‖t • velocityVec m p‖ :=
                norm_add_le _ _
        have htv : ‖t • velocityVec m p‖ ≤ 1 * |t| := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |t| * ‖velocityVec m p‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hv_lt ht_pos.le
            _ = 1 * |t| := by ring
        linarith
      have hy_all : ∀ ν : Fin 4, |y 0 ν| ≤ (1 + r₁) * |t| := fun ν => by
        fin_cases ν
        · exact hy0
        · exact (Real.norm_eq_abs _ ▸
            norm_le_pi_norm (spatialPart (y 0)) 0).trans hysp
        · exact (Real.norm_eq_abs _ ▸
            norm_le_pi_norm (spatialPart (y 0)) 1).trans hysp
        · exact (Real.norm_eq_abs _ ▸
            norm_le_pi_norm (spatialPart (y 0)) 2).trans hysp
      have h_diff_coord : ∀ μ : Fin 4, |x 0 μ - y 0 μ| ≤ r₁ * |t| := fun μ => by
        have hy_sum : y 0 μ = ∑ ν : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν * y 0 ν := by
          rw [Finset.sum_eq_single μ]
          · simp
          · intro ν _ hne; simp [Matrix.one_apply_ne hne.symm]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ μ))
        have h_eq : x 0 μ - y 0 μ =
            ∑ ν : Fin 4, (lorentzOfSL2C A μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) * y 0 ν := by
          rw [hx_eq, Matrix.mulVec, dotProduct]
          conv_lhs =>
            arg 2
            rw [hy_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [sub_mul]
        rw [h_eq]
        calc |∑ ν : Fin 4,
              (lorentzOfSL2C A μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) * y 0 ν|
            ≤ ∑ ν : Fin 4,
                |(lorentzOfSL2C A μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) * y 0 ν| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ ν : Fin 4,
                |lorentzOfSL2C A μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| * |y 0 ν| := by
              refine Finset.sum_congr rfl fun ν _ => abs_mul _ _
          _ ≤ ∑ _ν : Fin 4, (r₁ / (4 * (1 + r₁))) * ((1 + r₁) * |t|) :=
              Finset.sum_le_sum fun ν _ => mul_le_mul (hA_mat μ ν) (hy_all ν)
                (abs_nonneg _) (by positivity)
          _ = 4 * ((r₁ / (4 * (1 + r₁))) * ((1 + r₁) * |t|)) := by simp
          _ = r₁ * |t| := by
              have h_nz : 1 + r₁ ≠ 0 := by positivity
              field_simp [h_nz]
      have hx_t : |x 0 0 - t| ≤ (2 * r₁) * |t| := by
        have htri : |x 0 0 - t| ≤ |x 0 0 - y 0 0| + |y 0 0 - t| := by
          have h : x 0 0 - t = (x 0 0 - y 0 0) + (y 0 0 - t) := by ring
          rw [h]
          exact abs_add_le _ _
        linarith [h_diff_coord 0]
      have hx_sp : ‖spatialPart (x 0) - t • velocityVec m p‖ ≤ (2 * r₁) * |t| := by
        have h_diff_sp : ‖spatialPart (x 0) - spatialPart (y 0)‖ ≤ r₁ * |t| := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hr₁.le ht_pos.le)]
          intro j
          rw [Pi.sub_apply, Real.norm_eq_abs]
          exact h_diff_coord j.succ
        have htri : ‖spatialPart (x 0) - t • velocityVec m p‖ ≤
            ‖spatialPart (x 0) - spatialPart (y 0)‖ +
              ‖spatialPart (y 0) - t • velocityVec m p‖ := by
          have h : spatialPart (x 0) - t • velocityVec m p =
              (spatialPart (x 0) - spatialPart (y 0)) +
                (spatialPart (y 0) - t • velocityVec m p) := by abel
          rw [h]
          exact norm_add_le _ _
        linarith
      exact ⟨hx_t, velocityVec m p, ⟨p, hp, rfl⟩, hx_sp⟩
    · have h_sum_fn :
          (⇑(∑ b : Fin P.mode.ν, haagRuelleCoreIndexedTest D b
              (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t α) :
            (Fin 1 → Fin 4 → ℝ) → ℂ) =
          fun z : Fin 1 → Fin 4 → ℝ => ∑ b : Fin P.mode.ν,
            (haagRuelleCoreIndexedTest D b
              (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t α :
              (Fin 1 → Fin 4 → ℝ) → ℂ) z := by
        ext z
        rw [schwartzMap_sum_apply]
      have h_sum : x ∈ tsupport (fun z : Fin 1 → Fin 4 → ℝ => ∑ b : Fin P.mode.ν,
          (haagRuelleCoreIndexedTest D b
            (lorentzModeWavepacket P.modeData A b (s i) (f i)) r₁ hr₁ t α :
            (Fin 1 → Fin 4 → ℝ) → ℂ) z) := by
        dsimp [Φ_core] at hxΦ
        rwa [h_sum_fn] at hxΦ
      obtain ⟨b, hb⟩ := exists_mem_tsupport_of_mem_tsupport_finsetSum _ h_sum
      have hcore := tsupport_timeModCoreTestFn_subset D.hm
        (dualModeWavepacket D b α (lorentzModeWavepacket P.modeData A b (s i) (f i)))
        _ _ _ r₁ hr₁ t hb
      obtain ⟨ht_bd, v', hv', hsp_bd⟩ := tsupport_velocityConeCutoff_large_time D.hm
        (dualModeWavepacket D b α (lorentzModeWavepacket P.modeData A b (s i) (f i)))
        r₁ hr₁ ht hcore
      have hv_lor := velocitySupport_dualModeWavepacket_subset D b α
        (lorentzModeWavepacket P.modeData A b (s i) (f i)) hv'
      obtain ⟨q, hq, rfl⟩ := hv_lor
      obtain ⟨p, hp, hq_eq⟩ := tsupport_lorentzModeWavepacket_subset P.modeData A b (s i) (f i) hq
      subst hq_eq
      have h_t : |x 0 0 - t| ≤ (2 * r₁) * |t| := by linarith [mul_nonneg hr₁.le ht_pos.le]
      have h_sp : ‖spatialPart (x 0) - t • velocityVec m p‖ ≤ (2 * r₁) * |t| := by
        have htri : ‖spatialPart (x 0) - t • velocityVec m p‖ ≤
            ‖spatialPart (x 0) - t • velocityVec m (massShellBoost m A p)‖ +
              ‖t • (velocityVec m (massShellBoost m A p) - velocityVec m p)‖ := by
          have h : spatialPart (x 0) - t • velocityVec m p =
              (spatialPart (x 0) - t • velocityVec m (massShellBoost m A p)) +
                t • (velocityVec m (massShellBoost m A p) - velocityVec m p) := by
            rw [smul_sub]
            abel
          rw [h]
          exact norm_add_le _ _
        have hshift : ‖t • (velocityVec m (massShellBoost m A p) - velocityVec m p)‖ ≤
            r₁ * |t| := by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hA_vel i p hp) ht_pos.le
        linarith
      exact ⟨h_t, velocityVec m p, ⟨p, hp, rfl⟩, h_sp⟩
  have hsp : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ∀ (j k : Fin r), j.val < k.val → ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        (x₁ ∈ tsupport (Ψ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) ∨
          x₁ ∈ tsupport (Φ_core j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ)) →
        x₂ ∈ tsupport (Ψ_core k t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0) := by
    refine ⟨1, zero_lt_one, fun t ht j k hjk α₁ α₂ x₁ x₂ hx₁ hx₂ => ?_⟩
    obtain ⟨hx₁t, hx₁s⟩ := h_cone_lor j t ht α₁ x₁ hx₁
    obtain ⟨hx₂t, hx₂s⟩ := h_cone_lor k t ht α₂ x₂ (Or.inl hx₂)
    have hR : 0 ≤ 2 * r₁ := by positivity
    have hgap : (2 * r₁) + (2 * r₁) < d_sep - ((2 * r₁) + (2 * r₁)) := by
      dsimp [r₁]
      linarith
    have hjk_ne : j ≠ k := Fin.ne_of_lt hjk
    exact is_spacelike_of_cone_bounds ht hR hR hgap
      (fun v₁ hv₁ v₂ hv₂ => h_sep j k hjk_ne v₁ hv₁ v₂ hv₂) hx₁t hx₁s hx₂t hx₂s
  have hone : ∀ (j : Fin r) (t : ℝ),
      wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Ψ j t)) =
        wightmanIndexedVec D.wightman.WData 1 (indexedChain ι 1 (fun _ => Φ j t)) :=
    fun j t => wightmanIndexedVec_one_lorentz_eq_sum P A (s j) (f j) t t
  have h_zero_diff := tendsto_indexedChain_sub_zero_of_oneParticle_eq D r Ψ Φ Ψ_core Φ_core
    hΨ_poly hΦ_poly hΨc_poly hΦc_poly hΨ_tail hΦ_tail hsp hone hF_inv
  have h_lhs_tend : Tendsto
      (fun t : ℝ => wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t)))
      F (𝓝 (P.lorentzEquiv A (L r s f hf))) := by
    have h_eq :
        (fun t : ℝ => wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ i t))) =
        fun t => P.lorentzEquiv A (haagRuelleChainVec D r s f t) := by
      funext t
      exact (wightmanSpinorLorentz_indexedChain D.wightman.WData D.wightman.poincare A r _).symm
    rw [h_eq]
    exact (P.lorentzEquiv A).isometry.continuous.tendsto _ |>.comp (hL r s f hf)
  have h_rhs_tend : Tendsto
      (fun t : ℝ => wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ i t)))
      F (𝓝 (∑ s' : Fin r → Fin P.mode.ν,
        L r s' (fun i => lorentzModeWavepacket P.modeData A (s' i) (s i) (f i))
          (fun _ _ hij =>
            velocityDisjoint_lorentzModeWavepacket P.modeData A _ _ _ _ (hf hij)))) := by
    have h_sum_eq :
        (fun t : ℝ => wightmanIndexedVec D.wightman.WData r
          (indexedChain ι r (fun i => Φ i t))) =
        fun t => ∑ s' : Fin r → Fin P.mode.ν, haagRuelleChainVec D r s'
          (fun i => lorentzModeWavepacket P.modeData A (s' i) (s i) (f i)) t := by
      funext t
      have hΦ_pi : (fun i : Fin r => Φ i t) =
          fun i => ∑ b : Fin P.mode.ν,
            haagRuelleIndexedTest D b (lorentzModeWavepacket P.modeData A b (s i) (f i)) t := by
        ext i γ x
        dsimp [Φ]
        rw [Finset.sum_apply, schwartzMap_sum_apply]
      rw [hΦ_pi]
      exact wightmanIndexedVec_indexedChain_finsetSum_pi D.wightman.WData r _
    rw [h_sum_eq]
    exact tendsto_finsetSum Finset.univ fun s' _ =>
      hL r s' (fun i => lorentzModeWavepacket P.modeData A (s' i) (s i) (f i))
        (fun _ _ hij => velocityDisjoint_lorentzModeWavepacket P.modeData A _ _ _ _ (hf hij))
  exact sub_eq_zero.mp (tendsto_nhds_unique (h_lhs_tend.sub h_rhs_tend) h_zero_diff)

omit [Fintype ι] [DecidableEq ι] in
lemma exists_oneParam_uniform_velocitySep
    {m : ℝ} (hm : 0 < m) (G : ℂ → SL2C) (hG_cont : Continuous G)
    (r' : ℕ) (f : Fin (r' + 1) → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin (r' + 1) => VelocityDisjoint m (f i) (f j)) (z : ℂ) :
    ∃ d_tube : ℝ, 0 < d_tube ∧
      ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (i j : Fin (r' + 1)), i ≠ j →
          ∀ p ∈ tsupport (f i).amp, ∀ q ∈ tsupport (f j).amp,
            d_tube ≤ ‖velocityVec m (massShellBoost m (G ((u : ℂ) * z)) p) -
              velocityVec m (massShellBoost m (G ((u : ℂ) * z)) q)‖ := by
  classical
  have h_pair : ∀ ij : Fin (r' + 1) × Fin (r' + 1), ∃ d : ℝ, 0 < d ∧
      (ij.1 ≠ ij.2 → ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        ∀ p ∈ tsupport (f ij.1).amp, ∀ q ∈ tsupport (f ij.2).amp,
          d ≤ ‖velocityVec m (massShellBoost m (G ((u : ℂ) * z)) p) -
            velocityVec m (massShellBoost m (G ((u : ℂ) * z)) q)‖) := by
    intro ij
    by_cases hij : ij.1 ≠ ij.2
    · let K_ij : Set (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
        Set.Icc (0 : ℝ) 1 ×ˢ (tsupport (f ij.1).amp ×ˢ tsupport (f ij.2).amp)
      by_cases hne : K_ij.Nonempty
      · let φ : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun upq =>
          ‖velocityVec m (massShellBoost m (G ((upq.1 : ℂ) * z)) upq.2.1) -
            velocityVec m (massShellBoost m (G ((upq.1 : ℂ) * z)) upq.2.2)‖
        have hK_cpct : IsCompact K_ij :=
          isCompact_Icc.prod
            ((f ij.1).compactSupport.isCompact.prod (f ij.2).compactSupport.isCompact)
        have hφ_cont : Continuous φ := by
          have hG_sub : Continuous (fun upq : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
              G ((upq.1 : ℂ) * z)) :=
            hG_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
          have h_mb1 : Continuous (fun upq : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
              massShellBoost m (G ((upq.1 : ℂ) * z)) upq.2.1) :=
            continuous_massShellBoost_comp hG_sub (continuous_fst.comp continuous_snd)
          have h_mb2 : Continuous (fun upq : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
              massShellBoost m (G ((upq.1 : ℂ) * z)) upq.2.2) :=
            continuous_massShellBoost_comp hG_sub (continuous_snd.comp continuous_snd)
          exact (((continuous_velocityVec hm).comp h_mb1).sub
            ((continuous_velocityVec hm).comp h_mb2)).norm
        obtain ⟨upq₀, hmem, hmin⟩ := hK_cpct.exists_isMinOn hne hφ_cont.continuousOn
        have hne_0 : φ upq₀ ≠ 0 := by
          intro h0
          dsimp only [φ] at h0
          rw [norm_eq_zero, sub_eq_zero] at h0
          have hmb := velocityVec_injective hm h0
          have hpq := massShellBoost_injOn hm (G ((upq₀.1 : ℂ) * z)) trivial trivial hmb
          have hdisj := (velocityDisjoint_iff_tsupport_disjoint hm (f ij.1) (f ij.2)).mp (hf hij)
          exact Set.disjoint_left.mp hdisj hmem.2.1 (hpq ▸ hmem.2.2)
        have hpos : 0 < φ upq₀ := lt_of_le_of_ne (norm_nonneg _) hne_0.symm
        refine ⟨φ upq₀, hpos, fun _ u hu p hp q hq => ?_⟩
        have hmem_upq : (u, (p, q)) ∈ K_ij := ⟨hu, hp, hq⟩
        have h_le : φ upq₀ ≤ φ (u, (p, q)) := hmin hmem_upq
        exact h_le
      · exact ⟨1, zero_lt_one, fun _ u hu p hp q hq =>
          False.elim (hne ⟨(u, (p, q)), hu, hp, hq⟩)⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hij h)⟩
  choose d_ij hd_pos hd_sep using h_pair
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d_ij,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ => hd_pos ij,
    fun u hu i j hij p hp q hq => ?_⟩
  exact (Finset.inf'_le d_ij (Finset.mem_univ (i, j))).trans (hd_sep (i, j) hij u hu p hp q hq)

omit [Fintype ι] [DecidableEq ι] in
lemma exists_oneParam_step_count
    {m : ℝ} (hm : 0 < m) (G : ℂ → SL2C) (hG_cont : Continuous G) (hG_zero : G 0 = 1)
    (K_all : Set (Fin 3 → ℝ)) (hK_cpct : IsCompact K_all)
    {r₁ eps_mat : ℝ} (hr₁ : 0 < r₁) (heps : 0 < eps_mat) (z : ℂ) :
    ∃ N : ℕ, 0 < N ∧
      (∀ μ ν : Fin 4,
        |lorentzOfSL2C (G (z / (N : ℂ))) μ ν -
          (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| ≤ eps_mat) ∧
      (∀ q ∈ K_all,
        ‖velocityVec m (massShellBoost m (G (z / (N : ℂ))) q) - velocityVec m q‖ ≤ r₁) := by
  classical
  have h_mat_ev : ∀ μ ν : Fin 4, ∀ᶠ w : ℂ in 𝓝 0,
      |lorentzOfSL2C (G w) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| ≤ eps_mat := by
    intro μ ν
    have hcont_at : ContinuousAt
        (fun w : ℂ => lorentzOfSL2C (G w) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) 0 :=
      (((continuous_lorentzOfSL2C_entry μ ν).comp hG_cont).sub continuous_const).continuousAt
    have h0 : lorentzOfSL2C (G 0) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν = 0 := by
      rw [hG_zero, lorentzOfSL2C_one, sub_self]
    have h_tend := hcont_at.tendsto
    rw [h0] at h_tend
    have h_ball : ∀ᶠ w : ℂ in 𝓝 0,
        dist (lorentzOfSL2C (G w) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) 0 < eps_mat :=
      h_tend (Metric.ball_mem_nhds 0 heps)
    exact h_ball.mono fun w hw => by
      rw [Real.dist_eq, sub_zero] at hw
      exact hw.le
  have h_mat_all : ∀ᶠ w : ℂ in 𝓝 0, ∀ μ ν : Fin 4,
      |lorentzOfSL2C (G w) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| ≤ eps_mat := by
    have h1 : ∀ μ : Fin 4, ∀ᶠ w : ℂ in 𝓝 0, ∀ ν : Fin 4,
        |lorentzOfSL2C (G w) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| ≤ eps_mat :=
      fun μ => Filter.eventually_all.mpr (h_mat_ev μ)
    exact Filter.eventually_all.mpr h1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp h_mat_all
  let ψ : ℂ × (Fin 3 → ℝ) → ℝ := fun wp =>
    ‖velocityVec m (massShellBoost m (G wp.1) wp.2) - velocityVec m wp.2‖
  have hψ_cont : Continuous ψ := by
    have h_mb : Continuous (fun wp : ℂ × (Fin 3 → ℝ) => massShellBoost m (G wp.1) wp.2) :=
      continuous_massShellBoost_comp (hG_cont.comp continuous_fst) continuous_snd
    exact (((continuous_velocityVec hm).comp h_mb).sub
      ((continuous_velocityVec hm).comp continuous_snd)).norm
  have hψ_local : ∀ p : Fin 3 → ℝ,
      ∃ δ_p > 0, ∃ ε_p > 0, ∀ w ∈ Metric.ball (0 : ℂ) δ_p,
        ∀ q ∈ Metric.ball p ε_p, ψ (w, q) ≤ r₁ := fun p => by
    have h0 : ψ (0, p) = 0 := by
      dsimp [ψ]
      rw [hG_zero, massShellBoost_one, sub_self, norm_zero]
    have h_nhds := (hψ_cont.continuousAt (x := (0, p))).tendsto
      (Metric.ball_mem_nhds (ψ (0, p)) hr₁)
    rw [nhds_prod_eq] at h_nhds
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h_nhds
    obtain ⟨δ_p, hδ_p_pos, hδ_p⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨ε_p, hε_p_pos, hε_p⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨δ_p, hδ_p_pos, ε_p, hε_p_pos, fun w hw q hq => ?_⟩
    have hmem := hUV (Set.mk_mem_prod (hδ_p hw) (hε_p hq))
    change ψ (w, q) ∈ Metric.ball (ψ (0, p)) r₁ at hmem
    rw [h0, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.le
  choose δ_p hδp_pos ε_p hεp_pos h_loc using hψ_local
  obtain ⟨t_cov, ht_cov⟩ := hK_cpct.elim_finite_subcover
    (fun p => Metric.ball p (ε_p p)) (fun p => Metric.isOpen_ball)
    fun p _ => Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hεp_pos p)⟩
  let δ₂ : ℝ := if hne : t_cov.Nonempty then t_cov.inf' hne δ_p else 1
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδp_pos p
    · exact zero_lt_one
  have hδ₂ : ∀ w ∈ Metric.ball (0 : ℂ) δ₂, ∀ q ∈ K_all, ψ (w, q) ≤ r₁ := by
    intro w hw q hq
    have hmem := ht_cov hq
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨p, hp_cov, hq_ball⟩ := hmem
    have hne : t_cov.Nonempty := ⟨p, hp_cov⟩
    have hle : δ₂ ≤ δ_p p := by
      dsimp [δ₂]
      rw [dite_eq_left hne]
      exact Finset.inf'_le δ_p hp_cov
    have hw_p : w ∈ Metric.ball (0 : ℂ) (δ_p p) :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) hle)
    exact h_loc p w hw_p q hq_ball
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨M_n, hMn⟩ := exists_nat_gt (‖z‖ / δ)
  let N : ℕ := max 1 M_n
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_n)
  have hN_gt : ‖z‖ / δ < (N : ℝ) := lt_of_lt_of_le hMn (by exact_mod_cast le_max_right 1 M_n)
  have h_step_norm : ‖z / (N : ℂ)‖ < δ := by
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rw [Complex.norm_div, Complex.norm_natCast, div_lt_iff₀ hN_real_pos]
    exact (div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _)
  have h_ball1 : z / (N : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ :=
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le h_step_norm (min_le_left _ _))
  have h_ball2 : z / (N : ℂ) ∈ Metric.ball (0 : ℂ) δ₂ :=
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le h_step_norm (min_le_right _ _))
  exact ⟨N, hN_pos, hδ₁ h_ball1, fun q hq => hδ₂ (z / (N : ℂ)) h_ball2 q hq⟩

lemma lorentz_waveOp_of_oneParam
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot] (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0))
    (L : ∀ (r : ℕ), (Fin r → Fin P.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → P.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec P.toIsolatedMassShellData r s f)
      F (𝓝 (L r s f hf)))
    (W : SymmFockHilbert P.mode.ν η →ₗᵢ[ℂ] P.Hilbert)
    (hW : ∀ (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      W (symmFockMultiParticleVec P.mode.ν η P.mode.hη r s f) = L r s f hf)
    (G : ℂ → SL2C) (hG_cont : Continuous G) (hG_zero : G 0 = 1)
    (hG_add : ∀ w₁ w₂ : ℂ, G (w₁ + w₂) = G w₁ * G w₂)
    (z : ℂ) (Ψ : SymmFockHilbert P.mode.ν η) :
    P.lorentzEquiv (G z) (W Ψ) = W (P.fockLorentzEquiv (G z) Ψ) := by
  let D := P.toIsolatedMassShellData
  have h_on_mp : ∀ (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      P.lorentzEquiv (G z) (W (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f)) =
        W (P.fockLorentzEquiv (G z) (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f)) := by
    intro r s f hf
    rcases r with _ | r'
    · have h_mp0 : symmFockMultiParticleVec D.mode.ν η D.mode.hη 0 s f =
          symmFockVacuum D.mode.ν η :=
        symmFockMultiParticleVec_zero D.mode.ν D.mode.hη s f
      have h_vac0 : L 0 s f hf = D.vacuum := by
        have h_eq : haagRuelleChainVec D 0 s f = fun _ => D.vacuum :=
          funext fun t => haagRuelleChainVec_zero D s f t
        have h_tend := hL 0 s f hf
        rw [h_eq] at h_tend
        exact tendsto_nhds_unique h_tend tendsto_const_nhds
      have h_wvac : W (symmFockVacuum D.mode.ν η) = D.vacuum := by
        rw [← h_mp0, hW 0 s f hf, h_vac0]
      have h_lv : P.lorentzEquiv (G z) D.vacuum = D.vacuum :=
        wightmanSpinorLorentzEquiv_vacuum D.wightman.WData D.wightman.poincare (G z)
      have h_fv : P.fockLorentzEquiv (G z) (symmFockVacuum D.mode.ν η) =
          symmFockVacuum D.mode.ν η :=
        symmFockLorentzEquiv_vacuum P.modeData (G z)
      rw [h_mp0, h_fv, h_wvac, h_lv]
    · obtain ⟨d_tube, hdt_pos, h_tube_sep⟩ :=
        exists_oneParam_uniform_velocitySep D.hm G hG_cont r' f hf z
      let r₁ : ℝ := d_tube / 12
      have hr₁ : 0 < r₁ := by positivity
      let eps_mat : ℝ := r₁ / (4 * (1 + r₁))
      have heps_mat : 0 < eps_mat := by positivity
      let K_all : Set (Fin 3 → ℝ) := ⋃ i : Fin (r' + 1),
        (fun uq : ℝ × (Fin 3 → ℝ) => massShellBoost m (G ((uq.1 : ℂ) * z)) uq.2) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ tsupport (f i).amp)
      have hK_all_cpct : IsCompact K_all := by
        refine isCompact_iUnion fun i => ?_
        have hG_sub : Continuous (fun uq : ℝ × (Fin 3 → ℝ) => G ((uq.1 : ℂ) * z)) :=
          hG_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
        have h_im : Continuous (fun uq : ℝ × (Fin 3 → ℝ) =>
            massShellBoost m (G ((uq.1 : ℂ) * z)) uq.2) :=
          continuous_massShellBoost_comp hG_sub continuous_snd
        exact (isCompact_Icc.prod (f i).compactSupport.isCompact).image h_im
      obtain ⟨N, hN_pos, hA_mat, hA_vel⟩ := exists_oneParam_step_count D.hm G hG_cont hG_zero
        K_all hK_all_cpct hr₁ heps_mat z
      let step_z : ℂ := z / (N : ℂ)
      have h_ind : ∀ k : ℕ, k ≤ N →
          P.lorentzEquiv (G ((k : ℂ) * step_z))
              (W (symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s f)) =
            W (P.fockLorentzEquiv (G ((k : ℂ) * step_z))
              (symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s f)) := by
        intro k hk
        induction k with
        | zero =>
          rw [Nat.cast_zero, zero_mul, hG_zero]
          have hl1 : P.lorentzEquiv 1
              (W (symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s f)) =
              W (symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s f) := by
            change wightmanSpinorLorentzEquiv D.wightman.WData D.wightman.poincare 1 _ = _
            rw [wightmanSpinorLorentzEquiv_one]
            rfl
          have hf1 : P.fockLorentzEquiv 1
              (symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s f) =
              symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s f := by
            dsimp [PoincareIsolatedMassShellData.fockLorentzEquiv]
            rw [symmFockLorentzEquiv_one]
            rfl
          rw [hl1, hf1]
        | succ k ih =>
          have hk_le : k ≤ N := Nat.le_of_succ_le hk
          have ih_k := ih hk_le
          have h_add_eq : ((k + 1 : ℕ) : ℂ) * step_z = step_z + (k : ℂ) * step_z := by
            push_cast
            ring
          rw [h_add_eq, hG_add]
          let A_k := G ((k : ℂ) * step_z)
          have h_mul_l : ∀ x : P.Hilbert,
              P.lorentzEquiv (G step_z * A_k) x =
                P.lorentzEquiv (G step_z) (P.lorentzEquiv A_k x) :=
            fun x => wightmanSpinorLorentzEquiv_mul D.wightman.WData D.wightman.poincare _ _ x
          have h_mul_f : ∀ x : SymmFockHilbert D.mode.ν η,
              P.fockLorentzEquiv (G step_z * A_k) x =
                P.fockLorentzEquiv (G step_z) (P.fockLorentzEquiv A_k x) :=
            fun x => symmFockLorentzEquiv_mul P.modeData _ _ x
          rw [h_mul_l, ih_k, h_mul_f]
          dsimp [PoincareIsolatedMassShellData.fockLorentzEquiv]
          rw [symmFockLorentzEquiv_multiParticleVec, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s_k _ => ?_
          let g_k : Fin (r' + 1) → SmoothWavepacket := fun i =>
            lorentzModeWavepacket P.modeData A_k (s_k i) (s i) (f i)
          have hg_disj : Pairwise fun i j : Fin (r' + 1) => VelocityDisjoint m (g_k i) (g_k j) :=
            fun _ _ hij => velocityDisjoint_lorentzModeWavepacket P.modeData A_k _ _ _ _ (hf hij)
          have hu_mem : ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one (by exact_mod_cast hN_pos)]
            exact_mod_cast hk_le
          have hAk_eq : A_k = G (((((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * z) := by
            dsimp [A_k, step_z]
            congr 1
            push_cast
            ring
          have hgk_sep : ∀ (i j : Fin (r' + 1)), i ≠ j →
              ∀ v₁ ∈ velocitySupport m (g_k i), ∀ v₂ ∈ velocitySupport m (g_k j),
                d_tube ≤ ‖v₁ - v₂‖ := by
            intro i j hij v₁ hv₁ v₂ hv₂
            obtain ⟨q₁, hq₁, rfl⟩ := hv₁
            obtain ⟨q₂, hq₂, rfl⟩ := hv₂
            obtain ⟨p₁, hp₁, rfl⟩ := tsupport_lorentzModeWavepacket_subset P.modeData A_k (s_k i)
              (s i) (f i) hq₁
            obtain ⟨p₂, hp₂, rfl⟩ := tsupport_lorentzModeWavepacket_subset P.modeData A_k (s_k j)
              (s j) (f j) hq₂
            rw [hAk_eq]
            exact h_tube_sep ((k : ℝ) / (N : ℝ)) hu_mem i j hij p₁ hp₁ p₂ hp₂
          have hgk_vel : ∀ (i : Fin (r' + 1)) (q : Fin 3 → ℝ), q ∈ tsupport (g_k i).amp →
              ‖velocityVec m (massShellBoost m (G step_z) q) - velocityVec m q‖ ≤ r₁ := by
            intro i q hq
            obtain ⟨p, hp, rfl⟩ := tsupport_lorentzModeWavepacket_subset P.modeData A_k (s_k i)
              (s i) (f i) hq
            have hmemK : massShellBoost m A_k p ∈ K_all := by
              rw [hAk_eq, Set.mem_iUnion]
              exact ⟨i, ((k : ℝ) / (N : ℝ), p), ⟨hu_mem, hp⟩, rfl⟩
            exact hA_vel _ hmemK
          rw [hW (r' + 1) s_k g_k hg_disj]
          have h_small := lorentz_haagRuelleLimit_of_small P hF_inv L hL (r' + 1) s_k g_k hg_disj
            d_tube hdt_pos hgk_sep (G step_z) hA_mat hgk_vel
          rw [h_small]
          change (∑ s' : Fin (r' + 1) → Fin P.mode.ν, L (r' + 1) s' _ _) =
            W (symmFockLorentzEquiv P.modeData (G step_z)
              (symmFockMultiParticleVec D.mode.ν η D.mode.hη (r' + 1) s_k g_k))
          rw [symmFockLorentzEquiv_multiParticleVec, map_sum]
          refine Finset.sum_congr rfl fun s' _ => ?_
          exact (hW (r' + 1) s' _ _).symm
      have h_final := h_ind N le_rfl
      have hNz : ((N : ℂ) * step_z) = z := by
        dsimp [step_z]
        have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
        exact mul_div_cancel₀ z hN_ne
      rwa [hNz] at h_final
  let S_gen : Submodule ℂ (SymmFockHilbert D.mode.ν η) :=
    Submodule.span ℂ (Set.range (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1))
  have h_dense : Dense (S_gen : Set (SymmFockHilbert D.mode.ν η)) :=
    dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη
  have h_on_span : ∀ v ∈ S_gen, P.lorentzEquiv (G z) (W v) =
      W (P.fockLorentzEquiv (G z) v) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨r, s, f, hf⟩, rfl⟩
      exact h_on_mp r s f hf
    · simp
    · intro u w _ _ hu hw
      rw [map_add, map_add, map_add, map_add, hu, hw]
    · intro c u _ hu
      rw [map_smul, map_smul, map_smul, map_smul, hu]
  have hL_cont : Continuous (fun v => P.lorentzEquiv (G z) (W v)) :=
    (P.lorentzEquiv (G z)).isometry.continuous.comp W.continuous
  have hR_cont : Continuous (fun v => W (P.fockLorentzEquiv (G z) v)) :=
    W.continuous.comp (P.fockLorentzEquiv (G z)).isometry.continuous
  exact h_dense.induction h_on_span (isClosed_eq hL_cont hR_cont) Ψ

lemma lorentz_waveOp
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    {F : Filter ℝ} [F.NeBot] (hF_inv : Tendsto (fun t : ℝ => (1 + |t|)⁻¹) F (𝓝 0))
    (L : ∀ (r : ℕ), (Fin r → Fin P.mode.ν) → (f : Fin r → SmoothWavepacket) →
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) → P.Hilbert)
    (hL : ∀ r s f hf, Tendsto (haagRuelleChainVec P.toIsolatedMassShellData r s f)
      F (𝓝 (L r s f hf)))
    (W : SymmFockHilbert P.mode.ν η →ₗᵢ[ℂ] P.Hilbert)
    (hW : ∀ (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      W (symmFockMultiParticleVec P.mode.ν η P.mode.hη r s f) = L r s f hf)
    (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    P.lorentzEquiv A (W Ψ) = W (P.fockLorentzEquiv A Ψ) := by
  have h_gen := sl2c_generated_by_upper_lower A
  induction h_gen generalizing Ψ with
  | upper z =>
    let G : ℂ → SL2C := fun w => ⟨!![1, w; (0 : ℂ), 1], sl2c_upper_det_u w⟩
    refine lorentz_waveOp_of_oneParam P hF_inv L hL W hW G continuous_sl2cUpper ?_ ?_ z Ψ
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [G]
    · intro w₁ w₂
      apply Subtype.ext
      change (G (w₁ + w₂)).1 = (G w₁).1 * (G w₂).1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, add_comm]
  | lower z =>
    let G : ℂ → SL2C := fun w => ⟨!![1, (0 : ℂ); w, 1], sl2c_lower_det_l w⟩
    refine lorentz_waveOp_of_oneParam P hF_inv L hL W hW G continuous_sl2cLower ?_ ?_ z Ψ
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [G]
    · intro w₁ w₂
      apply Subtype.ext
      change (G (w₁ + w₂)).1 = (G w₁).1 * (G w₂).1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply]
  | one =>
    have hl1 : P.lorentzEquiv 1 (W Ψ) = W Ψ := by
      change wightmanSpinorLorentzEquiv P.wightman.WData P.wightman.poincare 1 (W Ψ) = W Ψ
      rw [wightmanSpinorLorentzEquiv_one]
      rfl
    have hf1 : P.fockLorentzEquiv 1 Ψ = Ψ := by
      dsimp [PoincareIsolatedMassShellData.fockLorentzEquiv]
      rw [symmFockLorentzEquiv_one]
      rfl
    rw [hl1, hf1]
  | @mul A₁ B₁ _ _ ihA ihB =>
    have h_mul_l : ∀ x : P.Hilbert,
        P.lorentzEquiv (A₁ * B₁) x = P.lorentzEquiv A₁ (P.lorentzEquiv B₁ x) :=
      fun x => wightmanSpinorLorentzEquiv_mul P.wightman.WData P.wightman.poincare A₁ B₁ x
    have h_mul_f : ∀ x : SymmFockHilbert P.mode.ν η,
        P.fockLorentzEquiv (A₁ * B₁) x = P.fockLorentzEquiv A₁ (P.fockLorentzEquiv B₁ x) :=
      fun x => symmFockLorentzEquiv_mul P.modeData A₁ B₁ x
    rw [h_mul_l, ihB Ψ, ihA _, h_mul_f]
  | @inv B _ ihB =>
    have h_mul_l : ∀ x : P.Hilbert,
        P.lorentzEquiv (B⁻¹ * B) x = P.lorentzEquiv B⁻¹ (P.lorentzEquiv B x) :=
      fun x => wightmanSpinorLorentzEquiv_mul P.wightman.WData P.wightman.poincare B⁻¹ B x
    have hl1 : P.lorentzEquiv 1 (W (P.fockLorentzEquiv B⁻¹ Ψ)) =
        W (P.fockLorentzEquiv B⁻¹ Ψ) := by
      change wightmanSpinorLorentzEquiv P.wightman.WData P.wightman.poincare 1 _ = _
      rw [wightmanSpinorLorentzEquiv_one]
      rfl
    have h_mul_f : P.fockLorentzEquiv B (P.fockLorentzEquiv B⁻¹ Ψ) = Ψ := by
      dsimp [PoincareIsolatedMassShellData.fockLorentzEquiv]
      rw [← symmFockLorentzEquiv_mul, mul_inv_cancel, symmFockLorentzEquiv_one]
      rfl
    have h_eq := ihB (P.fockLorentzEquiv B⁻¹ Ψ)
    rw [h_mul_f] at h_eq
    have h_app := congrArg (P.lorentzEquiv B⁻¹) h_eq
    rw [← h_mul_l, inv_mul_cancel, hl1] at h_app
    exact h_app.symm

theorem lorentz_mollerWaveOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    P.lorentzEquiv A (mollerWaveOut P.toIsolatedMassShellData Ψ) =
      mollerWaveOut P.toIsolatedMassShellData (P.fockLorentzEquiv A Ψ) :=
  lorentz_waveOp P tendsto_inv_one_add_abs_atTop
    (haagRuelleOutVec P.toIsolatedMassShellData)
    (tendsto_haagRuelleChainVec_atTop P.toIsolatedMassShellData)
    (mollerWaveOut P.toIsolatedMassShellData)
    (mollerWaveOut_symmFockMultiParticleVec P.toIsolatedMassShellData) A Ψ

theorem lorentz_mollerWaveIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    P.lorentzEquiv A (mollerWaveIn P.toIsolatedMassShellData Ψ) =
      mollerWaveIn P.toIsolatedMassShellData (P.fockLorentzEquiv A Ψ) :=
  lorentz_waveOp P tendsto_inv_one_add_abs_atBot
    (haagRuelleInVec P.toIsolatedMassShellData)
    (tendsto_haagRuelleChainVec_atBot P.toIsolatedMassShellData)
    (mollerWaveIn P.toIsolatedMassShellData)
    (mollerWaveIn_symmFockMultiParticleVec P.toIsolatedMassShellData) A Ψ

theorem poincare_mollerWaveOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    P.poincareEquiv a A (mollerWaveOut P.toIsolatedMassShellData Ψ) =
      mollerWaveOut P.toIsolatedMassShellData (P.fockPoincareEquiv a A Ψ) := by
  rw [P.poincareEquiv_eq_translate_lorentz, lorentz_mollerWaveOut P A Ψ,
    translate_mollerWaveOut P.toIsolatedMassShellData a _]
  rfl

theorem poincare_mollerWaveIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    P.poincareEquiv a A (mollerWaveIn P.toIsolatedMassShellData Ψ) =
      mollerWaveIn P.toIsolatedMassShellData (P.fockPoincareEquiv a A Ψ) := by
  rw [P.poincareEquiv_eq_translate_lorentz, lorentz_mollerWaveIn P A Ψ,
    translate_mollerWaveIn P.toIsolatedMassShellData a _]
  rfl

theorem lorentz_haagRuelleOutVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    P.lorentzEquiv A (haagRuelleOutVec P.toIsolatedMassShellData r s f hf) =
      ∑ s' : Fin r → Fin P.mode.ν,
        haagRuelleOutVec P.toIsolatedMassShellData r s'
          (fun i => lorentzModeWavepacket P.modeData A (s' i) (s i) (f i))
          (fun _ _ hij =>
            velocityDisjoint_lorentzModeWavepacket P.modeData A _ _ _ _ (hf hij)) := by
  have h_eq := lorentz_mollerWaveOut P A
    (symmFockMultiParticleVec P.mode.ν η P.mode.hη r s f)
  rw [mollerWaveOut_symmFockMultiParticleVec P.toIsolatedMassShellData r s f hf,
    PoincareIsolatedMassShellData.fockLorentzEquiv, symmFockLorentzEquiv_multiParticleVec,
    map_sum] at h_eq
  rw [h_eq]
  refine Finset.sum_congr rfl fun s' _ => ?_
  exact mollerWaveOut_symmFockMultiParticleVec P.toIsolatedMassShellData r s' _ _

theorem lorentz_haagRuelleInVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (r : ℕ) (s : Fin r → Fin P.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    P.lorentzEquiv A (haagRuelleInVec P.toIsolatedMassShellData r s f hf) =
      ∑ s' : Fin r → Fin P.mode.ν,
        haagRuelleInVec P.toIsolatedMassShellData r s'
          (fun i => lorentzModeWavepacket P.modeData A (s' i) (s i) (f i))
          (fun _ _ hij =>
            velocityDisjoint_lorentzModeWavepacket P.modeData A _ _ _ _ (hf hij)) := by
  have h_eq := lorentz_mollerWaveIn P A
    (symmFockMultiParticleVec P.mode.ν η P.mode.hη r s f)
  rw [mollerWaveIn_symmFockMultiParticleVec P.toIsolatedMassShellData r s f hf,
    PoincareIsolatedMassShellData.fockLorentzEquiv, symmFockLorentzEquiv_multiParticleVec,
    map_sum] at h_eq
  rw [h_eq]
  refine Finset.sum_congr rfl fun s' _ => ?_
  exact mollerWaveIn_symmFockMultiParticleVec P.toIsolatedMassShellData r s' _ _

end WaveOperatorIntertwining

section SMatrixPoincareAndCPT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem poincare_mem_asymptoticSubspaceOut_iff
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) (x : P.Hilbert) :
    P.poincareEquiv a A x ∈ AsymptoticSubspaceOut P.toIsolatedMassShellData ↔
      x ∈ AsymptoticSubspaceOut P.toIsolatedMassShellData := by
  constructor
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveOut P.toIsolatedMassShellData Ψ = P.poincareEquiv a A x at hΨ
    refine LinearMap.mem_range.mpr ⟨(P.fockPoincareEquiv a A).symm Ψ, ?_⟩
    change mollerWaveOut P.toIsolatedMassShellData ((P.fockPoincareEquiv a A).symm Ψ) = x
    apply (P.poincareEquiv a A).injective
    rw [poincare_mollerWaveOut, LinearIsometryEquiv.apply_symm_apply]
    exact hΨ
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveOut P.toIsolatedMassShellData Ψ = x at hΨ
    refine LinearMap.mem_range.mpr ⟨P.fockPoincareEquiv a A Ψ, ?_⟩
    change mollerWaveOut P.toIsolatedMassShellData (P.fockPoincareEquiv a A Ψ) =
      P.poincareEquiv a A x
    rw [← hΨ, poincare_mollerWaveOut]

theorem poincare_mem_asymptoticSubspaceIn_iff
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) (x : P.Hilbert) :
    P.poincareEquiv a A x ∈ AsymptoticSubspaceIn P.toIsolatedMassShellData ↔
      x ∈ AsymptoticSubspaceIn P.toIsolatedMassShellData := by
  constructor
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveIn P.toIsolatedMassShellData Ψ = P.poincareEquiv a A x at hΨ
    refine LinearMap.mem_range.mpr ⟨(P.fockPoincareEquiv a A).symm Ψ, ?_⟩
    change mollerWaveIn P.toIsolatedMassShellData ((P.fockPoincareEquiv a A).symm Ψ) = x
    apply (P.poincareEquiv a A).injective
    rw [poincare_mollerWaveIn, LinearIsometryEquiv.apply_symm_apply]
    exact hΨ
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveIn P.toIsolatedMassShellData Ψ = x at hΨ
    refine LinearMap.mem_range.mpr ⟨P.fockPoincareEquiv a A Ψ, ?_⟩
    change mollerWaveIn P.toIsolatedMassShellData (P.fockPoincareEquiv a A Ψ) =
      P.poincareEquiv a A x
    rw [← hΨ, poincare_mollerWaveIn]

theorem pct_mem_asymptoticSubspaceOut_iff_in
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell) (x : P.Hilbert) :
    P.pctEquiv hε x ∈ AsymptoticSubspaceOut P.toIsolatedMassShellData ↔
      x ∈ AsymptoticSubspaceIn P.toIsolatedMassShellData := by
  constructor
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveOut P.toIsolatedMassShellData Ψ = P.pctEquiv hε x at hΨ
    refine LinearMap.mem_range.mpr ⟨(P.fockPCTEquiv hε hC_pct).symm Ψ, ?_⟩
    change mollerWaveIn P.toIsolatedMassShellData ((P.fockPCTEquiv hε hC_pct).symm Ψ) = x
    apply (P.pctEquiv hε).injective
    rw [pct_mollerWaveIn P hε hC_pct, LinearIsometryEquiv.apply_symm_apply]
    exact hΨ
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveIn P.toIsolatedMassShellData Ψ = x at hΨ
    refine LinearMap.mem_range.mpr ⟨P.fockPCTEquiv hε hC_pct Ψ, ?_⟩
    change mollerWaveOut P.toIsolatedMassShellData (P.fockPCTEquiv hε hC_pct Ψ) = P.pctEquiv hε x
    rw [← hΨ, pct_mollerWaveIn P hε hC_pct]

theorem pct_mem_asymptoticSubspaceIn_iff_out
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell) (x : P.Hilbert) :
    P.pctEquiv hε x ∈ AsymptoticSubspaceIn P.toIsolatedMassShellData ↔
      x ∈ AsymptoticSubspaceOut P.toIsolatedMassShellData := by
  constructor
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveIn P.toIsolatedMassShellData Ψ = P.pctEquiv hε x at hΨ
    refine LinearMap.mem_range.mpr ⟨(P.fockPCTEquiv hε hC_pct).symm Ψ, ?_⟩
    change mollerWaveOut P.toIsolatedMassShellData ((P.fockPCTEquiv hε hC_pct).symm Ψ) = x
    apply (P.pctEquiv hε).injective
    rw [pct_mollerWaveOut P hε hC_pct, LinearIsometryEquiv.apply_symm_apply]
    exact hΨ
  · intro hx
    obtain ⟨Ψ, hΨ⟩ := LinearMap.mem_range.mp hx
    change mollerWaveOut P.toIsolatedMassShellData Ψ = x at hΨ
    refine LinearMap.mem_range.mpr ⟨P.fockPCTEquiv hε hC_pct Ψ, ?_⟩
    change mollerWaveIn P.toIsolatedMassShellData (P.fockPCTEquiv hε hC_pct Ψ) = P.pctEquiv hε x
    rw [← hΨ, pct_mollerWaveOut P hε hC_pct]

theorem pct_image_asymptoticSubspaceOut_eq_in
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell) :
    P.pctEquiv hε '' (AsymptoticSubspaceOut P.toIsolatedMassShellData : Set P.Hilbert) =
      (AsymptoticSubspaceIn P.toIsolatedMassShellData : Set P.Hilbert) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (pct_mem_asymptoticSubspaceIn_iff_out P hε hC_pct x).mpr hx
  · intro hy
    refine ⟨(P.pctEquiv hε).symm y, ?_, LinearIsometryEquiv.apply_symm_apply _ y⟩
    rw [SetLike.mem_coe, ← pct_mem_asymptoticSubspaceIn_iff_out P hε hC_pct,
      LinearIsometryEquiv.apply_symm_apply]
    exact hy

theorem weakAsymptoticCompleteness_iff_pct_mem_out
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell) :
    WeakAsymptoticCompleteness P.toIsolatedMassShellData ↔
      ∀ x : P.Hilbert, P.pctEquiv hε x ∈ AsymptoticSubspaceOut P.toIsolatedMassShellData ↔
        x ∈ AsymptoticSubspaceOut P.toIsolatedMassShellData := by
  constructor
  · intro hweak x
    rw [pct_mem_asymptoticSubspaceOut_iff_in P hε hC_pct x, hweak]
  · intro h_pct
    ext x
    rw [← pct_mem_asymptoticSubspaceOut_iff_in P hε hC_pct x, h_pct x]

theorem scatteringOperatorCLM_comm_lorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    scatteringOperatorCLM P.toIsolatedMassShellData (P.fockLorentzEquiv A Ψ) =
      P.fockLorentzEquiv A (scatteringOperatorCLM P.toIsolatedMassShellData Ψ) := by
  let D := P.toIsolatedMassShellData
  refine ext_inner_left ℂ fun Φ => ?_
  have hR : ⟪Φ, P.fockLorentzEquiv A (scatteringOperatorCLM D Ψ)⟫_ℂ =
      ⟪(P.fockLorentzEquiv A).symm Φ, scatteringOperatorCLM D Ψ⟫_ℂ := by
    conv_lhs => rw [← (P.fockLorentzEquiv A).apply_symm_apply Φ]
    exact (P.fockLorentzEquiv A).inner_map_map _ _
  have h_out : mollerWaveOut D Φ =
      P.lorentzEquiv A (mollerWaveOut D ((P.fockLorentzEquiv A).symm Φ)) := by
    rw [lorentz_mollerWaveOut, LinearIsometryEquiv.apply_symm_apply]
  have hL : ⟪Φ, scatteringOperatorCLM D (P.fockLorentzEquiv A Ψ)⟫_ℂ =
      ⟪(P.fockLorentzEquiv A).symm Φ, scatteringOperatorCLM D Ψ⟫_ℂ := by
    rw [inner_scatteringOperatorCLM, ← lorentz_mollerWaveIn P A Ψ, h_out,
      (P.lorentzEquiv A).inner_map_map, ← inner_scatteringOperatorCLM]
  exact hL.trans hR.symm

theorem scatteringOperatorCLM_comm_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    scatteringOperatorCLM P.toIsolatedMassShellData (P.fockPoincareEquiv a A Ψ) =
      P.fockPoincareEquiv a A (scatteringOperatorCLM P.toIsolatedMassShellData Ψ) := by
  change scatteringOperatorCLM P.toIsolatedMassShellData
      (symmFockMinkowskiTranslate m P.mode.ν η a (P.fockLorentzEquiv A Ψ)) =
    symmFockMinkowskiTranslate m P.mode.ν η a
      (P.fockLorentzEquiv A (scatteringOperatorCLM P.toIsolatedMassShellData Ψ))
  rw [scatteringOperatorCLM_comm_translate P.toIsolatedMassShellData a,
    scatteringOperatorCLM_comm_lorentz P A Ψ]

theorem scatteringOperatorCLM_comp_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (A : SL2C) :
    (scatteringOperatorCLM P.toIsolatedMassShellData).comp
        (P.fockPoincareEquiv a A).toLinearIsometry.toContinuousLinearMap =
      (P.fockPoincareEquiv a A).toLinearIsometry.toContinuousLinearMap.comp
        (scatteringOperatorCLM P.toIsolatedMassShellData) := by
  apply ContinuousLinearMap.ext
  intro Ψ
  exact scatteringOperatorCLM_comm_poincare P a A Ψ

theorem inner_symmFockPCTEquiv_scatteringOperatorCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell)
    (Φ Ψ : SymmFockHilbert P.mode.ν η) :
    ⟪P.fockPCTEquiv hε hC_pct Φ,
        scatteringOperatorCLM P.toIsolatedMassShellData (P.fockPCTEquiv hε hC_pct Ψ)⟫_ℂ =
      ⟪Ψ, scatteringOperatorCLM P.toIsolatedMassShellData Φ⟫_ℂ := by
  let D := P.toIsolatedMassShellData
  rw [inner_scatteringOperatorCLM, ← pct_mollerWaveOut P hε hC_pct Ψ,
    ← pct_mollerWaveIn P hε hC_pct Φ]
  have h_pct := inner_wightmanPCTEquiv D.wightman.WData D.wightman.poincare
    D.wightman.toWightmanAxioms.wightmanPCT hε (mollerWaveIn D Φ) (mollerWaveOut D Ψ)
  change ⟪P.pctEquiv hε (mollerWaveIn D Φ), P.pctEquiv hε (mollerWaveOut D Ψ)⟫_ℂ =
      star ⟪mollerWaveIn D Φ, mollerWaveOut D Ψ⟫_ℂ at h_pct
  have h_swap : star ⟪mollerWaveIn D Φ, mollerWaveOut D Ψ⟫_ℂ =
      ⟪mollerWaveOut D Ψ, mollerWaveIn D Φ⟫_ℂ := inner_conj_symm _ _
  rw [h_pct, h_swap, ← inner_scatteringOperatorCLM]

theorem symmFockPCTEquiv_symm_scatteringOperatorCLM_pct
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell)
    (Ψ : SymmFockHilbert P.mode.ν η) :
    (P.fockPCTEquiv hε hC_pct).symm
        (scatteringOperatorCLM P.toIsolatedMassShellData (P.fockPCTEquiv hε hC_pct Ψ)) =
      (scatteringOperatorCLM P.toIsolatedMassShellData).adjoint Ψ := by
  let D := P.toIsolatedMassShellData
  refine ext_inner_left ℂ fun Φ => ?_
  have h_inn := inner_symmFockPCTEquiv P.modeData hε hC_pct Φ
    ((P.fockPCTEquiv hε hC_pct).symm (scatteringOperatorCLM D (P.fockPCTEquiv hε hC_pct Ψ)))
  change ⟪P.fockPCTEquiv hε hC_pct Φ,
      P.fockPCTEquiv hε hC_pct ((P.fockPCTEquiv hε hC_pct).symm
        (scatteringOperatorCLM D (P.fockPCTEquiv hε hC_pct Ψ)))⟫_ℂ =
    star ⟪Φ, (P.fockPCTEquiv hε hC_pct).symm
      (scatteringOperatorCLM D (P.fockPCTEquiv hε hC_pct Ψ))⟫_ℂ at h_inn
  rw [LinearIsometryEquiv.apply_symm_apply] at h_inn
  have h_star := congrArg star h_inn.symm
  have h_swap : star ⟪Ψ, scatteringOperatorCLM D Φ⟫_ℂ =
      ⟪scatteringOperatorCLM D Φ, Ψ⟫_ℂ := inner_conj_symm _ _
  have h_adj : ⟪scatteringOperatorCLM D Φ, Ψ⟫_ℂ =
      ⟪Φ, (scatteringOperatorCLM D).adjoint Ψ⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right (scatteringOperatorCLM D) Φ Ψ).symm
  rw [star_star, inner_symmFockPCTEquiv_scatteringOperatorCLM P hε hC_pct Φ Ψ,
    h_swap, h_adj] at h_star
  exact h_star

theorem scatteringWeakUnitary_comm_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness P.toIsolatedMassShellData)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    scatteringWeakUnitary P.toIsolatedMassShellData hweak (P.fockPoincareEquiv a A Ψ) =
      P.fockPoincareEquiv a A (scatteringWeakUnitary P.toIsolatedMassShellData hweak Ψ) := by
  simp only [scatteringWeakUnitary_apply]
  exact scatteringOperatorCLM_comm_poincare P a A Ψ

theorem scatteringUnitary_comm_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness P.toIsolatedMassShellData)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert P.mode.ν η) :
    scatteringUnitary P.toIsolatedMassShellData hcomp (P.fockPoincareEquiv a A Ψ) =
      P.fockPoincareEquiv a A (scatteringUnitary P.toIsolatedMassShellData hcomp Ψ) := by
  rw [scatteringUnitary_eq_weak]
  exact scatteringWeakUnitary_comm_poincare P hcomp.toWeak a A Ψ

theorem symmFockPCTEquiv_symm_scatteringWeakUnitary_pct
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell)
    (hweak : WeakAsymptoticCompleteness P.toIsolatedMassShellData)
    (Ψ : SymmFockHilbert P.mode.ν η) :
    (P.fockPCTEquiv hε hC_pct).symm
        (scatteringWeakUnitary P.toIsolatedMassShellData hweak (P.fockPCTEquiv hε hC_pct Ψ)) =
      (scatteringWeakUnitary P.toIsolatedMassShellData hweak).symm Ψ := by
  let D := P.toIsolatedMassShellData
  rw [scatteringWeakUnitary_apply, symmFockPCTEquiv_symm_scatteringOperatorCLM_pct P hε hC_pct Ψ]
  refine ext_inner_left ℂ fun Φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← scatteringWeakUnitary_apply D hweak Φ,
    LinearIsometryEquiv.inner_map_eq_flip]

theorem symmFockPCTEquiv_symm_scatteringUnitary_pct
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (P : PoincareIsolatedMassShellData R S m M η)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η P.C_shell)
    (hcomp : AsymptoticCompleteness P.toIsolatedMassShellData)
    (Ψ : SymmFockHilbert P.mode.ν η) :
    (P.fockPCTEquiv hε hC_pct).symm
        (scatteringUnitary P.toIsolatedMassShellData hcomp (P.fockPCTEquiv hε hC_pct Ψ)) =
      (scatteringUnitary P.toIsolatedMassShellData hcomp).symm Ψ := by
  rw [scatteringUnitary_eq_weak]
  exact symmFockPCTEquiv_symm_scatteringWeakUnitary_pct P hε hC_pct hcomp.toWeak Ψ

end SMatrixPoincareAndCPT

section EuclidPoincareScatteringBridge

structure EuclidPoincareIsolatedMassShellData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (m M : ℝ) (η : ℂ) (𝒮 : SchwingerFamily ι) extends
    EuclidIsolatedMassShellData R S m M η 𝒮 where
  contDiff_w : ∀ (s : Fin mode.ν) (α : ι),
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => mode.w s p α)
  hC_cov : ∀ (A : SL2C) (p : Fin 3 → ℝ) (α : Fin 2 → ι),
    C_shell α ((lorentzOfSL2C A).mulVec (massShellVec m p)) =
      ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C_shell β (massShellVec m p)

namespace EuclidPoincareIsolatedMassShellData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {m M : ℝ} {η : ℂ} {𝒮 : SchwingerFamily ι}

abbrev toPoincareData (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮) :
    PoincareIsolatedMassShellData R S m M η :=
  { E.toIsolatedMassShellData with
    contDiff_w := E.contDiff_w
    hC_cov := E.hC_cov }

def osLorentzEquiv (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮) (A : SL2C) :
    E.OSHilbert ≃ₗᵢ[ℂ] E.OSHilbert :=
  (E.osToWightmanEquiv.trans (E.toPoincareData.lorentzEquiv A)).trans E.osToWightmanEquiv.symm

def osPoincareEquiv (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (a : Fin 4 → ℝ) (A : SL2C) :
    E.OSHilbert ≃ₗᵢ[ℂ] E.OSHilbert :=
  (E.osToWightmanEquiv.trans (E.toPoincareData.poincareEquiv a A)).trans E.osToWightmanEquiv.symm

def osPCTEquiv (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) :
    E.OSHilbert ≃ₗᵢ⋆[ℂ] E.OSHilbert where
  toFun x := E.osToWightmanEquiv.symm (E.toPoincareData.pctEquiv hε (E.osToWightmanEquiv x))
  invFun x :=
    E.osToWightmanEquiv.symm ((E.toPoincareData.pctEquiv hε).symm (E.osToWightmanEquiv x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' c x := by rw [map_smul, map_smulₛₗ, map_smul]
  norm_map' x := by simp

@[simp]
lemma osToWightmanEquiv_osLorentzEquiv
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮) (A : SL2C) (x : E.OSHilbert) :
    E.osToWightmanEquiv (E.osLorentzEquiv A x) =
      E.toPoincareData.lorentzEquiv A (E.osToWightmanEquiv x) := by
  simp [osLorentzEquiv]

@[simp]
lemma osToWightmanEquiv_osPoincareEquiv
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (a : Fin 4 → ℝ) (A : SL2C) (x : E.OSHilbert) :
    E.osToWightmanEquiv (E.osPoincareEquiv a A x) =
      E.toPoincareData.poincareEquiv a A (E.osToWightmanEquiv x) := by
  simp [osPoincareEquiv]

@[simp]
lemma osToWightmanEquiv_osPCTEquiv
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (x : E.OSHilbert) :
    E.osToWightmanEquiv (E.osPCTEquiv hε x) =
      E.toPoincareData.pctEquiv hε (E.osToWightmanEquiv x) := by
  change E.osToWightmanEquiv
      (E.osToWightmanEquiv.symm (E.toPoincareData.pctEquiv hε (E.osToWightmanEquiv x))) = _
  exact E.osToWightmanEquiv.apply_symm_apply _

theorem osPoincareEquiv_one_eq_osSpacetimeTranslate
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮) (a : Fin 4 → ℝ) (Ψ : E.OSHilbert) :
    E.osPoincareEquiv a 1 Ψ = E.osSpacetimeTranslate a Ψ := by
  have htr : E.osToWightmanEquiv (E.osSpacetimeTranslate a Ψ) =
      E.toIsolatedMassShellData.translate a (E.osToWightmanEquiv Ψ) :=
    (fullEuclid_os_generalWightman_reconstruction_of_linearGrowth
      E.fullOS E.timeCluster E.linearGrowth E.vacuumNormalized).2.2.2.2.2.1 a Ψ
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPoincareEquiv,
    E.toPoincareData.poincareEquiv_eq_translate_lorentz, htr]
  congr 1
  change wightmanSpinorLorentzEquiv E.toIsolatedMassShellData.wightman.WData
      E.toIsolatedMassShellData.wightman.poincare 1 (E.osToWightmanEquiv Ψ) = _
  rw [wightmanSpinorLorentzEquiv_one]
  rfl

theorem osPoincareEquiv_mul
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (a₁ a₂ : Fin 4 → ℝ) (A₁ A₂ : SL2C) (Ψ : E.OSHilbert) :
    E.osPoincareEquiv a₁ A₁ (E.osPoincareEquiv a₂ A₂ Ψ) =
      E.osPoincareEquiv (a₁ + (lorentzOfSL2C A₁).mulVec a₂) (A₁ * A₂) Ψ := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPoincareEquiv, osToWightmanEquiv_osPoincareEquiv,
    osToWightmanEquiv_osPoincareEquiv]
  exact wightmanPoincareEquiv_mul E.toIsolatedMassShellData.wightman.WData
    E.toIsolatedMassShellData.wightman.poincare a₁ a₂ A₁ A₂ (E.osToWightmanEquiv Ψ)

@[simp]
theorem osPoincareEquiv_vacuum
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮) (a : Fin 4 → ℝ) (A : SL2C) :
    E.osPoincareEquiv a A E.osVacuumVec = E.osVacuumVec := by
  have hvac := (fullEuclid_os_generalWightman_reconstruction_of_linearGrowth
    E.fullOS E.timeCluster E.linearGrowth E.vacuumNormalized).2.2.2.2.1
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPoincareEquiv]
  have hvac' : E.osToWightmanEquiv E.osVacuumVec =
      wightmanVacuum E.toIsolatedMassShellData.wightman.WData := hvac
  rw [hvac']
  exact wightmanPoincareEquiv_vacuum E.toIsolatedMassShellData.wightman.WData
    E.toIsolatedMassShellData.wightman.poincare a A

@[simp]
theorem osPCTEquiv_vacuum
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮) (hε : R.HasSpinParity η) :
    E.osPCTEquiv hε E.osVacuumVec = E.osVacuumVec := by
  have hvac := (fullEuclid_os_generalWightman_reconstruction_of_linearGrowth
    E.fullOS E.timeCluster E.linearGrowth E.vacuumNormalized).2.2.2.2.1
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPCTEquiv]
  have hvac' : E.osToWightmanEquiv E.osVacuumVec =
      wightmanVacuum E.toIsolatedMassShellData.wightman.WData := hvac
  rw [hvac']
  exact wightmanPCTEquiv_vacuum E.toIsolatedMassShellData.wightman.WData
    E.toIsolatedMassShellData.wightman.poincare
    E.toIsolatedMassShellData.wightman.toWightmanAxioms.wightmanPCT hε

theorem inner_osPCTEquiv
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (Φ Ψ : E.OSHilbert) :
    ⟪E.osPCTEquiv hε Φ, E.osPCTEquiv hε Ψ⟫_ℂ = star ⟪Φ, Ψ⟫_ℂ := by
  calc ⟪E.osPCTEquiv hε Φ, E.osPCTEquiv hε Ψ⟫_ℂ
      = ⟪E.osToWightmanEquiv (E.osPCTEquiv hε Φ),
          E.osToWightmanEquiv (E.osPCTEquiv hε Ψ)⟫_ℂ :=
        (E.osToWightmanEquiv.inner_map_map _ _).symm
    _ = ⟪E.toPoincareData.pctEquiv hε (E.osToWightmanEquiv Φ),
          E.toPoincareData.pctEquiv hε (E.osToWightmanEquiv Ψ)⟫_ℂ := by
        rw [osToWightmanEquiv_osPCTEquiv, osToWightmanEquiv_osPCTEquiv]
    _ = star ⟪E.osToWightmanEquiv Φ, E.osToWightmanEquiv Ψ⟫_ℂ :=
        inner_wightmanPCTEquiv E.toIsolatedMassShellData.wightman.WData
          E.toIsolatedMassShellData.wightman.poincare
          E.toIsolatedMassShellData.wightman.toWightmanAxioms.wightmanPCT hε _ _
    _ = star ⟪Φ, Ψ⟫_ℂ := by rw [E.osToWightmanEquiv.inner_map_map]

theorem osPCTEquiv_sq
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (Ψ : E.OSHilbert) :
    E.osPCTEquiv hε (E.osPCTEquiv hε Ψ) = E.osLorentzEquiv (-1) Ψ := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPCTEquiv, osToWightmanEquiv_osPCTEquiv,
    osToWightmanEquiv_osLorentzEquiv]
  exact wightmanPCTEquiv_sq E.toIsolatedMassShellData.wightman.WData
    E.toIsolatedMassShellData.wightman.poincare
    E.toIsolatedMassShellData.wightman.toWightmanAxioms.wightmanPCT hε
    (E.osToWightmanEquiv Ψ)

theorem osPCTEquiv_poincare
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (a : Fin 4 → ℝ) (A : SL2C) (Ψ : E.OSHilbert) :
    E.osPCTEquiv hε (E.osPoincareEquiv a A Ψ) =
      E.osPoincareEquiv (-a) A (E.osPCTEquiv hε Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPCTEquiv, osToWightmanEquiv_osPoincareEquiv,
    osToWightmanEquiv_osPoincareEquiv, osToWightmanEquiv_osPCTEquiv]
  exact wightmanPCTEquiv_poincare E.toIsolatedMassShellData.wightman.WData
    E.toIsolatedMassShellData.wightman.poincare
    E.toIsolatedMassShellData.wightman.toWightmanAxioms.wightmanPCT hε a A
    (E.osToWightmanEquiv Ψ)

theorem osLorentzEquiv_osMollerWaveOut
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (A : SL2C) (Ψ : SymmFockHilbert E.mode.ν η) :
    E.osLorentzEquiv A (E.osMollerWaveOut Ψ) =
      E.osMollerWaveOut (E.toPoincareData.fockLorentzEquiv A Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osLorentzEquiv,
    E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut]
  exact (lorentz_mollerWaveOut E.toPoincareData A Ψ).trans
    (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut _).symm

theorem osLorentzEquiv_osMollerWaveIn
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (A : SL2C) (Ψ : SymmFockHilbert E.mode.ν η) :
    E.osLorentzEquiv A (E.osMollerWaveIn Ψ) =
      E.osMollerWaveIn (E.toPoincareData.fockLorentzEquiv A Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osLorentzEquiv,
    E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn]
  exact (lorentz_mollerWaveIn E.toPoincareData A Ψ).trans
    (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn _).symm

theorem osPoincareEquiv_osMollerWaveOut
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert E.mode.ν η) :
    E.osPoincareEquiv a A (E.osMollerWaveOut Ψ) =
      E.osMollerWaveOut (E.toPoincareData.fockPoincareEquiv a A Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPoincareEquiv,
    E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut]
  exact (poincare_mollerWaveOut E.toPoincareData a A Ψ).trans
    (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut _).symm

theorem osPoincareEquiv_osMollerWaveIn
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert E.mode.ν η) :
    E.osPoincareEquiv a A (E.osMollerWaveIn Ψ) =
      E.osMollerWaveIn (E.toPoincareData.fockPoincareEquiv a A Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPoincareEquiv,
    E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn]
  exact (poincare_mollerWaveIn E.toPoincareData a A Ψ).trans
    (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn _).symm

theorem osPCTEquiv_osMollerWaveOut
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η E.C_shell)
    (Ψ : SymmFockHilbert E.mode.ν η) :
    E.osPCTEquiv hε (E.osMollerWaveOut Ψ) =
      E.osMollerWaveIn (E.toPoincareData.fockPCTEquiv hε hC_pct Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPCTEquiv,
    E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut]
  exact (pct_mollerWaveOut E.toPoincareData hε hC_pct Ψ).trans
    (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn _).symm

theorem osPCTEquiv_osMollerWaveIn
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η E.C_shell)
    (Ψ : SymmFockHilbert E.mode.ν η) :
    E.osPCTEquiv hε (E.osMollerWaveIn Ψ) =
      E.osMollerWaveOut (E.toPoincareData.fockPCTEquiv hε hC_pct Ψ) := by
  apply E.osToWightmanEquiv.injective
  rw [osToWightmanEquiv_osPCTEquiv,
    E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn]
  exact (pct_mollerWaveIn E.toPoincareData hε hC_pct Ψ).trans
    (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut _).symm

theorem osPCTEquiv_sq_osMollerWaveOut_oneParticle
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {𝒮 : SchwingerFamily ι}
    (E : EuclidPoincareIsolatedMassShellData R S m M (-1) 𝒮)
    (hε : R.HasSpinParity (-1)) (s : Fin E.mode.ν) (f : SmoothWavepacket) :
    E.osPCTEquiv hε (E.osPCTEquiv hε (E.osMollerWaveOut
        (symmFockOneParticleVec E.mode.ν (-1) s f))) =
      -(E.osMollerWaveOut (symmFockOneParticleVec E.mode.ν (-1) s f)) := by
  rw [osPCTEquiv_sq, osLorentzEquiv_osMollerWaveOut]
  have h1 : E.toPoincareData.fockLorentzEquiv (-1) (symmFockOneParticleVec E.mode.ν (-1) s f) =
      -(symmFockOneParticleVec E.mode.ν (-1) s f) := by
    let L := E.toPoincareData.modeData
    change symmFockLorentzIsometry L (-1) (symmFockOneParticleVec L.mode.ν (-1) s f) =
      -(symmFockOneParticleVec L.mode.ν (-1) s f)
    have hneg := symmFockLorentzIsometry_neg_one_multiParticleVec L hε 1
      (fun _ => s) (fun _ => f)
    rw [pow_one, neg_one_smul] at hneg
    rw [← symmFockMultiParticleVec_one L.mode.ν L.mode.hη (fun _ => s) (fun _ => f)]
    exact hneg
  rw [h1, map_neg]

end EuclidPoincareIsolatedMassShellData

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fullEuclid_os_poincare_pct_scattering_synthesis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (E : EuclidPoincareIsolatedMassShellData R S m M η 𝒮)
    (hε : R.HasSpinParity η) (hC_pct : OnShellPCT R m η E.C_shell) :
    let D := E.toIsolatedMassShellData
    D.wightman.WData.W =
      osReconstructedWightmanFamily_of_linearGrowth E.fullOS.toOSAxioms E.linearGrowth ∧
    LocalCommutativity η D.wightman.WData.W ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E.tubeData.E n α x) ∧
    (∀ (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      Tendsto (haagRuelleChainVec D r s f) atTop (𝓝 (haagRuelleOutVec D r s f hf)) ∧
      Tendsto (haagRuelleChainVec D r s f) atBot (𝓝 (haagRuelleInVec D r s f hf))) ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : E.OSHilbert), E.osPoincareEquiv a 1 Ψ = E.osSpacetimeTranslate a Ψ) ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C), E.osPoincareEquiv a A E.osVacuumVec = E.osVacuumVec) ∧
    E.osPCTEquiv hε E.osVacuumVec = E.osVacuumVec ∧
    (∀ Ψ : E.OSHilbert, E.osPCTEquiv hε (E.osPCTEquiv hε Ψ) = E.osLorentzEquiv (-1) Ψ) ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert E.mode.ν η),
      E.osPoincareEquiv a A (E.osMollerWaveIn Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPoincareEquiv a A Ψ) ∧
      E.osPoincareEquiv a A (E.osMollerWaveOut Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPoincareEquiv a A Ψ)) ∧
    (∀ Ψ : SymmFockHilbert E.mode.ν η,
      E.osPCTEquiv hε (E.osMollerWaveOut Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPCTEquiv hε hC_pct Ψ) ∧
      E.osPCTEquiv hε (E.osMollerWaveIn Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPCTEquiv hε hC_pct Ψ)) ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert E.mode.ν η),
      scatteringOperatorCLM D (E.toPoincareData.fockPoincareEquiv a A Ψ) =
        E.toPoincareData.fockPoincareEquiv a A (scatteringOperatorCLM D Ψ)) ∧
    (∀ Ψ : SymmFockHilbert E.mode.ν η,
      (E.toPoincareData.fockPCTEquiv hε hC_pct).symm
          (scatteringOperatorCLM D (E.toPoincareData.fockPCTEquiv hε hC_pct Ψ)) =
        (scatteringOperatorCLM D).adjoint Ψ) := by
  have h_base := fullEuclid_os_haagRuelle_scattering_synthesis E.toEuclidIsolatedMassShellData
  exact ⟨h_base.1, h_base.2.1, h_base.2.2.2.1, h_base.2.2.2.2.2.1,
    E.osPoincareEquiv_one_eq_osSpacetimeTranslate, E.osPoincareEquiv_vacuum,
    E.osPCTEquiv_vacuum hε, E.osPCTEquiv_sq hε,
    fun a A Ψ => ⟨E.osPoincareEquiv_osMollerWaveIn a A Ψ, E.osPoincareEquiv_osMollerWaveOut a A Ψ⟩,
    fun Ψ => ⟨E.osPCTEquiv_osMollerWaveOut hε hC_pct Ψ, E.osPCTEquiv_osMollerWaveIn hε hC_pct Ψ⟩,
    scatteringOperatorCLM_comm_poincare E.toPoincareData,
    symmFockPCTEquiv_symm_scatteringOperatorCLM_pct E.toPoincareData hε hC_pct⟩

end

end EuclidPoincareScatteringBridge

section ConcreteModelsAndWitnesses

lemma contDiff_kgModeData {m : ℝ} (hm : 0 < m) (s : Fin 1) (α : Unit) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (kgModeData hm).w s p α) := by
  unfold kgModeData
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.mul (contDiff_massShellEnergy hm)).sqrt fun p =>
      (mul_pos zero_lt_two (massShellEnergy_pos hm p)).ne').inv fun p =>
      (Real.sqrt_pos.mpr (mul_pos zero_lt_two (massShellEnergy_pos hm p))).ne')

lemma contDiff_diracModeRaw (m : ℝ) (s : Fin 2) (α : Fin 2 ⊕ Fin 2)
    (h_en : ContDiff ℝ (⊤ : ℕ∞) (massShellEnergy m)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => diracModeRaw m s p α) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (p 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (p 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (p 2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  have hcE : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (massShellEnergy m p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h_en
  fin_cases s <;> rcases α with i | i <;> fin_cases i <;> dsimp [diracModeRaw]
  · exact contDiff_const
  · exact contDiff_const
  · exact hcE.add h2
  · exact h0.sub (h1.mul contDiff_const)
  · exact contDiff_const.mul (hcE.add h2)
  · exact contDiff_const.mul (h0.add (h1.mul contDiff_const))
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_diracModeData {m : ℝ} (hm : 0 < m) (s : Fin 2) (α : Fin 2 ⊕ Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (diracModeData hm).w s p α) := by
  unfold diracModeData
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_diracModeScale hm)).mul
    (contDiff_diracModeRaw m s α (contDiff_massShellEnergy hm))

lemma contDiff_chargedKGModeData {m : ℝ} (hm : 0 < m) (s : Fin 2) (α : Unit ⊕ Unit) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (chargedKGModeData hm).w s p α) := by
  unfold chargedKGModeData directSumModeData
  exact contDiff_directSumModeW (contDiff_kgModeData hm) (contDiff_kgModeData hm) s α

lemma contDiff_chargedDiracModeData {m : ℝ} (hm : 0 < m)
    (s : Fin 4) (α : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (chargedDiracModeData hm).w s p α) := by
  unfold chargedDiracModeData directSumModeData
  exact contDiff_directSumModeW (contDiff_diracModeData hm) (contDiff_diracModeData hm) s α

lemma chargedKGRep_spinParity : chargedKGRep.HasSpinParity 1 :=
  directSumRep_spinParity trivialRep_spinParity trivialRep_spinParity

lemma chargedDiracRep_spinParity : chargedDiracRep.HasSpinParity (-1) :=
  directSumRep_spinParity diracRep_spinParity diracRep_spinParity

lemma massiveKGCoeff_onShellPCT : OnShellPCT trivialRep m 1 massiveKGCoeff := by
  intro _ _
  simp [massiveKGCoeff, trivialRep]

lemma chargedKGCoeff_onShellPCT : OnShellPCT chargedKGRep m 1 chargedKGCoeff := by
  intro p α
  exact chargedKGCoeff_pct (massShellVec m p) α

lemma diracMassShellCoeff_onShellPCT (m : ℝ) :
    OnShellPCT diracRep m (-1) (diracMassShellCoeff m) := by
  intro p α
  exact diracMassShellCoeff_pct m (massShellVec m p) α

lemma chargedDiracCoeff_onShellPCT (m : ℝ) :
    OnShellPCT chargedDiracRep m (-1) (chargedDiracCoeff m) := by
  intro p α
  exact chargedDiracCoeff_pct m (massShellVec m p) α

abbrev wickMassShellEuclidPoincareData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R S m η C) (hC : MassShellCoeffData m C)
    (contDiff_w : ∀ (s : Fin M_mode.ν) (α : ι),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => M_mode.w s p α))
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q)
    (dual_w : Fin M_mode.ν → (Fin 3 → ℝ) → ι → ℂ)
    (contDiff_dual_w : ∀ (s : Fin M_mode.ν) (α : ι),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => dual_w s p α))
    (dual_orthonormal : ∀ (s₁ s₂ : Fin M_mode.ν) (p : Fin 3 → ℝ),
      ∑ α : ι, M_mode.w s₁ p α * dual_w s₂ p α = if s₁ = s₂ then 1 else 0) :
    EuclidPoincareIsolatedMassShellData R S m (2 * m) η
      (wickMassShellFullS R m hm η C hC) where
  toEuclidIsolatedMassShellData :=
    wickMassShellEuclidIsolatedData R S hm M_mode hC hC_cov hC_herm hC_pct dual_w
      contDiff_dual_w dual_orthonormal
  contDiff_w := contDiff_w
  hC_cov A p α := hC_cov A (massShellVec m p) α

abbrev freeKGEuclidPoincareData {m : ℝ} (hm : 0 < m) :
    EuclidPoincareIsolatedMassShellData trivialRep trivialStarStructure m (2 * m) 1
      (freeKGFullS m hm) where
  toEuclidIsolatedMassShellData := freeKGEuclidIsolatedMassShellData hm
  contDiff_w := contDiff_kgModeData hm
  hC_cov _ _ _ := by
    dsimp only [freeKGEuclidIsolatedMassShellData]
    simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply]

abbrev chargedKGEuclidPoincareData {m : ℝ} (hm : 0 < m) :
    EuclidPoincareIsolatedMassShellData chargedKGRep chargedKGStarStructure m (2 * m) 1
      (chargedKGFullS m hm) where
  toEuclidIsolatedMassShellData := chargedKGEuclidIsolatedMassShellData hm
  contDiff_w := contDiff_chargedKGModeData hm
  hC_cov A p α := chargedKGCoeff_cov A (massShellVec m p) α

abbrev freeDiracEuclidPoincareData {m : ℝ} (hm : 0 < m) :
    EuclidPoincareIsolatedMassShellData diracRep diracStarStructure m (2 * m) (-1)
      (freeDiracFullS m hm) where
  toEuclidIsolatedMassShellData := freeDiracEuclidIsolatedMassShellData hm
  contDiff_w := contDiff_diracModeData hm
  hC_cov A p α := diracMassShellCoeff_lorentz m A (massShellVec m p) α

abbrev chargedDiracEuclidPoincareData {m : ℝ} (hm : 0 < m) :
    EuclidPoincareIsolatedMassShellData chargedDiracRep chargedDiracStarStructure m (2 * m) (-1)
      (chargedDiracFullS m hm) where
  toEuclidIsolatedMassShellData := chargedDiracEuclidIsolatedMassShellData hm
  contDiff_w := contDiff_chargedDiracModeData hm
  hC_cov A p α := chargedDiracCoeff_cov m A (massShellVec m p) α

def conjWavepacket (f : SmoothWavepacket) : SmoothWavepacket where
  amp p := star (f.amp p)
  smooth := Complex.conjCLE.contDiff.comp f.smooth
  compactSupport := HasCompactSupport.comp_left f.compactSupport (star_zero ℂ)

@[simp]
lemma conjWavepacket_apply (f : SmoothWavepacket) (p : Fin 3 → ℝ) :
    (conjWavepacket f).amp p = star (f.amp p) := rfl

def chargedKGEigenScale (m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * (Real.sqrt (2 * massShellEnergy m p))⁻¹

def chargedKGEigenW (m : ℝ) : Fin 2 → (Fin 3 → ℝ) → (Unit ⊕ Unit) → ℂ
  | 0, p, Sum.inl () => (chargedKGEigenScale m p : ℂ)
  | 0, p, Sum.inr () => Complex.I * (chargedKGEigenScale m p : ℂ)
  | 1, p, Sum.inl () => (chargedKGEigenScale m p : ℂ)
  | 1, p, Sum.inr () => -Complex.I * (chargedKGEigenScale m p : ℂ)

lemma contDiff_chargedKGEigenScale {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ (⊤ : ℕ∞) (chargedKGEigenScale m) := by
  unfold chargedKGEigenScale
  exact contDiff_const.mul
    (((contDiff_const.mul (contDiff_massShellEnergy hm)).sqrt fun p =>
      (mul_pos zero_lt_two (massShellEnergy_pos hm p)).ne').inv fun p =>
      (Real.sqrt_pos.mpr (mul_pos zero_lt_two (massShellEnergy_pos hm p))).ne')

lemma contDiff_chargedKGEigenW {m : ℝ} (hm : 0 < m) (s : Fin 2) (α : Unit ⊕ Unit) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => chargedKGEigenW m s p α) := by
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (chargedKGEigenScale m p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_chargedKGEigenScale hm)
  fin_cases s <;> rcases α with ⟨⟩ | ⟨⟩ <;> dsimp [chargedKGEigenW]
  · exact hsc
  · exact contDiff_const.mul hsc
  · exact hsc
  · exact contDiff_const.mul hsc

abbrev chargedKGEigenModeData {m : ℝ} (hm : 0 < m) :
    MassShellModeData chargedKGRep chargedKGStarStructure m 1 chargedKGCoeff where
  ν := 2
  hη := Or.inl rfl
  w := chargedKGEigenW m
  measurable_w s α := (contDiff_chargedKGEigenW hm s α).continuous.measurable
  M := (Real.sqrt 2)⁻¹ * (Real.sqrt (2 * m))⁻¹
  hM := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  norm_w_le s p α := by
    have hle : chargedKGEigenScale m p ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt (2 * m))⁻¹ := by
      unfold chargedKGEigenScale
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt (by linarith [massShellEnergy_ge_mass hm p]))
    have hnn : 0 ≤ chargedKGEigenScale m p :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    fin_cases s <;> rcases α with ⟨⟩ | ⟨⟩ <;>
      dsimp [chargedKGEigenW]
    · rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      exact hle
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact hle
    · rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      exact hle
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact hle
  factor_weight p α β := by
    have hpos : 0 ≤ 2 * massShellEnergy m p := by linarith [massShellEnergy_pos hm p]
    have hsq : (chargedKGEigenScale m p : ℂ) * (chargedKGEigenScale m p : ℂ) =
        (((2 : ℝ)⁻¹ * (2 * massShellEnergy m p)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp [chargedKGEigenScale]
      calc ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * massShellEnergy m p))⁻¹) *
            ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * massShellEnergy m p))⁻¹)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
              ((Real.sqrt (2 * massShellEnergy m p))⁻¹ *
                (Real.sqrt (2 * massShellEnergy m p))⁻¹) := by ring
        _ = (Real.sqrt 2 * Real.sqrt 2)⁻¹ *
              (Real.sqrt (2 * massShellEnergy m p) * Real.sqrt (2 * massShellEnergy m p))⁻¹ := by
            rw [← mul_inv, ← mul_inv]
        _ = (2 : ℝ)⁻¹ * (2 * massShellEnergy m p)⁻¹ := by
            rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hpos]
    have hC_sum : ∀ x : Unit ⊕ Unit,
        (∑ γ : Unit ⊕ Unit, chargedKGStarStructure.C x γ *
          massShellWeight m chargedKGCoeff ![γ, β] p) =
        massShellWeight m chargedKGCoeff ![x, β] p := fun x => by
      rw [Fintype.sum_eq_single x]
      · simp [chargedKGStarStructure, directSumStarStructure, trivialStarStructure]
      · intro γ hne
        have hzero : chargedKGStarStructure.C x γ = 0 := by
          rcases x with ⟨⟩ | ⟨⟩ <;> rcases γ with ⟨⟩ | ⟨⟩ <;>
            simp [chargedKGStarStructure, directSumStarStructure, trivialStarStructure] at hne ⊢
        rw [hzero, zero_mul]
    rw [hC_sum α, Fin.sum_univ_two]
    have h_inl : starRingEnd ℂ (chargedKGEigenScale m p : ℂ) =
        (chargedKGEigenScale m p : ℂ) := Complex.conj_ofReal _
    have h_inr0 : starRingEnd ℂ (Complex.I * (chargedKGEigenScale m p : ℂ)) =
        -Complex.I * (chargedKGEigenScale m p : ℂ) := by simp
    have h_inr1 : starRingEnd ℂ (-Complex.I * (chargedKGEigenScale m p : ℂ)) =
        Complex.I * (chargedKGEigenScale m p : ℂ) := by simp
    rcases α with ⟨⟩ | ⟨⟩ <;> rcases β with ⟨⟩ | ⟨⟩ <;>
      dsimp [chargedKGEigenW, massShellWeight, chargedKGCoeff, directSumCoeff, massiveKGCoeff]
    · rw [h_inl]
      symm
      calc ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenScale m p : ℂ) +
            (chargedKGEigenScale m p : ℂ) * (chargedKGEigenScale m p : ℂ))
          = (2 : ℂ) * ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenScale m p : ℂ)) := by ring
        _ = (2 : ℂ) * (((2 : ℝ)⁻¹ * (2 * massShellEnergy m p)⁻¹ : ℝ) : ℂ) := by rw [hsq]
        _ = ((2 * massShellEnergy m p : ℂ)⁻¹) * 1 := by
            push_cast
            ring
    · rw [h_inl]
      ring
    · rw [h_inr0, h_inr1]
      ring
    · rw [h_inr0, h_inr1]
      symm
      calc (-Complex.I * (chargedKGEigenScale m p : ℂ) *
              (Complex.I * (chargedKGEigenScale m p : ℂ)) +
            Complex.I * (chargedKGEigenScale m p : ℂ) *
              (-Complex.I * (chargedKGEigenScale m p : ℂ)))
          = (-Complex.I * Complex.I + Complex.I * (-Complex.I)) *
              ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenScale m p : ℂ)) := by ring
        _ = (2 : ℂ) * ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenScale m p : ℂ)) := by
            simp only [neg_mul, mul_neg, Complex.I_mul_I, neg_neg]
            ring
        _ = (2 : ℂ) * (((2 : ℝ)⁻¹ * (2 * massShellEnergy m p)⁻¹ : ℝ) : ℂ) := by rw [hsq]
        _ = ((2 * massShellEnergy m p : ℂ)⁻¹) * 1 := by
            push_cast
            ring

def chargedKGEigenDualScale (m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * Real.sqrt (2 * massShellEnergy m p)

def chargedKGEigenDualMode (m : ℝ) : Fin 2 → (Fin 3 → ℝ) → (Unit ⊕ Unit) → ℂ
  | 0, p, Sum.inl () => (chargedKGEigenDualScale m p : ℂ)
  | 0, p, Sum.inr () => -Complex.I * (chargedKGEigenDualScale m p : ℂ)
  | 1, p, Sum.inl () => (chargedKGEigenDualScale m p : ℂ)
  | 1, p, Sum.inr () => Complex.I * (chargedKGEigenDualScale m p : ℂ)

lemma contDiff_chargedKGEigenDualMode {m : ℝ} (hm : 0 < m) (s : Fin 2) (α : Unit ⊕ Unit) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => chargedKGEigenDualMode m s p α) := by
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (chargedKGEigenDualScale m p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_const.mul (contDiff_massShellEnergy hm)).sqrt fun p =>
        (mul_pos zero_lt_two (massShellEnergy_pos hm p)).ne'))
  fin_cases s <;> rcases α with ⟨⟩ | ⟨⟩ <;> dsimp [chargedKGEigenDualMode]
  · exact hsc
  · exact contDiff_const.mul hsc
  · exact hsc
  · exact contDiff_const.mul hsc

lemma chargedKGEigenScale_mul_dual {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul]
  have hr : chargedKGEigenScale m p * chargedKGEigenDualScale m p = (2 : ℝ)⁻¹ := by
    dsimp [chargedKGEigenScale, chargedKGEigenDualScale]
    have hpos : 0 < 2 * massShellEnergy m p := mul_pos zero_lt_two (massShellEnergy_pos hm p)
    have hsqrt : (Real.sqrt (2 * massShellEnergy m p))⁻¹ * Real.sqrt (2 * massShellEnergy m p) =
        1 :=
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)
    calc ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * massShellEnergy m p))⁻¹) *
          ((Real.sqrt 2)⁻¹ * Real.sqrt (2 * massShellEnergy m p))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
            ((Real.sqrt (2 * massShellEnergy m p))⁻¹ * Real.sqrt (2 * massShellEnergy m p)) := by
          ring
      _ = (Real.sqrt 2 * Real.sqrt 2)⁻¹ * 1 := by rw [← mul_inv, hsqrt]
      _ = (2 : ℝ)⁻¹ := by rw [mul_one, Real.mul_self_sqrt (by positivity)]
  rw [hr]
  push_cast
  rfl

lemma chargedKGEigenDualMode_orthonormal {m : ℝ} (hm : 0 < m)
    (s₁ s₂ : Fin 2) (p : Fin 3 → ℝ) :
    ∑ α : Unit ⊕ Unit, (chargedKGEigenModeData hm).w s₁ p α * chargedKGEigenDualMode m s₂ p α =
      if s₁ = s₂ then 1 else 0 := by
  have hcd := chargedKGEigenScale_mul_dual hm p
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  fin_cases s₁ <;> fin_cases s₂ <;>
    dsimp [chargedKGEigenModeData, chargedKGEigenW, chargedKGEigenDualMode]
  · calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          Complex.I * (chargedKGEigenScale m p : ℂ) *
            (-Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + Complex.I * (-Complex.I)) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 2 * (2 : ℂ)⁻¹ := by rw [hcd, mul_neg, Complex.I_mul_I, neg_neg]; norm_num
      _ = 1 := by norm_num
  · calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          Complex.I * (chargedKGEigenScale m p : ℂ) *
            (Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + Complex.I * Complex.I) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 0 := by rw [Complex.I_mul_I]; simp
  · calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          -Complex.I * (chargedKGEigenScale m p : ℂ) *
            (-Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + (-Complex.I) * (-Complex.I)) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 0 := by simp [Complex.I_mul_I]
  · calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          -Complex.I * (chargedKGEigenScale m p : ℂ) *
            (Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + (-Complex.I) * Complex.I) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 2 * (2 : ℂ)⁻¹ := by rw [hcd, neg_mul, Complex.I_mul_I, neg_neg]; norm_num
      _ = 1 := by norm_num

abbrev chargedKGEigenEuclidPoincareData {m : ℝ} (hm : 0 < m) :
    EuclidPoincareIsolatedMassShellData chargedKGRep chargedKGStarStructure m (2 * m) 1
      (chargedKGFullS m hm) :=
  wickMassShellEuclidPoincareData chargedKGRep chargedKGStarStructure hm
    (chargedKGEigenModeData hm) (chargedKGCoeff_data hm) (contDiff_chargedKGEigenW hm)
    chargedKGCoeff_cov chargedKGCoeff_herm chargedKGCoeff_pct
    (chargedKGEigenDualMode m) (contDiff_chargedKGEigenDualMode hm)
    (chargedKGEigenDualMode_orthonormal hm)

lemma pctModeMatrix_chargedKGEigen {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (s' s : Fin 2) :
    pctModeMatrix (chargedKGEigenEuclidPoincareData hm).toPoincareData.modeData p s' s =
      if s' = Equiv.swap (0 : Fin 2) 1 s then 1 else 0 := by
  have hpct : ∀ α μ : Unit ⊕ Unit, pctMatrix chargedKGStarStructure α μ =
      if α = μ then 1 else 0 := by
    intro α μ
    rcases α with ⟨⟩ | ⟨⟩ <;> rcases μ with ⟨⟩ | ⟨⟩ <;>
      simp [pctMatrix, chargedKGStarStructure, directSumStarStructure, trivialStarStructure,
        chargedKGRep, directSumRep, trivialRep, Matrix.mul_apply]
  have hsum : pctModeMatrix (chargedKGEigenEuclidPoincareData hm).toPoincareData.modeData p s' s =
      ∑ μ : Unit ⊕ Unit, (chargedKGEigenModeData hm).w s' p μ *
        star (chargedKGEigenDualMode m s p μ) := by
    unfold pctModeMatrix
    dsimp [EuclidPoincareIsolatedMassShellData.toPoincareData,
      PoincareIsolatedMassShellData.modeData, chargedKGEigenEuclidPoincareData,
      wickMassShellEuclidPoincareData, wickMassShellEuclidIsolatedData,
      EuclidIsolatedMassShellData.toIsolatedMassShellData]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ]
    · simp [hpct μ μ]
    · intro α _ hne
      simp [hpct α μ, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ μ))
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  have hcd := chargedKGEigenScale_mul_dual hm p
  have h_d_inl : starRingEnd ℂ (chargedKGEigenDualScale m p : ℂ) =
      (chargedKGEigenDualScale m p : ℂ) := Complex.conj_ofReal _
  have h_d_inr0 : starRingEnd ℂ (-Complex.I * (chargedKGEigenDualScale m p : ℂ)) =
      Complex.I * (chargedKGEigenDualScale m p : ℂ) := by simp
  have h_d_inr1 : starRingEnd ℂ (Complex.I * (chargedKGEigenDualScale m p : ℂ)) =
      -Complex.I * (chargedKGEigenDualScale m p : ℂ) := by simp
  fin_cases s' <;> fin_cases s <;>
    dsimp [chargedKGEigenModeData, chargedKGEigenW, chargedKGEigenDualMode]
  · rw [h_d_inl, h_d_inr0]
    calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          Complex.I * (chargedKGEigenScale m p : ℂ) *
            (Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + Complex.I * Complex.I) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 0 := by rw [Complex.I_mul_I]; simp
  · rw [h_d_inl, h_d_inr1]
    calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          Complex.I * (chargedKGEigenScale m p : ℂ) *
            (-Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + Complex.I * (-Complex.I)) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 2 * (2 : ℂ)⁻¹ := by rw [hcd, mul_neg, Complex.I_mul_I, neg_neg]; norm_num
      _ = 1 := by norm_num
  · rw [h_d_inl, h_d_inr0]
    calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          -Complex.I * (chargedKGEigenScale m p : ℂ) *
            (Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + (-Complex.I) * Complex.I) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 2 * (2 : ℂ)⁻¹ := by rw [hcd, neg_mul, Complex.I_mul_I, neg_neg]; norm_num
      _ = 1 := by norm_num
  · rw [h_d_inl, h_d_inr1]
    calc (chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ) +
          -Complex.I * (chargedKGEigenScale m p : ℂ) *
            (-Complex.I * (chargedKGEigenDualScale m p : ℂ))
        = (1 + (-Complex.I) * (-Complex.I)) *
            ((chargedKGEigenScale m p : ℂ) * (chargedKGEigenDualScale m p : ℂ)) := by ring
      _ = 0 := by simp [Complex.I_mul_I]

lemma symmFockOneParticleVec_zeroWavepacket (ν : ℕ) (η : ℂ) (s : Fin ν) :
    symmFockOneParticleVec ν η s zeroWavepacket = 0 := by
  apply Subtype.ext
  exact fockOneParticleVec_zero ν s

theorem chargedKGEigen_fockPCT_zero {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) :
    (chargedKGEigenEuclidPoincareData hm).toPoincareData.fockPCTEquiv
        chargedKGRep_spinParity chargedKGCoeff_onShellPCT
        (symmFockOneParticleVec 2 1 0 f) =
      symmFockOneParticleVec 2 1 1 (conjWavepacket f) := by
  let L := (chargedKGEigenEuclidPoincareData hm).toPoincareData.modeData
  have hp0 : pctModeWavepacket L (0 : Fin 2) (0 : Fin 2) f = zeroWavepacket := by
    apply SmoothWavepacket.ext
    funext p
    refine (pctModeWavepacket_apply L (show Fin L.mode.ν from (0 : Fin 2))
      (show Fin L.mode.ν from (0 : Fin 2)) f p).trans ?_
    dsimp only [L]
    rw [pctModeMatrix_chargedKGEigen hm p 0 0]
    simp
  have hp1 : pctModeWavepacket L (1 : Fin 2) (0 : Fin 2) f = conjWavepacket f := by
    apply SmoothWavepacket.ext
    funext p
    refine (pctModeWavepacket_apply L (show Fin L.mode.ν from (1 : Fin 2))
      (show Fin L.mode.ν from (0 : Fin 2)) f p).trans ?_
    dsimp only [L]
    rw [pctModeMatrix_chargedKGEigen hm p 1 0]
    simp
  have h1 := symmFockPCTEquiv_oneParticleVec L chargedKGRep_spinParity chargedKGCoeff_onShellPCT
    (0 : Fin 2) f
  have h2 : (∑ s' : Fin L.mode.ν,
      symmFockOneParticleVec L.mode.ν 1 s' (pctModeWavepacket L s' (0 : Fin 2) f)) =
      symmFockOneParticleVec 2 1 1 (conjWavepacket f) := by
    change (∑ s' : Fin 2, symmFockOneParticleVec 2 1 s'
        (pctModeWavepacket L s' (0 : Fin 2) f)) = _
    rw [Fin.sum_univ_two, hp0, hp1, symmFockOneParticleVec_zeroWavepacket, zero_add]
  exact h1.trans h2

theorem chargedKGEigen_fockPCT_one {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) :
    (chargedKGEigenEuclidPoincareData hm).toPoincareData.fockPCTEquiv
        chargedKGRep_spinParity chargedKGCoeff_onShellPCT
        (symmFockOneParticleVec 2 1 1 f) =
      symmFockOneParticleVec 2 1 0 (conjWavepacket f) := by
  let L := (chargedKGEigenEuclidPoincareData hm).toPoincareData.modeData
  have hp0 : pctModeWavepacket L (0 : Fin 2) (1 : Fin 2) f = conjWavepacket f := by
    apply SmoothWavepacket.ext
    funext p
    refine (pctModeWavepacket_apply L (show Fin L.mode.ν from (0 : Fin 2))
      (show Fin L.mode.ν from (1 : Fin 2)) f p).trans ?_
    dsimp only [L]
    rw [pctModeMatrix_chargedKGEigen hm p 0 1]
    simp
  have hp1 : pctModeWavepacket L (1 : Fin 2) (1 : Fin 2) f = zeroWavepacket := by
    apply SmoothWavepacket.ext
    funext p
    refine (pctModeWavepacket_apply L (show Fin L.mode.ν from (1 : Fin 2))
      (show Fin L.mode.ν from (1 : Fin 2)) f p).trans ?_
    dsimp only [L]
    rw [pctModeMatrix_chargedKGEigen hm p 1 1]
    simp
  have h1 := symmFockPCTEquiv_oneParticleVec L chargedKGRep_spinParity chargedKGCoeff_onShellPCT
    (1 : Fin 2) f
  have h2 : (∑ s' : Fin L.mode.ν,
      symmFockOneParticleVec L.mode.ν 1 s' (pctModeWavepacket L s' (1 : Fin 2) f)) =
      symmFockOneParticleVec 2 1 0 (conjWavepacket f) := by
    change (∑ s' : Fin 2, symmFockOneParticleVec 2 1 s'
        (pctModeWavepacket L s' (1 : Fin 2) f)) = _
    rw [Fin.sum_univ_two, hp0, hp1, symmFockOneParticleVec_zeroWavepacket, add_zero]
  exact h1.trans h2

theorem chargedKGEigen_exists_os_particle_antiparticle_swap {m : ℝ} (hm : 0 < m) :
    let E := chargedKGEigenEuclidPoincareData hm
    ∃ f₀ : SmoothWavepacket,
      let Ψ_pos := E.osMollerWaveOut (symmFockOneParticleVec 2 1 0 f₀)
      let Ψ_neg := E.osMollerWaveIn (symmFockOneParticleVec 2 1 1 (conjWavepacket f₀))
      Ψ_pos ≠ 0 ∧
      E.osPCTEquiv chargedKGRep_spinParity Ψ_pos = Ψ_neg ∧
      ⟪Ψ_pos, E.osPCTEquiv chargedKGRep_spinParity Ψ_pos⟫_ℂ = 0 ∧
      E.osPCTEquiv chargedKGRep_spinParity Ψ_pos ≠ Ψ_pos := by
  let E := chargedKGEigenEuclidPoincareData hm
  let f₀ : SmoothWavepacket := disjointBumpPacket 1 0
  let v₀ : SymmFockHilbert 2 1 := symmFockOneParticleVec 2 1 0 f₀
  let v₁ : SymmFockHilbert 2 1 := symmFockOneParticleVec 2 1 1 (conjWavepacket f₀)
  have hv0_inner : ⟪v₀, v₀⟫_ℂ ≠ 0 := by
    change ⟪fockOneParticleVec 2 0 (disjointBumpPacket 1 0),
        fockOneParticleVec 2 0 (disjointBumpPacket 1 0)⟫_ℂ ≠ 0
    exact inner_fockOneParticleVec_bump3DWavepacket_ne_zero (0 : Fin 2)
      ![3 * ((0 : Fin 1).val : ℝ), 0, 0] 1 zero_lt_one
  have hv0_ne : v₀ ≠ 0 := fun h0 => hv0_inner (by rw [h0, inner_zero_left])
  have hpos_ne : E.osMollerWaveOut v₀ ≠ 0 := by
    intro h0
    exact hv0_ne (E.osMollerWaveOut.injective (h0.trans (map_zero _).symm))
  have hswap : E.osPCTEquiv chargedKGRep_spinParity (E.osMollerWaveOut v₀) =
      E.osMollerWaveIn v₁ := by
    rw [E.osPCTEquiv_osMollerWaveOut chargedKGRep_spinParity chargedKGCoeff_onShellPCT v₀,
      chargedKGEigen_fockPCT_zero hm f₀]
  have h_in_eq_out : E.osMollerWaveIn v₁ = E.osMollerWaveOut v₁ := by
    apply E.osToWightmanEquiv.injective
    exact (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveIn v₁).trans
      ((mollerWaveIn_oneParticle_eq_out E.toIsolatedMassShellData
        (show Fin E.mode.ν from (1 : Fin 2)) (conjWavepacket f₀)).trans
        (E.toEuclidIsolatedMassShellData.osToWightmanEquiv_osMollerWaveOut v₁).symm)
  have horth :
      ⟪E.osMollerWaveOut v₀, E.osPCTEquiv chargedKGRep_spinParity (E.osMollerWaveOut v₀)⟫_ℂ =
        0 := by
    rw [hswap, h_in_eq_out]
    refine (E.osMollerWaveOut.inner_map_map v₀ v₁).trans ?_
    change ⟪fockOneParticleVec 2 (0 : Fin 2) f₀,
        fockOneParticleVec 2 (1 : Fin 2) (conjWavepacket f₀)⟫_ℂ = 0
    rw [inner_fockOneParticleVec_eq]
    simp
  have hne : E.osPCTEquiv chargedKGRep_spinParity (E.osMollerWaveOut v₀) ≠
      E.osMollerWaveOut v₀ := by
    intro heq
    rw [heq, inner_self_eq_zero] at horth
    exact hpos_ne horth
  exact ⟨f₀, hpos_ne, hswap, horth, hne⟩

theorem freeDirac_exists_os_oneParticle_kramers_neg {m : ℝ} (hm : 0 < m) :
    let E := freeDiracEuclidPoincareData hm
    ∃ Ψ₁ : E.OSHilbert,
      Ψ₁ ≠ 0 ∧
      E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ₁) = -Ψ₁ ∧
      E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ₁) ≠ Ψ₁ := by
  let E := freeDiracEuclidPoincareData hm
  let v₁ : SymmFockHilbert 2 (-1) := symmFockOneParticleVec 2 (-1) 0 (disjointBumpPacket 1 0)
  have hv1_inner : ⟪v₁, v₁⟫_ℂ ≠ 0 := by
    change ⟪fockOneParticleVec 2 0 (disjointBumpPacket 1 0),
        fockOneParticleVec 2 0 (disjointBumpPacket 1 0)⟫_ℂ ≠ 0
    exact inner_fockOneParticleVec_bump3DWavepacket_ne_zero (0 : Fin 2)
      ![3 * ((0 : Fin 1).val : ℝ), 0, 0] 1 zero_lt_one
  have hv1_ne : v₁ ≠ 0 := fun h0 => hv1_inner (by rw [h0, inner_zero_left])
  let Ψ₁ : E.OSHilbert := E.osMollerWaveOut v₁
  have hpos_ne : Ψ₁ ≠ 0 := by
    intro h0
    exact hv1_ne (E.osMollerWaveOut.injective (h0.trans (map_zero _).symm))
  have hsq : E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ₁) = -Ψ₁ :=
    E.osPCTEquiv_sq_osMollerWaveOut_oneParticle diracRep_spinParity
      (show Fin E.mode.ν from (0 : Fin 2)) (disjointBumpPacket 1 0)
  have hne : E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ₁) ≠ Ψ₁ := by
    intro heq
    rw [hsq] at heq
    have h2 : (2 : ℂ) • Ψ₁ = 0 := by
      have hsub : Ψ₁ - (-Ψ₁) = 0 := by rw [heq, sub_self]
      have hadd : Ψ₁ + Ψ₁ = 0 := by simpa [sub_neg_eq_add] using hsub
      simpa [two_smul] using hadd
    exact hpos_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨Ψ₁, hpos_ne, hsq, hne⟩

theorem chargedDirac_exists_os_oneParticle_kramers_neg {m : ℝ} (hm : 0 < m) :
    let E := chargedDiracEuclidPoincareData hm
    ∃ Ψ₁ : E.OSHilbert,
      Ψ₁ ≠ 0 ∧
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ₁) =
        -Ψ₁ ∧
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ₁) ≠
        Ψ₁ := by
  let E := chargedDiracEuclidPoincareData hm
  let v₁ : SymmFockHilbert 4 (-1) := symmFockOneParticleVec 4 (-1) 0 (disjointBumpPacket 1 0)
  have hv1_inner : ⟪v₁, v₁⟫_ℂ ≠ 0 := by
    change ⟪fockOneParticleVec 4 0 (disjointBumpPacket 1 0),
        fockOneParticleVec 4 0 (disjointBumpPacket 1 0)⟫_ℂ ≠ 0
    exact inner_fockOneParticleVec_bump3DWavepacket_ne_zero (0 : Fin 4)
      ![3 * ((0 : Fin 1).val : ℝ), 0, 0] 1 zero_lt_one
  have hv1_ne : v₁ ≠ 0 := fun h0 => hv1_inner (by rw [h0, inner_zero_left])
  let Ψ₁ : E.OSHilbert := E.osMollerWaveOut v₁
  have hpos_ne : Ψ₁ ≠ 0 := by
    intro h0
    exact hv1_ne (E.osMollerWaveOut.injective (h0.trans (map_zero _).symm))
  have hsq :
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ₁) =
        -Ψ₁ :=
    E.osPCTEquiv_sq_osMollerWaveOut_oneParticle chargedDiracRep_spinParity
      (show Fin E.mode.ν from (0 : Fin 4)) (disjointBumpPacket 1 0)
  have hne :
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ₁) ≠
        Ψ₁ := by
    intro heq
    rw [hsq] at heq
    have h2 : (2 : ℂ) • Ψ₁ = 0 := by
      have hsub : Ψ₁ - (-Ψ₁) = 0 := by rw [heq, sub_self]
      have hadd : Ψ₁ + Ψ₁ = 0 := by simpa [sub_neg_eq_add] using hsub
      simpa [two_smul] using hadd
    exact hpos_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨Ψ₁, hpos_ne, hsq, hne⟩

theorem freeKG_euclid_poincare_pct_master {m : ℝ} (hm : 0 < m) :
    let E := freeKGEuclidPoincareData hm
    let D := E.toIsolatedMassShellData
    AsymptoticCompleteness D ∧
    E.osMollerWaveIn = E.osMollerWaveOut ∧
    Function.Surjective E.osMollerWaveIn ∧
    Function.Surjective E.osMollerWaveOut ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert 1 1),
      E.osPoincareEquiv a A (E.osMollerWaveIn Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPoincareEquiv a A Ψ) ∧
      E.osPoincareEquiv a A (E.osMollerWaveOut Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPoincareEquiv a A Ψ)) ∧
    (∀ Ψ : SymmFockHilbert 1 1,
      E.osPCTEquiv trivialRep_spinParity (E.osMollerWaveOut Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPCTEquiv trivialRep_spinParity
          massiveKGCoeff_onShellPCT Ψ) ∧
      E.osPCTEquiv trivialRep_spinParity (E.osMollerWaveIn Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPCTEquiv trivialRep_spinParity
          massiveKGCoeff_onShellPCT Ψ)) ∧
    (∀ Ψ : E.OSHilbert,
      E.osPCTEquiv trivialRep_spinParity (E.osPCTEquiv trivialRep_spinParity Ψ) =
        E.osLorentzEquiv (-1) Ψ) ∧
    scatteringOperatorCLM D = ContinuousLinearMap.id ℂ (SymmFockHilbert 1 1) ∧
    (∀ (Ψ : SymmFockHilbert 1 1),
      (E.toPoincareData.fockPCTEquiv trivialRep_spinParity massiveKGCoeff_onShellPCT).symm
          (scatteringOperatorCLM D (E.toPoincareData.fockPCTEquiv trivialRep_spinParity
            massiveKGCoeff_onShellPCT Ψ)) =
        (scatteringOperatorCLM D).adjoint Ψ) ∧
    (∀ {η : ℂ}, FullEuclidOSAxioms trivialRep trivialStarStructure η (freeKGFullS m hm) →
      η = 1) ∧
    (∀ r : ℕ, ∃ (s : Fin r → Fin 1) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      E.osMollerWaveIn (symmFockMultiParticleVec 1 1 (Or.inl rfl) r s f) ≠ 0 ∧
      haagRuelleInVec D r s f hf ≠ 0 ∧
      haagRuelleOutVec D r s f hf ≠ 0) := by
  let E := freeKGEuclidPoincareData hm
  have hm_base := freeKG_euclid_scattering_master hm
  have h_syn := fullEuclid_os_poincare_pct_scattering_synthesis E trivialRep_spinParity
    massiveKGCoeff_onShellPCT
  exact ⟨hm_base.1, hm_base.2.1, hm_base.2.2.1, hm_base.2.2.2.1, h_syn.2.2.2.2.2.2.2.2.1,
    h_syn.2.2.2.2.2.2.2.2.2.1, h_syn.2.2.2.2.2.2.2.1, hm_base.2.2.2.2.1,
    h_syn.2.2.2.2.2.2.2.2.2.2.2, hm_base.2.2.2.2.2.1, hm_base.2.2.2.2.2.2⟩

theorem chargedKG_euclid_poincare_pct_master {m : ℝ} (hm : 0 < m) :
    let E := chargedKGEuclidPoincareData hm
    let D := E.toIsolatedMassShellData
    let E_eig := chargedKGEigenEuclidPoincareData hm
    AsymptoticCompleteness D ∧
    E.osMollerWaveIn = E.osMollerWaveOut ∧
    Function.Surjective E.osMollerWaveIn ∧
    Function.Surjective E.osMollerWaveOut ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert 2 1),
      E.osPoincareEquiv a A (E.osMollerWaveIn Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPoincareEquiv a A Ψ) ∧
      E.osPoincareEquiv a A (E.osMollerWaveOut Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPoincareEquiv a A Ψ)) ∧
    (∀ Ψ : SymmFockHilbert 2 1,
      E.osPCTEquiv chargedKGRep_spinParity (E.osMollerWaveOut Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPCTEquiv chargedKGRep_spinParity
          chargedKGCoeff_onShellPCT Ψ) ∧
      E.osPCTEquiv chargedKGRep_spinParity (E.osMollerWaveIn Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPCTEquiv chargedKGRep_spinParity
          chargedKGCoeff_onShellPCT Ψ)) ∧
    scatteringOperatorCLM D = ContinuousLinearMap.id ℂ (SymmFockHilbert 2 1) ∧
    (∀ (f₀ : SmoothWavepacket), (∃ p : Fin 3 → ℝ, f₀.amp p ≠ 0) →
      E.osMollerWaveIn
        (symmFockMultiParticleVec 2 1 (Or.inl rfl) 2 ![0, 1] (fun _ => f₀)) ≠ 0) ∧
    (∀ {η : ℂ}, FullEuclidOSAxioms chargedKGRep chargedKGStarStructure η
      (chargedKGFullS m hm) → η = 1) ∧
    (∀ r : ℕ, ∃ (s : Fin r → Fin 2) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      E.osMollerWaveIn (symmFockMultiParticleVec 2 1 (Or.inl rfl) r s f) ≠ 0 ∧
      haagRuelleInVec D r s f hf ≠ 0 ∧
      haagRuelleOutVec D r s f hf ≠ 0) ∧
    (∃ f₀ : SmoothWavepacket,
      let Ψ_pos := E_eig.osMollerWaveOut (symmFockOneParticleVec 2 1 0 f₀)
      let Ψ_neg := E_eig.osMollerWaveIn (symmFockOneParticleVec 2 1 1 (conjWavepacket f₀))
      Ψ_pos ≠ 0 ∧
      E_eig.osPCTEquiv chargedKGRep_spinParity Ψ_pos = Ψ_neg ∧
      ⟪Ψ_pos, E_eig.osPCTEquiv chargedKGRep_spinParity Ψ_pos⟫_ℂ = 0 ∧
      E_eig.osPCTEquiv chargedKGRep_spinParity Ψ_pos ≠ Ψ_pos) := by
  let E := chargedKGEuclidPoincareData hm
  have hm_base := chargedKG_euclid_scattering_master hm
  have h_syn := fullEuclid_os_poincare_pct_scattering_synthesis E chargedKGRep_spinParity
    chargedKGCoeff_onShellPCT
  exact ⟨hm_base.1, hm_base.2.1, hm_base.2.2.1, hm_base.2.2.2.1, h_syn.2.2.2.2.2.2.2.2.1,
    h_syn.2.2.2.2.2.2.2.2.2.1, hm_base.2.2.2.2.1, hm_base.2.2.2.2.2.1,
    hm_base.2.2.2.2.2.2.1, hm_base.2.2.2.2.2.2.2,
    chargedKGEigen_exists_os_particle_antiparticle_swap hm⟩

theorem freeDirac_euclid_poincare_pct_master {m : ℝ} (hm : 0 < m) :
    let E := freeDiracEuclidPoincareData hm
    let D := E.toIsolatedMassShellData
    AsymptoticCompleteness D ∧
    E.osMollerWaveIn = E.osMollerWaveOut ∧
    Function.Surjective E.osMollerWaveIn ∧
    Function.Surjective E.osMollerWaveOut ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert 2 (-1)),
      E.osPoincareEquiv a A (E.osMollerWaveIn Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPoincareEquiv a A Ψ) ∧
      E.osPoincareEquiv a A (E.osMollerWaveOut Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPoincareEquiv a A Ψ)) ∧
    (∀ Ψ : SymmFockHilbert 2 (-1),
      E.osPCTEquiv diracRep_spinParity (E.osMollerWaveOut Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPCTEquiv diracRep_spinParity
          (diracMassShellCoeff_onShellPCT m) Ψ) ∧
      E.osPCTEquiv diracRep_spinParity (E.osMollerWaveIn Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPCTEquiv diracRep_spinParity
          (diracMassShellCoeff_onShellPCT m) Ψ)) ∧
    (∀ Ψ : E.OSHilbert,
      E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ) =
        E.osLorentzEquiv (-1) Ψ) ∧
    scatteringOperatorCLM D = ContinuousLinearMap.id ℂ (SymmFockHilbert 2 (-1)) ∧
    (∀ (s₀ : Fin 2) (f₀ : SmoothWavepacket),
      E.osMollerWaveIn
        (symmFockMultiParticleVec 2 (-1) (Or.inr rfl) 2 (fun _ => s₀) (fun _ => f₀)) = 0) ∧
    (∀ (f₀ : SmoothWavepacket), (∃ p : Fin 3 → ℝ, f₀.amp p ≠ 0) →
      E.osMollerWaveIn
        (symmFockMultiParticleVec 2 (-1) (Or.inr rfl) 2 ![0, 1] (fun _ => f₀)) ≠ 0) ∧
    (∀ {η : ℂ}, FullEuclidOSAxioms diracRep diracStarStructure η (freeDiracFullS m hm) →
      η = -1) ∧
    (∀ r : ℕ, ∃ (s : Fin r → Fin 2) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      E.osMollerWaveIn (symmFockMultiParticleVec 2 (-1) (Or.inr rfl) r s f) ≠ 0 ∧
      haagRuelleInVec D r s f hf ≠ 0 ∧
      haagRuelleOutVec D r s f hf ≠ 0) ∧
    (∃ Ψ₁ : E.OSHilbert,
      Ψ₁ ≠ 0 ∧
      E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ₁) = -Ψ₁ ∧
      E.osPCTEquiv diracRep_spinParity (E.osPCTEquiv diracRep_spinParity Ψ₁) ≠ Ψ₁) := by
  let E := freeDiracEuclidPoincareData hm
  have hm_base := freeDirac_euclid_scattering_master hm
  have h_syn := fullEuclid_os_poincare_pct_scattering_synthesis E diracRep_spinParity
    (diracMassShellCoeff_onShellPCT m)
  exact ⟨hm_base.1, hm_base.2.1, hm_base.2.2.1, hm_base.2.2.2.1, h_syn.2.2.2.2.2.2.2.2.1,
    h_syn.2.2.2.2.2.2.2.2.2.1, h_syn.2.2.2.2.2.2.2.1, hm_base.2.2.2.2.1,
    hm_base.2.2.2.2.2.1, hm_base.2.2.2.2.2.2.1, hm_base.2.2.2.2.2.2.2.1,
    hm_base.2.2.2.2.2.2.2.2, freeDirac_exists_os_oneParticle_kramers_neg hm⟩

theorem chargedDirac_euclid_poincare_pct_master {m : ℝ} (hm : 0 < m) :
    let E := chargedDiracEuclidPoincareData hm
    let D := E.toIsolatedMassShellData
    AsymptoticCompleteness D ∧
    E.osMollerWaveIn = E.osMollerWaveOut ∧
    Function.Surjective E.osMollerWaveIn ∧
    Function.Surjective E.osMollerWaveOut ∧
    (∀ (a : Fin 4 → ℝ) (A : SL2C) (Ψ : SymmFockHilbert 4 (-1)),
      E.osPoincareEquiv a A (E.osMollerWaveIn Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPoincareEquiv a A Ψ) ∧
      E.osPoincareEquiv a A (E.osMollerWaveOut Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPoincareEquiv a A Ψ)) ∧
    (∀ Ψ : SymmFockHilbert 4 (-1),
      E.osPCTEquiv chargedDiracRep_spinParity (E.osMollerWaveOut Ψ) =
        E.osMollerWaveIn (E.toPoincareData.fockPCTEquiv chargedDiracRep_spinParity
          (chargedDiracCoeff_onShellPCT m) Ψ) ∧
      E.osPCTEquiv chargedDiracRep_spinParity (E.osMollerWaveIn Ψ) =
        E.osMollerWaveOut (E.toPoincareData.fockPCTEquiv chargedDiracRep_spinParity
          (chargedDiracCoeff_onShellPCT m) Ψ)) ∧
    (∀ Ψ : E.OSHilbert,
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ) =
        E.osLorentzEquiv (-1) Ψ) ∧
    scatteringOperatorCLM D = ContinuousLinearMap.id ℂ (SymmFockHilbert 4 (-1)) ∧
    (∀ (s₀ : Fin 4) (f₀ : SmoothWavepacket),
      E.osMollerWaveIn
        (symmFockMultiParticleVec 4 (-1) (Or.inr rfl) 2 (fun _ => s₀) (fun _ => f₀)) = 0) ∧
    (∀ {s₁ s₂ : Fin 4}, s₁ ≠ s₂ → ∀ (f₀ : SmoothWavepacket),
      (∃ p : Fin 3 → ℝ, f₀.amp p ≠ 0) →
      E.osMollerWaveIn
        (symmFockMultiParticleVec 4 (-1) (Or.inr rfl) 2 ![s₁, s₂] (fun _ => f₀)) ≠ 0) ∧
    (∀ {η : ℂ}, FullEuclidOSAxioms chargedDiracRep chargedDiracStarStructure η
      (chargedDiracFullS m hm) → η = -1) ∧
    (∀ r : ℕ, ∃ (s : Fin r → Fin 4) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      E.osMollerWaveIn (symmFockMultiParticleVec 4 (-1) (Or.inr rfl) r s f) ≠ 0 ∧
      haagRuelleInVec D r s f hf ≠ 0 ∧
      haagRuelleOutVec D r s f hf ≠ 0) ∧
    (∃ Ψ₁ : E.OSHilbert,
      Ψ₁ ≠ 0 ∧
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ₁) =
        -Ψ₁ ∧
      E.osPCTEquiv chargedDiracRep_spinParity (E.osPCTEquiv chargedDiracRep_spinParity Ψ₁) ≠
        Ψ₁) := by
  let E := chargedDiracEuclidPoincareData hm
  have hm_base := chargedDirac_euclid_scattering_master hm
  have h_syn := fullEuclid_os_poincare_pct_scattering_synthesis E chargedDiracRep_spinParity
    (chargedDiracCoeff_onShellPCT m)
  exact ⟨hm_base.1, hm_base.2.1, hm_base.2.2.1, hm_base.2.2.2.1, h_syn.2.2.2.2.2.2.2.2.1,
    h_syn.2.2.2.2.2.2.2.2.2.1, h_syn.2.2.2.2.2.2.2.1, hm_base.2.2.2.2.1,
    hm_base.2.2.2.2.2.1, hm_base.2.2.2.2.2.2.1, hm_base.2.2.2.2.2.2.2.1,
    hm_base.2.2.2.2.2.2.2.2, chargedDirac_exists_os_oneParticle_kramers_neg hm⟩

end ConcreteModelsAndWitnesses

end

end QFT
