import QFT.Envelope.ThreePoint.Trimming

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

lemma s62_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma s62_fin3_add12 (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> decide

lemma s62_fin3_add21 (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> decide

def s62Vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] private lemma s62Vec3_0 {α : Type*} (a b c : α) : s62Vec3 a b c 0 = a := rfl
@[simp] private lemma s62Vec3_1 {α : Type*} (a b c : α) : s62Vec3 a b c 1 = b := rfl
@[simp] private lemma s62Vec3_2 {α : Type*} (a b c : α) : s62Vec3 a b c 2 = c := rfl

def IsBarrierUpperBoundOn {m : ℕ} (Φ : (Fin m → ℂ) → ℝ) (M : ℝ)
    (D : Set (Fin m → ℂ)) : Prop :=
  ∀ z ∈ D, Φ z ≤ M

def SatisfiesDiscMaxPrinciple {m : ℕ} (Φ : (Fin m → ℂ) → ℝ)
    (γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)) (W : Set (Fin m → ℂ)) : Prop :=
  ∀ z ∈ W, ∀ M : ℝ, (∀ u ∈ Metric.sphere (0 : ℂ) 1, Φ (γ z u) ≤ M) → Φ (γ z 0) ≤ M

lemma isBarrierUpperBoundOn_union {m : ℕ} {Φ : (Fin m → ℂ) → ℝ} {M : ℝ}
    {D₁ D₂ : Set (Fin m → ℂ)}
    (h₁ : IsBarrierUpperBoundOn Φ M D₁) (h₂ : IsBarrierUpperBoundOn Φ M D₂) :
    IsBarrierUpperBoundOn Φ M (D₁ ∪ D₂) := by
  rintro z (hz₁ | hz₂)
  · exact h₁ z hz₁
  · exact h₂ z hz₂

lemma isBarrierUpperBoundOn_max {m : ℕ} {Φ₁ Φ₂ : (Fin m → ℂ) → ℝ} {M₁ M₂ : ℝ}
    {D : Set (Fin m → ℂ)}
    (h₁ : IsBarrierUpperBoundOn Φ₁ M₁ D) (h₂ : IsBarrierUpperBoundOn Φ₂ M₂ D) :
    IsBarrierUpperBoundOn (fun z => max (Φ₁ z) (Φ₂ z)) (max M₁ M₂) D :=
  fun z hz => max_le_max (h₁ z hz) (h₂ z hz)

lemma isBarrierUpperBoundOn_add_nonneg_smul {m : ℕ} {Φ₁ Φ₂ : (Fin m → ℂ) → ℝ}
    {a b M₁ M₂ : ℝ} {D : Set (Fin m → ℂ)}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : IsBarrierUpperBoundOn Φ₁ M₁ D) (h₂ : IsBarrierUpperBoundOn Φ₂ M₂ D) :
    IsBarrierUpperBoundOn (fun z => a * Φ₁ z + b * Φ₂ z) (a * M₁ + b * M₂) D :=
  fun z hz => add_le_add (mul_le_mul_of_nonneg_left (h₁ z hz) ha)
    (mul_le_mul_of_nonneg_left (h₂ z hz) hb)

lemma satisfiesDiscMaxPrinciple_max {m : ℕ} {Φ₁ Φ₂ : (Fin m → ℂ) → ℝ}
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)} {W : Set (Fin m → ℂ)}
    (h₁ : SatisfiesDiscMaxPrinciple Φ₁ γ W) (h₂ : SatisfiesDiscMaxPrinciple Φ₂ γ W) :
    SatisfiesDiscMaxPrinciple (fun z => max (Φ₁ z) (Φ₂ z)) γ W := by
  intro z hz M hM
  exact max_le
    (h₁ z hz M fun u hu => le_trans (le_max_left _ _) (hM u hu))
    (h₂ z hz M fun u hu => le_trans (le_max_right _ _) (hM u hu))

lemma satisfiesDiscMaxPrinciple_norm_of_differentiableOn {m : ℕ}
    {g : (Fin m → ℂ) → ℂ} {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    {W U_z : Set (Fin m → ℂ)} {U_u : Set ℂ} {Ω : Set (Fin m → ℂ)}
    (hW_sub : W ⊆ U_z) (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (hγ_maps : ∀ z ∈ W, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ Ω)
    (hΩ_open : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω) :
    SatisfiesDiscMaxPrinciple (fun z => ‖g z‖) γ W := by
  intro z hz M hM
  have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) := by
    have h_pair : DifferentiableOn ℂ (fun u : ℂ => (z, u)) (Metric.closedBall (0 : ℂ) 1) :=
      (differentiable_const z).differentiableOn.prodMk differentiable_id.differentiableOn
    exact (hγ.differentiableOn one_ne_zero).comp h_pair fun u hu =>
      ⟨hW_sub hz, hcb_sub hu⟩
  have hcomp_diff : DifferentiableOn ℂ (fun u => g (γ z u)) (Metric.closedBall (0 : ℂ) 1) :=
    fun u hu => ((hg (γ z u) (hγ_maps z hz u hu)).differentiableAt
      (hΩ_open.mem_nhds (hγ_maps z hz u hu))).comp_differentiableWithinAt u (hγz_diff u hu)
  have hdc : DiffContOnCl ℂ (fun u => g (γ z u)) (Metric.ball (0 : ℂ) 1) :=
    ⟨hcomp_diff.mono Metric.ball_subset_closedBall,
      by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hcomp_diff.continuousOn⟩
  have hfront : ∀ u ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g (γ z u)‖ ≤ M := by
    intro u hu
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hu
    exact hM u hu
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hfront ?_
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact Metric.mem_closedBall_self zero_le_one

lemma satisfiesDiscMaxPrinciple_re_of_differentiableOn {m : ℕ}
    {g : (Fin m → ℂ) → ℂ} {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    {W U_z : Set (Fin m → ℂ)} {U_u : Set ℂ} {Ω : Set (Fin m → ℂ)}
    (hW_sub : W ⊆ U_z) (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (hγ_maps : ∀ z ∈ W, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ Ω)
    (hΩ_open : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω) :
    SatisfiesDiscMaxPrinciple (fun z => (g z).re) γ W := by
  have hexp_diff : DifferentiableOn ℂ (fun w => Complex.exp (g w)) Ω :=
    fun w hw => (Complex.differentiableAt_exp.comp w
      ((hg w hw).differentiableAt (hΩ_open.mem_nhds hw))).differentiableWithinAt
  have hnorm_max := satisfiesDiscMaxPrinciple_norm_of_differentiableOn hW_sub hcb_sub hγ
    hγ_maps hΩ_open hexp_diff
  intro z hz M hM
  have hexp_sph : ∀ u ∈ Metric.sphere (0 : ℂ) 1, ‖Complex.exp (g (γ z u))‖ ≤ Real.exp M := by
    intro u hu
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hM u hu)
  have h0 := hnorm_max z hz (Real.exp M) hexp_sph
  change ‖Complex.exp (g (γ z 0))‖ ≤ Real.exp M at h0
  rw [Complex.norm_exp] at h0
  exact Real.exp_le_exp.mp h0

theorem hartogsStep_barrier_le {m : ℕ} {Φ : (Fin m → ℂ) → ℝ} {M : ℝ}
    {D W : Set (Fin m → ℂ)} {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    (hD : IsBarrierUpperBoundOn Φ M D)
    (hmax : SatisfiesDiscMaxPrinciple Φ γ W)
    (hγ0 : ∀ z ∈ W, γ z 0 = z)
    (hsph : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D) :
    IsBarrierUpperBoundOn Φ M (D ∪ W) := by
  refine isBarrierUpperBoundOn_union hD fun z hz => ?_
  rw [← hγ0 z hz]
  exact hmax z hz M fun u hu => hD (γ z u) (hsph z hz u hu)

theorem hartogsChain_barrier_le {m : ℕ} {Φ : (Fin m → ℂ) → ℝ} {M : ℝ}
    (n : ℕ) (D : ℕ → Set (Fin m → ℂ)) (W : ℕ → Set (Fin m → ℂ))
    (γ : ℕ → (Fin m → ℂ) → ℂ → (Fin m → ℂ))
    (hD0 : IsBarrierUpperBoundOn Φ M (D 0))
    (hstep : ∀ j < n, D (j + 1) ⊆ D j ∪ W j)
    (hmax : ∀ j < n, SatisfiesDiscMaxPrinciple Φ (γ j) (W j))
    (hγ0 : ∀ j < n, ∀ z ∈ W j, γ j z 0 = z)
    (hsph : ∀ j < n, ∀ z ∈ W j, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ j z u ∈ D j) :
    IsBarrierUpperBoundOn Φ M (D n) := by
  induction n with
  | zero => exact hD0
  | succ k ih =>
    have hk : IsBarrierUpperBoundOn Φ M (D k) :=
      ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
        (fun j hj => hmax j (Nat.lt_succ_of_lt hj))
        (fun j hj => hγ0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => hsph j (Nat.lt_succ_of_lt hj))
    have hu : IsBarrierUpperBoundOn Φ M (D k ∪ W k) :=
      hartogsStep_barrier_le hk (hmax k (Nat.lt_succ_self k))
        (hγ0 k (Nat.lt_succ_self k)) (hsph k (Nat.lt_succ_self k))
    exact fun z hz => hu z (hstep k (Nat.lt_succ_self k) hz)

theorem no_hartogsChain_of_strict_barrier {m : ℕ} {Φ : (Fin m → ℂ) → ℝ} {M : ℝ}
    {z_star : Fin m → ℂ} {D Ω : Set (Fin m → ℂ)}
    (hchain : ∀ Ψ : (Fin m → ℂ) → ℝ, Ψ = Φ → IsBarrierUpperBoundOn Ψ M D →
      IsBarrierUpperBoundOn Ψ M Ω)
    (hD : IsBarrierUpperBoundOn Φ M D)
    (hstrict : M < Φ z_star) :
    z_star ∉ Ω := by
  intro hz
  have hle := hchain Φ rfl hD z_star hz
  linarith

theorem hartogsStep_norm_extension_le {m : ℕ} {D W U_z : Set (Fin m → ℂ)} {U_u : Set ℂ}
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)} {f F : (Fin m → ℂ) → ℂ} {M : ℝ}
    (hD_open : IsOpen D) (hW_open : IsOpen W)
    (hW_sub : W ⊆ U_z) (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (hγ0 : ∀ z ∈ W, γ z 0 = z)
    (hsph : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_cb : ∀ z ∈ W, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D ∪ W)
    (hf_bnd : ∀ z ∈ D, ‖f z‖ ≤ M)
    (hF_diff : DifferentiableOn ℂ F (D ∪ W))
    (hF_eq : Set.EqOn F f D) :
    IsBarrierUpperBoundOn (fun z => ‖F z‖) M (D ∪ W) := by
  have hD_bnd : IsBarrierUpperBoundOn (fun z => ‖F z‖) M D := fun z hz => by
    dsimp only
    rw [hF_eq hz]
    exact hf_bnd z hz
  have hmax := satisfiesDiscMaxPrinciple_norm_of_differentiableOn hW_sub hcb_sub hγ
    h_cb (hD_open.union hW_open) hF_diff
  exact hartogsStep_barrier_le hD_bnd hmax hγ0 hsph

theorem no_hartogsStep_norm_target {m : ℕ} {D W U_z : Set (Fin m → ℂ)} {U_u : Set ℂ}
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)} {f F : (Fin m → ℂ) → ℂ} {M : ℝ}
    (hD_open : IsOpen D) (hW_open : IsOpen W)
    (hW_sub : W ⊆ U_z) (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (hγ0 : ∀ z ∈ W, γ z 0 = z)
    (hsph : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_cb : ∀ z ∈ W, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D ∪ W)
    (hf_bnd : ∀ z ∈ D, ‖f z‖ ≤ M)
    (hF_diff : DifferentiableOn ℂ F (D ∪ W))
    (hF_eq : Set.EqOn F f D)
    {z_star : Fin m → ℂ} (hstrict : M < ‖F z_star‖) :
    z_star ∉ D ∪ W := by
  intro hz
  have hle := hartogsStep_norm_extension_le hD_open hW_open hW_sub hcb_sub hγ hγ0 hsph h_cb
    hf_bnd hF_diff hF_eq z_star hz
  linarith

theorem not_stage61InvExtDomain3_subset_kallenWightmanDomain3 :
    ¬ (stage61InvExtDomain3 ⊆ kallenWightmanDomain3) := by
  intro hsub
  have hw := witnessCutMinusKW3_mem_globalInvExtDomain3_diff_kw
  have hmem : witnessCutMinusKW3 ∈ kallenWightmanDomain3 :=
    hsub (globalInvExtDomain3_ssubset_stage61InvExtDomain3.1 hw.1)
  exact hw.2 hmem

lemma s62_norm_stage61PierceTube3 {W : Fin 3 → ℂ} (hW : W ∈ stage61PierceTube3) :
    4 < ‖W 0‖ ∧ ‖W 0‖ < 6 ∧ 4 < ‖W 1‖ ∧ ‖W 1‖ < 6 ∧ 17 < ‖W 2‖ ∧ ‖W 2‖ < 20 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hre_bnd : ∀ k : Fin 3, |((Z k).re - (pierceCenterLog k).re)| < 1 / 5000 := by
    intro k
    have hd := Complex.abs_re_le_norm (Z k - pierceSlideLog t k)
    rw [Complex.sub_re, ← Complex.dist_eq] at hd
    have hps_re : (pierceSlideLog t k).re = (pierceCenterLog k).re := by
      dsimp [pierceSlideLog]
      rcases s62_fin3_cases k with rfl | rfl | rfl <;>
        · simp [pierceSlideDirLog]
    rw [hps_re] at hd
    exact lt_of_le_of_lt hd (hdist k)
  have hnorm_eq : ∀ k : Fin 3, ‖invExpMap3 Z k‖ =
      ‖pierceWitness3 k‖ * Real.exp ((Z k).re - (pierceCenterLog k).re) := by
    intro k
    have hcut : pierceWitness3 k ∉ nonnegRealRay := by
      intro ⟨him, _⟩
      rcases s62_fin3_cases k with rfl | rfl | rfl <;>
        · revert him; simp [pierceWitness3]
    have hne : -(pierceWitness3 k) ≠ 0 :=
      neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hcut)
    have hp_re : (pierceCenterLog k).re = Real.log ‖pierceWitness3 k‖ := by
      simp [pierceCenterLog, invLogMap3, Complex.log_re, norm_neg]
    dsimp [invExpMap3]
    calc ‖-Complex.exp (Z k)‖ = Real.exp (Z k).re := by rw [norm_neg, Complex.norm_exp]
      _ = Real.exp (Real.log ‖pierceWitness3 k‖ + ((Z k).re - (pierceCenterLog k).re)) := by
          congr 1; rw [hp_re]; ring
      _ = Real.exp (Real.log ‖pierceWitness3 k‖) *
            Real.exp ((Z k).re - (pierceCenterLog k).re) := Real.exp_add _ _
      _ = ‖pierceWitness3 k‖ * Real.exp ((Z k).re - (pierceCenterLog k).re) := by
          rw [Real.exp_log (norm_pos_iff.mpr (neg_ne_zero.mp hne))]
  have hexp_bnd : ∀ k : Fin 3, 499 / 500 ≤ Real.exp ((Z k).re - (pierceCenterLog k).re) ∧
      Real.exp ((Z k).re - (pierceCenterLog k).re) ≤ 501 / 500 := by
    intro k
    have hab := abs_lt.mp (hre_bnd k)
    have hlo : 499 / 500 ≤ Real.exp ((Z k).re - (pierceCenterLog k).re) := by
      have h1 := Real.add_one_le_exp ((Z k).re - (pierceCenterLog k).re)
      linarith
    have hhi : Real.exp ((Z k).re - (pierceCenterLog k).re) ≤ 501 / 500 := by
      have h1 : 1 - 1 / 5000 ≤ Real.exp (-((Z k).re - (pierceCenterLog k).re)) := by
        linarith [Real.add_one_le_exp (-((Z k).re - (pierceCenterLog k).re))]
      rw [Real.exp_neg] at h1
      have h2 : Real.exp ((Z k).re - (pierceCenterLog k).re) ≤ (1 - (1 / 5000 : ℝ))⁻¹ := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 5000) h1
      linarith [h2, (by norm_num : (1 - (1 / 5000 : ℝ))⁻¹ ≤ 501 / 500)]
    exact ⟨hlo, hhi⟩
  have hn0 : ‖pierceWitness3 0‖ = 5 := by
    have h1 : ‖pierceWitness3 0‖ ^ 2 = 25 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pierceWitness3]; norm_num
    nlinarith [norm_nonneg (pierceWitness3 0)]
  have hn1 : ‖pierceWitness3 1‖ = 5 := by
    have h1 : ‖pierceWitness3 1‖ ^ 2 = 25 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pierceWitness3]; norm_num
    nlinarith [norm_nonneg (pierceWitness3 1)]
  have hn2 : 18 < ‖pierceWitness3 2‖ ∧ ‖pierceWitness3 2‖ < 19 := by
    have h1 : ‖pierceWitness3 2‖ ^ 2 = (1129 / 60 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pierceWitness3]; norm_num
    constructor <;> nlinarith [norm_nonneg (pierceWitness3 2)]
  rw [hnorm_eq 0, hnorm_eq 1, hnorm_eq 2, hn0, hn1]
  refine ⟨by linarith [(hexp_bnd 0).1], by linarith [(hexp_bnd 0).2],
    by linarith [(hexp_bnd 1).1], by linarith [(hexp_bnd 1).2],
    by nlinarith [hn2.1, (hexp_bnd 2).1], by nlinarith [hn2.2, (hexp_bnd 2).2]⟩

private lemma s62_all_norm_gt_four_stage61Tubes {W : Fin 3 → ℂ}
    (hW : W ∈ stage61Tube0 ∨ W ∈ stage61Tube1 ∨ W ∈ stage61Tube2) :
    ∀ k : Fin 3, 4 < ‖W k‖ := by
  have h4 : ∀ W' ∈ stage61PierceTube3, ∀ k : Fin 3, 4 < ‖W' k‖ := by
    intro W' hW' k
    have hn := s62_norm_stage61PierceTube3 hW'
    rcases s62_fin3_cases k with rfl | rfl | rfl
    · exact hn.1
    · exact hn.2.2.1
    · linarith [hn.2.2.2.2.1]
  rcases hW with h0 | h1 | h2
  · exact h4 W h0
  · rcases h1 with ⟨W', hW', rfl⟩
    intro k
    exact h4 W' hW' _
  · rcases h2 with ⟨W', hW', rfl⟩
    intro k
    exact h4 W' hW' _

theorem not_kallenWightmanDomain3_subset_stage61InvExtDomain3 :
    ¬ (kallenWightmanDomain3 ⊆ stage61InvExtDomain3) := by
  intro hsub
  have heq := equilateralOuterWitness3_mem_kw_diff_global
  have hmem := hsub heq.1
  rcases hmem with ((hgl | h0) | h1) | h2
  · exact heq.2 hgl
  · have hlt : ‖equilateralOuterWitness3 0‖ < 2 := by
      have hsq : ‖equilateralOuterWitness3 0‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [equilateralOuterWitness3]; norm_num
      nlinarith [norm_nonneg (equilateralOuterWitness3 0)]
    linarith [s62_all_norm_gt_four_stage61Tubes (Or.inl h0) 0, hlt]
  · have hlt : ‖equilateralOuterWitness3 0‖ < 2 := by
      have hsq : ‖equilateralOuterWitness3 0‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [equilateralOuterWitness3]; norm_num
      nlinarith [norm_nonneg (equilateralOuterWitness3 0)]
    linarith [s62_all_norm_gt_four_stage61Tubes (Or.inr (Or.inl h1)) 0, hlt]
  · have hlt : ‖equilateralOuterWitness3 0‖ < 2 := by
      have hsq : ‖equilateralOuterWitness3 0‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [equilateralOuterWitness3]; norm_num
      nlinarith [norm_nonneg (equilateralOuterWitness3 0)]
    linarith [s62_all_norm_gt_four_stage61Tubes (Or.inr (Or.inr h2)) 0, hlt]

theorem not_isEnvelopeOfHolomorphyC_invariantPermutedTube3_kallenWightmanDomain3 :
    ∀ Ω : Set (Fin 3 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
      IsDomainOfHolomorphyC Ω →
      Ω ≠ kallenWightmanDomain3 := by
  intro Ω hΩ_ext hΩ_hol heq
  rcases hΩ_ext.2.1.nonempty with ⟨_, _⟩
  subst heq
  exact not_isDomainOfHolomorphyC_kallenWightmanDomain3 hΩ_hol

private lemma s62_equalPhase_sqrt_gt_add_tube11D3 {w : ℂ} (hw : w ∉ nonnegRealRay)
    {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hcone : Real.sqrt r₀ + Real.sqrt r₁ < Real.sqrt r₂) :
    s62Vec3 ((r₀ : ℂ) * w) ((r₁ : ℂ) * w) ((r₂ : ℂ) * w) ∈ invariantTube11D3 := by
  let s : ℂ := cutSqrt w
  have hs_im : 0 < -s.im := cutSqrt_neg_im_pos hw
  have hs_sq : s ^ 2 = w := cutSqrt_sq hw
  let q₀ : ℝ := Real.sqrt r₀
  let q₁ : ℝ := Real.sqrt r₁
  have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr hr₀
  have hq₁_pos : 0 < q₁ := Real.sqrt_pos.mpr hr₁
  have hq₀_sq : q₀ ^ 2 = r₀ := Real.sq_sqrt hr₀.le
  have hq₁_sq : q₁ ^ 2 = r₁ := Real.sq_sqrt hr₁.le
  have hq₂_sq : Real.sqrt r₂ ^ 2 = r₂ := Real.sq_sqrt hr₂.le
  have hsum_sq : (q₀ + q₁) ^ 2 < r₂ := by
    have h1 : (q₀ + q₁) ^ 2 < Real.sqrt r₂ ^ 2 := by
      nlinarith [hq₀_pos, hq₁_pos, Real.sqrt_nonneg r₂, hcone]
    linarith [hq₂_sq]
  let S : ℝ := r₂ - r₀ - r₁
  have hS_gt : 2 * q₀ * q₁ < S := by
    dsimp [S]
    linarith [hq₀_sq, hq₁_sq, hsum_sq, (by ring : (q₀ + q₁) ^ 2 = q₀ ^ 2 + q₁ ^ 2 + 2 * q₀ * q₁)]
  have hS_pos : 0 < S := lt_trans (mul_pos (mul_pos (by norm_num) hq₀_pos) hq₁_pos) hS_gt
  let D : ℝ := S ^ 2 - 4 * r₀ * r₁
  have hD_pos : 0 < D := by
    have h4 : 4 * r₀ * r₁ = (2 * q₀ * q₁) ^ 2 := by
      rw [← hq₀_sq, ← hq₁_sq]; ring
    dsimp [D]
    nlinarith [mul_pos hq₀_pos hq₁_pos, hS_gt, h4]
  let a : ℝ := (S + Real.sqrt D) / (2 * q₁)
  let b : ℝ := r₀ / a
  let c : ℝ := q₁
  let d : ℝ := q₁
  have ha_pos : 0 < a :=
    div_pos (add_pos hS_pos (Real.sqrt_pos.mpr hD_pos)) (mul_pos (by norm_num) hq₁_pos)
  have hb_pos : 0 < b := div_pos hr₀ ha_pos
  have hc_pos : 0 < c := hq₁_pos
  have hd_pos : 0 < d := hq₁_pos
  have ha_quad : q₁ * a ^ 2 - S * a + q₁ * r₀ = 0 := by
    have hD_sq : Real.sqrt D ^ 2 = S ^ 2 - 4 * r₀ * r₁ := Real.sq_sqrt hD_pos.le
    dsimp [a]
    field_simp [hq₁_pos.ne']
    have hq1_r : q₁ ^ 2 = r₁ := hq₁_sq
    nlinarith [hD_sq, hq1_r]
  have hab : a * b = r₀ := by
    dsimp [b]
    field_simp [ha_pos.ne']
  have hcd : c * d = r₁ := by
    dsimp [c, d]
    rw [← sq]
    exact hq₁_sq
  have hac_bd : (a + c) * (b + d) = r₂ := by
    have hmid : a * d + b * c = S := by
      dsimp [c, d, b]
      field_simp [ha_pos.ne']
      linarith [ha_quad]
    calc (a + c) * (b + d) = a * b + c * d + (a * d + b * c) := by ring
      _ = r₀ + r₁ + S := by rw [hab, hcd, hmid]
      _ = r₂ := by dsimp [S]; ring
  refine ⟨(a : ℂ) * s, (b : ℂ) * s, (c : ℂ) * s, (d : ℂ) * s,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← mul_neg]
    exact mul_pos ha_pos hs_im
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← mul_neg]
    exact mul_pos hb_pos hs_im
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← mul_neg]
    exact mul_pos hc_pos hs_im
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← mul_neg]
    exact mul_pos hd_pos hs_im
  · exact Eq.symm (calc ((a : ℂ) * s) * ((b : ℂ) * s)
        = ((a * b : ℝ) : ℂ) * s ^ 2 := by push_cast; ring
      _ = (r₀ : ℂ) * w := by rw [hab, hs_sq])
  · exact Eq.symm (calc ((c : ℂ) * s) * ((d : ℂ) * s)
        = ((c * d : ℝ) : ℂ) * s ^ 2 := by push_cast; ring
      _ = (r₁ : ℂ) * w := by rw [hcd, hs_sq])
  · exact Eq.symm (calc ((a : ℂ) * s + (c : ℂ) * s) * ((b : ℂ) * s + (d : ℂ) * s)
        = (((a + c) * (b + d) : ℝ) : ℂ) * s ^ 2 := by push_cast; ring
      _ = (r₂ : ℂ) * w := by rw [hac_bd, hs_sq])

theorem mem_invariantPermutedTube3_of_equalPhase_sqrt_gt_add {w : ℂ}
    (hw : w ∉ nonnegRealRay) {R : Fin 3 → ℝ} (hR : ∀ k, 0 < R k)
    (hcone : Real.sqrt (R 2) > Real.sqrt (R 0) + Real.sqrt (R 1) ∨
      Real.sqrt (R 0) > Real.sqrt (R 1) + Real.sqrt (R 2) ∨
      Real.sqrt (R 1) > Real.sqrt (R 2) + Real.sqrt (R 0)) :
    (fun k => ((R k : ℝ) : ℂ) * w) ∈ invariantPermutedTube3 := by
  let W : Fin 3 → ℂ := fun k => ((R k : ℝ) : ℂ) * w
  have h1_perm : ∀ X : Fin 3 → ℂ, permInv3 (1 : Equiv.Perm (Fin 3)) X = X := fun X => by
    ext k; dsimp [permInv3]; simp [s62_fin3_add21]
  rcases hcone with h2 | h0 | h1
  · have h11d := s62_equalPhase_sqrt_gt_add_tube11D3 hw (hR 0) (hR 1) (hR 2) h2
    have heq : s62Vec3 ((R 0 : ℂ) * w) ((R 1 : ℂ) * w) ((R 2 : ℂ) * w) = W := by
      ext k; rcases s62_fin3_cases k with rfl | rfl | rfl <;> rfl
    rw [heq] at h11d
    have het : W ∈ invariantExtendedTube3 :=
      invariantExtendedTube3_eq_invariantTube11D3.symm ▸ h11d
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Set.mem_preimage, h1_perm]
    exact het
  · have h11d := s62_equalPhase_sqrt_gt_add_tube11D3 hw (hR 1) (hR 2) (hR 0) h0
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hidx0 : σ 2 + 1 = 1 := by decide
    have hidx1 : σ 0 + 1 = 2 := by decide
    have hidx2 : σ 1 + 1 = 0 := by decide
    have heq : s62Vec3 ((R 1 : ℂ) * w) ((R 2 : ℂ) * w) ((R 0 : ℂ) * w) = permInv3 σ W := by
      ext k; fin_cases k <;> dsimp [permInv3, s62Vec3, W]
      · rw [hidx0]
      · rw [hidx1]
      · rw [hidx2]
    rw [heq] at h11d
    have het : permInv3 σ W ∈ invariantExtendedTube3 :=
      invariantExtendedTube3_eq_invariantTube11D3.symm ▸ h11d
    have hperm : permInv3 σ W ∈ invariantPermutedTube3 := by
      rw [invariantPermutedTube3_eq_union_perm]
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      rw [Set.mem_preimage, h1_perm]
      exact het
    have hback := invariantPermutedTube3_perm_invariant σ⁻¹ hperm
    have hcyc : permInv3 σ⁻¹ (permInv3 σ W) = W := by
      ext k
      dsimp [permInv3]
      rw [s62_fin3_add12]
      rw [σ.apply_symm_apply, s62_fin3_add21]
    rwa [hcyc] at hback
  · have h11d := s62_equalPhase_sqrt_gt_add_tube11D3 hw (hR 2) (hR 0) (hR 1) h1
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hidx0 : σ 2 + 1 = 2 := by decide
    have hidx1 : σ 0 + 1 = 0 := by decide
    have hidx2 : σ 1 + 1 = 1 := by decide
    have heq : s62Vec3 ((R 2 : ℂ) * w) ((R 0 : ℂ) * w) ((R 1 : ℂ) * w) = permInv3 σ W := by
      ext k; fin_cases k <;> dsimp [permInv3, s62Vec3, W]
      · rw [hidx0]
      · rw [hidx1]
      · rw [hidx2]
    rw [heq] at h11d
    have het : permInv3 σ W ∈ invariantExtendedTube3 :=
      invariantExtendedTube3_eq_invariantTube11D3.symm ▸ h11d
    have hperm : permInv3 σ W ∈ invariantPermutedTube3 := by
      rw [invariantPermutedTube3_eq_union_perm]
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      rw [Set.mem_preimage, h1_perm]
      exact het
    have hback := invariantPermutedTube3_perm_invariant σ⁻¹ hperm
    have hcyc : permInv3 σ⁻¹ (permInv3 σ W) = W := by
      ext k
      dsimp [permInv3]
      rw [s62_fin3_add12]
      rw [σ.apply_symm_apply, s62_fin3_add21]
    rwa [hcyc] at hback

private lemma s62_notMem_nonnegRealRay_of_im_neg {w : ℂ} (hw : w.im < 0) :
    w ∉ nonnegRealRay := by
  rintro ⟨hm, _⟩
  exact hw.ne hm

private lemma s62_cutArg_pos_of_im_neg {w : ℂ} (hw : w.im < 0) :
    0 < cutArg w ∧ cutArg w < Real.pi := by
  have hcut := s62_notMem_nonnegRealRay_of_im_neg hw
  have hioo := cutArg_mem_Ioo hcut
  have hmul := congrArg Complex.im (norm_mul_exp_cutArg w)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, Complex.neg_im] at hmul
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h0; rw [h0, Complex.zero_im] at hw; linarith)
  have hsin : 0 < Real.sin (cutArg w) := by nlinarith only [hmul, hw, hw_pos]
  refine ⟨?_, hioo.2⟩
  by_contra hle
  push Not at hle
  have hpos_neg : 0 ≤ -cutArg w := by linarith only [hle]
  have hpi_neg : -cutArg w < Real.pi := by linarith only [hioo.1]
  have hsn : 0 ≤ Real.sin (-cutArg w) :=
    Real.sin_nonneg_of_mem_Icc ⟨hpos_neg, hpi_neg.le⟩
  rw [Real.sin_neg] at hsn
  linarith only [hsin, hsn]

private lemma s62_cutArg_add_lt_pi_of_mul_im_pos {a b : ℂ}
    (ha : a.im < 0) (hb : b.im < 0) (hab : 0 < (a * b).im) :
    cutArg a + cutArg b < Real.pi := by
  have hca := s62_cutArg_pos_of_im_neg ha
  have hcb := s62_cutArg_pos_of_im_neg hb
  have hna := norm_mul_exp_cutArg a
  have hnb := norm_mul_exp_cutArg b
  have hprod : ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp (((cutArg a + cutArg b : ℝ) : ℂ) * Complex.I) =
      a * b := by
    have hneg : (-a) * (-b) = a * b := by ring
    rw [← hneg, ← hna, ← hnb]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have him := congrArg Complex.im hprod
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (by intro h0; rw [h0] at ha; simp at ha)
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (by intro h0; rw [h0] at hb; simp at hb)
  have him' : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (cutArg a + cutArg b) := by
    rw [Complex.mul_im, ← him]
  have hsin : 0 < Real.sin (cutArg a + cutArg b) := by
    rw [him'] at hab
    nlinarith only [hab, mul_pos ha_pos hb_pos]
  by_contra hge
  push Not at hge
  have hmem : cutArg a + cutArg b - Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith only [hge], by linarith only [hca.2, hcb.2]⟩
  have hsn := Real.sin_nonneg_of_mem_Icc hmem
  rw [Real.sin_sub_pi] at hsn
  linarith only [hsin, hsn]

lemma s62_mem_bochnerInvDomain3_of_im_neg {W : Fin 3 → ℂ}
    (him : ∀ k : Fin 3, (W k).im < 0)
    (hpos : 0 < (W 0 * W 1 * W 2).im ∨ 0 < (W 0 * W 1).im ∨
      0 < (W 0 * W 2).im ∨ 0 < (W 1 * W 2).im) :
    W ∈ bochnerInvDomain3 := by
  have hc : ∀ k : Fin 3, 0 < cutArg (W k) ∧ cutArg (W k) < Real.pi :=
    fun k => s62_cutArg_pos_of_im_neg (him k)
  have hcut : W ∈ invariantCutDomain3 := fun k => s62_notMem_nonnegRealRay_of_im_neg (him k)
  refine ⟨hcut, ?_, ?_, ?_⟩
  · intro k
    rw [abs_of_pos (hc k).1]
    exact (hc k).2
  · intro i j
    exact abs_lt.mpr ⟨by linarith only [(hc i).1, (hc j).2],
      by linarith only [(hc i).2, (hc j).1]⟩
  · have hs_pos : 0 < cutArg (W 0) + cutArg (W 1) + cutArg (W 2) :=
      by linarith only [(hc 0).1, (hc 1).1, (hc 2).1]
    rw [abs_of_pos hs_pos]
    rcases hpos with h012 | h01 | h02 | h12
    · have hna := norm_mul_exp_cutArg (W 0)
      have hnb := norm_mul_exp_cutArg (W 1)
      have hnc := norm_mul_exp_cutArg (W 2)
      have hprod : -((‖W 0‖ * ‖W 1‖ * ‖W 2‖ : ℝ) : ℂ) *
          Complex.exp (((cutArg (W 0) + cutArg (W 1) + cutArg (W 2) : ℝ) : ℂ) * Complex.I) =
          W 0 * W 1 * W 2 := by
        have hneg : (-W 0) * (-W 1) * (-W 2) = -(W 0 * W 1 * W 2) := by ring
        calc -((‖W 0‖ * ‖W 1‖ * ‖W 2‖ : ℝ) : ℂ) *
              Complex.exp (((cutArg (W 0) + cutArg (W 1) + cutArg (W 2) : ℝ) : ℂ) * Complex.I)
            = -((↑‖W 0‖ * Complex.exp (↑(cutArg (W 0)) * Complex.I)) *
                (↑‖W 1‖ * Complex.exp (↑(cutArg (W 1)) * Complex.I)) *
                (↑‖W 2‖ * Complex.exp (↑(cutArg (W 2)) * Complex.I))) := by
              push_cast
              rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
              ring
          _ = -((-W 0) * (-W 1) * (-W 2)) := by rw [hna, hnb, hnc]
          _ = W 0 * W 1 * W 2 := by rw [hneg, neg_neg]
      have him3 := congrArg Complex.im hprod
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        neg_zero, zero_mul, add_zero] at him3
      have hn_pos : 0 < ‖W 0‖ * ‖W 1‖ * ‖W 2‖ :=
        mul_pos (mul_pos (norm_pos_iff.mpr (fun h0 => by have h := him 0; rw [h0] at h; simp at h))
          (norm_pos_iff.mpr (fun h0 => by have h := him 1; rw [h0] at h; simp at h)))
          (norm_pos_iff.mpr (fun h0 => by have h := him 2; rw [h0] at h; simp at h))
      have him3' : (W 0 * W 1 * W 2).im =
          -(‖W 0‖ * ‖W 1‖ * ‖W 2‖) * Real.sin (cutArg (W 0) + cutArg (W 1) + cutArg (W 2)) := by
        rw [Complex.mul_im, Complex.mul_im, ← him3]
      have hsin_neg : Real.sin (cutArg (W 0) + cutArg (W 1) + cutArg (W 2)) < 0 := by
        rw [him3'] at h012
        nlinarith only [h012, hn_pos]
      by_contra hge
      push Not at hge
      have hmem : cutArg (W 0) + cutArg (W 1) + cutArg (W 2) - 2 * Real.pi ∈
          Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith only [hge], by linarith only [(hc 0).2, (hc 1).2, (hc 2).2]⟩
      have hsn := Real.sin_nonneg_of_mem_Icc hmem
      rw [Real.sin_sub_two_pi] at hsn
      linarith only [hsin_neg, hsn]
    · have hlt := s62_cutArg_add_lt_pi_of_mul_im_pos (him 0) (him 1) h01
      linarith only [hlt, (hc 2).2]
    · have hlt := s62_cutArg_add_lt_pi_of_mul_im_pos (him 0) (him 2) h02
      linarith only [hlt, (hc 1).2]
    · have hlt := s62_cutArg_add_lt_pi_of_mul_im_pos (him 1) (him 2) h12
      linarith only [hlt, (hc 0).2]

private def s62Q4Res (W : Fin 3 → ℂ) : ℝ :=
  (W 0 * W 1).im ^ 2 - (W 0 * W 1).im * (W 0 + W 1 - W 2).re * (W 0 + W 1 - W 2).im +
    (W 0 * W 1).re * (W 0 + W 1 - W 2).im ^ 2

private lemma s62_mem_invariantAlgSet3_of_q4 {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (hs : 0 < (W 0 + W 1 - W 2).im)
    (hq : 0 < (W 0 * W 1).im ∨ s62Q4Res W < 0) :
    W ∈ invariantAlgSet3 := by
  refine ⟨s62_notMem_nonnegRealRay_of_im_neg h0, s62_notMem_nonnegRealRay_of_im_neg h1, ?_, ?_⟩
  · intro τ hτ ⟨hm, _⟩
    have him : ((τ : ℂ) ^ 2 * W 0 + (τ : ℂ) * (W 2 - W 0 - W 1) + W 1).im =
        τ ^ 2 * (W 0).im - τ * (W 0 + W 1 - W 2).im + (W 1).im := by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, sq]
      ring
    rw [him] at hm
    nlinarith [sq_pos_of_pos hτ, mul_pos hτ hs, h0, h1]
  · intro r hr hpoly
    have hkw : kallenWightmanPoly (W 0) (W 1) (W 2) r =
        ((r ^ 2 : ℝ) : ℂ) + (r : ℂ) * (W 0 + W 1 - W 2) + W 0 * W 1 := by
      dsimp [kallenWightmanPoly]; push_cast; rfl
    have him_eq := congrArg Complex.im hpoly
    have hre_eq := congrArg Complex.re hpoly
    rw [hkw, Complex.zero_im] at him_eq
    rw [hkw, Complex.zero_re] at hre_eq
    have him0 : r * (W 0 + W 1 - W 2).im + (W 0 * W 1).im = 0 := by
      rw [Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im (r : ℂ),
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_eq
      exact him_eq
    have hre0 : r ^ 2 + r * (W 0 + W 1 - W 2).re + (W 0 * W 1).re = 0 := by
      rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re (r : ℂ),
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_eq
      exact hre_eq
    rcases hq with hpi | hres
    · nlinarith [mul_pos hr hs]
    · set sr := (W 0 + W 1 - W 2).re
      set si := (W 0 + W 1 - W 2).im
      set pr := (W 0 * W 1).re
      set pi := (W 0 * W 1).im
      have hpi_eq : pi = -r * si := by linarith only [him0]
      have hres0 : s62Q4Res W = 0 := by
        change pi ^ 2 - pi * sr * si + pr * si ^ 2 = 0
        rw [hpi_eq]
        have hre0' : r ^ 2 + r * sr + pr = 0 := hre0
        linear_combination si ^ 2 * hre0'
      linarith only [hres, hres0]

private lemma s62_anchorNeg_mem_invariantExtendedTube3 :
    s62Vec3 (-1 - Complex.I) (-1 - Complex.I) (-4 - 4 * Complex.I) ∈ invariantExtendedTube3 := by
  let w : ℂ := -1 - Complex.I
  have hw_cut : w ∉ nonnegRealRay := by rintro ⟨hm, _⟩; simp [w] at hm
  let ζ : ℂ := cutSqrt w
  have hζ_im : 0 < -ζ.im := cutSqrt_neg_im_pos hw_cut
  have hζ_sq : ζ ^ 2 = w := cutSqrt_sq hw_cut
  refine invariantTube11D3_subset_invariantExtendedTube3 ⟨ζ, ζ, ζ, ζ, hζ_im, hζ_im, hζ_im, hζ_im,
    ?_, ?_, ?_⟩
  · simpa [s62Vec3, w, sq] using hζ_sq.symm
  · simpa [s62Vec3, w, sq] using hζ_sq.symm
  · have h4 : (ζ + ζ) * (ζ + ζ) = 4 * ζ ^ 2 := by ring
    rw [s62Vec3_2, h4, hζ_sq]
    dsimp [w]
    ring

private lemma s62_anchorPos_mem_invariantExtendedTube3 :
    s62Vec3 (1 - Complex.I) (1 - Complex.I) (4 - 4 * Complex.I) ∈ invariantExtendedTube3 := by
  let w : ℂ := 1 - Complex.I
  have hw_cut : w ∉ nonnegRealRay := by rintro ⟨hm, _⟩; simp [w] at hm
  let ζ : ℂ := cutSqrt w
  have hζ_im : 0 < -ζ.im := cutSqrt_neg_im_pos hw_cut
  have hζ_sq : ζ ^ 2 = w := cutSqrt_sq hw_cut
  refine invariantTube11D3_subset_invariantExtendedTube3 ⟨ζ, ζ, ζ, ζ, hζ_im, hζ_im, hζ_im, hζ_im,
    ?_, ?_, ?_⟩
  · simpa [s62Vec3, w, sq] using hζ_sq.symm
  · simpa [s62Vec3, w, sq] using hζ_sq.symm
  · have h4 : (ζ + ζ) * (ζ + ζ) = 4 * ζ ^ 2 := by ring
    rw [s62Vec3_2, h4, hζ_sq]
    dsimp [w]
    ring

private lemma s62_extTube_of_path {A B : Fin 3 → ℂ} (γ : ℝ → Fin 3 → ℂ)
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (h0 : γ 0 = A) (h1 : γ 1 = B)
    (halg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ invariantAlgSet3)
    (hB : B ∈ invariantExtendedTube3) :
    A ∈ invariantExtendedTube3 := by
  rw [invariantExtendedTube3_eq_connectedComponentIn] at hB ⊢
  have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hcont
  have hsub_alg : γ '' Set.Icc (0 : ℝ) 1 ⊆ invariantAlgSet3 := by
    rintro _ ⟨t, ht, rfl⟩
    exact halg t ht
  have hmem_B : B ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hcc_eq := connectedComponentIn_eq hB
  rw [hcc_eq]
  exact hpre.subset_connectedComponentIn hmem_B hsub_alg ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩

private lemma s62_q4_linear_S_continuous (w0 w1 s0 s1 : ℂ) :
    Continuous (fun t : ℝ =>
      s62Vec3 w0 w1 (w0 + w1 - ((1 - (t : ℂ)) * s0 + (t : ℂ) * s1))) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.sub (((continuous_const.sub Complex.continuous_ofReal).mul
      continuous_const).add (Complex.continuous_ofReal.mul continuous_const))

private lemma s62_q4_affine_continuous (re0 re1 im0 im1 : ℝ → ℝ) (s0 s1 : ℝ → ℂ)
    (hre0 : Continuous re0) (hre1 : Continuous re1) (him0 : Continuous im0)
    (him1 : Continuous im1) (hs : Continuous s0) (hs1 : Continuous s1) :
    Continuous (fun t : ℝ =>
      let w0 : ℂ := (re0 t : ℂ) + (im0 t : ℂ) * Complex.I
      let w1 : ℂ := (re1 t : ℂ) + (im1 t : ℂ) * Complex.I
      s62Vec3 w0 w1 (w0 + w1 - (s0 t + s1 t))) := by
  refine continuous_pi fun k => ?_
  have hw0 : Continuous (fun t => (re0 t : ℂ) + (im0 t : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hre0).add
      ((Complex.continuous_ofReal.comp him0).mul continuous_const)
  have hw1 : Continuous (fun t => (re1 t : ℂ) + (im1 t : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hre1).add
      ((Complex.continuous_ofReal.comp him1).mul continuous_const)
  fin_cases k
  · exact hw0
  · exact hw1
  · exact (hw0.add hw1).sub (hs.add hs1)

private lemma s62_q4_case1_ext {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (hs : 0 < (W 0 + W 1 - W 2).im)
    (hq : 0 < (W 0 * W 1).im ∨ s62Q4Res W < 0) (hpi : 0 ≤ (W 0 * W 1).im) :
    W ∈ invariantExtendedTube3 := by
  let b0 : ℝ := -(W 0).im
  let b1 : ℝ := -(W 1).im
  have hb0 : 0 < b0 := neg_pos.mpr h0
  have hb1 : 0 < b1 := neg_pos.mpr h1
  let A : Fin 3 → ℂ := s62Vec3 ((-b0 : ℂ) - b0 * Complex.I) ((-b1 : ℂ) - b1 * Complex.I)
    (((-b0 : ℂ) - b0 * Complex.I) + ((-b1 : ℂ) - b1 * Complex.I) - (2 + 2 * Complex.I))
  let γ1 : ℝ → Fin 3 → ℂ := fun t =>
    let w0 : ℂ := (((1 - t) * (W 0).re + t * (-b0) : ℝ) : ℂ) + ((-b0 : ℝ) : ℂ) * Complex.I
    let w1 : ℂ := (((1 - t) * (W 1).re + t * (-b1) : ℝ) : ℂ) + ((-b1 : ℝ) : ℂ) * Complex.I
    s62Vec3 w0 w1 (w0 + w1 - (((1 - t : ℝ) : ℂ) * (W 0 + W 1 - W 2) +
      (t : ℂ) * (2 + 2 * Complex.I)))
  let γ2 : ℝ → Fin 3 → ℂ := fun t =>
    let r0 : ℝ := (1 - t) * b0 + t
    let r1 : ℝ := (1 - t) * b1 + t
    let w0 : ℂ := ((-r0 : ℝ) : ℂ) + ((-r0 : ℝ) : ℂ) * Complex.I
    let w1 : ℂ := ((-r1 : ℝ) : ℂ) + ((-r1 : ℝ) : ℂ) * Complex.I
    s62Vec3 w0 w1 (w0 + w1 - (2 + 2 * Complex.I + (0 : ℂ)))
  have hA_ext : A ∈ invariantExtendedTube3 := by
    refine s62_extTube_of_path γ2 ?_ ?_ ?_ ?_ s62_anchorNeg_mem_invariantExtendedTube3
    · exact (s62_q4_affine_continuous (fun t => -((1 - t) * b0 + t))
        (fun t => -((1 - t) * b1 + t)) (fun t => -((1 - t) * b0 + t))
        (fun t => -((1 - t) * b1 + t)) (fun _ => 2 + 2 * Complex.I) (fun _ => 0)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        continuous_const continuous_const).continuousOn
    · ext k; fin_cases k <;> apply Complex.ext <;> simp [γ2, A]
    · ext k; fin_cases k <;> apply Complex.ext <;> simp [γ2, s62Vec3] <;> ring
    · intro t ht
      have h0im : (γ2 t 0).im = -((1 - t) * b0 + t) := by
        dsimp [γ2, s62Vec3]; simp
      have h1im : (γ2 t 1).im = -((1 - t) * b1 + t) := by
        dsimp [γ2, s62Vec3]; simp
      have hsim : (γ2 t 0 + γ2 t 1 - γ2 t 2).im = 2 := by
        have heq : γ2 t 0 + γ2 t 1 - γ2 t 2 = 2 + 2 * Complex.I := by
          dsimp [γ2, s62Vec3]; ring
        rw [heq]; simp
      have hpim : (γ2 t 0 * γ2 t 1).im = 2 * ((1 - t) * b0 + t) * ((1 - t) * b1 + t) := by
        dsimp [γ2, s62Vec3]; simp [Complex.mul_im]; ring
      have ht0' : 0 ≤ t := ht.1
      have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hm0 : 0 < min b0 1 := lt_min hb0 zero_lt_one
      have hm1 : 0 < min b1 1 := lt_min hb1 zero_lt_one
      have hr0_pos : 0 < (1 - t) * b0 + t := by
        nlinarith [ht0', ht1', min_le_left b0 1, min_le_right b0 1, hm0]
      have hr1_pos : 0 < (1 - t) * b1 + t := by
        nlinarith [ht0', ht1', min_le_left b1 1, min_le_right b1 1, hm1]
      refine s62_mem_invariantAlgSet3_of_q4 (by rw [h0im]; linarith only [hr0_pos])
        (by rw [h1im]; linarith only [hr1_pos]) (by rw [hsim]; norm_num)
        (Or.inl (by rw [hpim]; nlinarith only [hr0_pos, hr1_pos]))
  refine s62_extTube_of_path γ1 ?_ ?_ ?_ ?_ hA_ext
  · exact (s62_q4_affine_continuous (fun t => (1 - t) * (W 0).re + t * (-b0))
      (fun t => (1 - t) * (W 1).re + t * (-b1)) (fun _ => -b0) (fun _ => -b1)
      (fun t => ((1 - t : ℝ) : ℂ) * (W 0 + W 1 - W 2))
      (fun t => (t : ℂ) * (2 + 2 * Complex.I))
      (by fun_prop) (by fun_prop) continuous_const continuous_const
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γ1, b0, b1]
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γ1, A]
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hW0 : γ1 0 = W := by
        ext k; fin_cases k <;> apply Complex.ext <;> simp [γ1, b0, b1]
      rw [hW0]
      exact s62_mem_invariantAlgSet3_of_q4 h0 h1 hs hq
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h0im : (γ1 t 0).im = -b0 := by dsimp [γ1, s62Vec3]; simp
      have h1im : (γ1 t 1).im = -b1 := by dsimp [γ1, s62Vec3]; simp
      have hsim : (γ1 t 0 + γ1 t 1 - γ1 t 2).im = (1 - t) * (W 0 + W 1 - W 2).im + 2 * t := by
        have hs' : γ1 t 0 + γ1 t 1 - γ1 t 2 =
            ((1 - t : ℝ) : ℂ) * (W 0 + W 1 - W 2) + (t : ℂ) * (2 + 2 * Complex.I) := by
          dsimp [γ1, s62Vec3]; ring
        rw [hs']
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hpim : (γ1 t 0 * γ1 t 1).im = (1 - t) * (W 0 * W 1).im + 2 * t * b0 * b1 := by
        dsimp [γ1, s62Vec3, b0, b1]
        simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      refine s62_mem_invariantAlgSet3_of_q4 (by rw [h0im]; linarith only [hb0])
        (by rw [h1im]; linarith only [hb1])
        (by rw [hsim]; nlinarith [ht.1, ht1', hs, ht_pos])
        (Or.inl (by rw [hpim]; nlinarith [ht.1, ht1', hpi, mul_pos (mul_pos ht_pos hb0) hb1]))

private lemma s62_q4_case2_segD {Sre : ℝ} (hSre : Sre ≤ -2) :
    s62Vec3 (1 - Complex.I) (1 - Complex.I)
      ((1 - Complex.I) + (1 - Complex.I) - ((Sre : ℂ) + 2 * Complex.I)) ∈
      invariantExtendedTube3 := by
  let γ := fun t : ℝ =>
    s62Vec3 (1 - Complex.I) (1 - Complex.I)
      ((1 - Complex.I) + (1 - Complex.I) -
        ((1 - (t : ℂ)) * ((Sre : ℂ) + 2 * Complex.I) + (t : ℂ) * (-2 + 2 * Complex.I)))
  refine s62_extTube_of_path γ (s62_q4_linear_S_continuous _ _ _ _).continuousOn ?_ ?_ ?_
    s62_anchorPos_mem_invariantExtendedTube3
  · simp [γ]
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γ, s62Vec3] <;> ring
  · intro t ht
    have hSre_t : (γ t 0 + γ t 1 - γ t 2).re = (1 - t) * Sre + t * (-2) := by
      have hring : γ t 0 + γ t 1 - γ t 2 =
          (1 - (t : ℂ)) * ((Sre : ℂ) + 2 * Complex.I) + (t : ℂ) * (-2 + 2 * Complex.I) := by
        dsimp [γ, s62Vec3]; ring
      rw [hring]
      simp
    have hSim_t : (γ t 0 + γ t 1 - γ t 2).im = 2 := by
      have hring : γ t 0 + γ t 1 - γ t 2 =
          (1 - (t : ℂ)) * ((Sre : ℂ) + 2 * Complex.I) + (t : ℂ) * (-2 + 2 * Complex.I) := by
        dsimp [γ, s62Vec3]; ring
      rw [hring]
      simp
      ring
    have hPre : (γ t 0 * γ t 1).re = 0 := by
      dsimp [γ, s62Vec3]; simp [Complex.mul_re]
    have hPim : (γ t 0 * γ t 1).im = -2 := by
      dsimp [γ, s62Vec3]; simp [Complex.mul_im]; ring
    refine s62_mem_invariantAlgSet3_of_q4 (by simp [γ]) (by simp [γ])
      (by rw [hSim_t]; norm_num) (Or.inr ?_)
    change (γ t 0 * γ t 1).im ^ 2 -
        (γ t 0 * γ t 1).im * (γ t 0 + γ t 1 - γ t 2).re * (γ t 0 + γ t 1 - γ t 2).im +
      (γ t 0 * γ t 1).re * (γ t 0 + γ t 1 - γ t 2).im ^ 2 < 0
    rw [hSre_t, hSim_t, hPre, hPim]
    nlinarith [ht.1, sub_nonneg.mpr ht.2, hSre]

private lemma s62_q4_case2_segC {b0 b1 Sim0 Sre : ℝ} (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hSim0 : 0 < Sim0) (hSre : Sre ≤ -2)
    (hSre_bd : (2 * (max b0 1 * max b1 1) ^ 2 + 1) /
      (min b0 1 * min b1 1 * min Sim0 2) ≤ -Sre) :
    s62Vec3 ((b0 : ℂ) - b0 * Complex.I) ((b1 : ℂ) - b1 * Complex.I)
      (((b0 : ℂ) - b0 * Complex.I) + ((b1 : ℂ) - b1 * Complex.I) -
        ((Sre : ℂ) + (Sim0 : ℂ) * Complex.I)) ∈ invariantExtendedTube3 := by
  let bmin0 : ℝ := min b0 1
  let bmin1 : ℝ := min b1 1
  let bmax : ℝ := max b0 1 * max b1 1
  let smin : ℝ := min Sim0 2
  have hbm0 : 0 < bmin0 := lt_min hb0 zero_lt_one
  have hbm1 : 0 < bmin1 := lt_min hb1 zero_lt_one
  have hsm : 0 < smin := lt_min hSim0 zero_lt_two
  let γC : ℝ → Fin 3 → ℂ := fun t =>
    let r0 : ℝ := (1 - t) * b0 + t
    let r1 : ℝ := (1 - t) * b1 + t
    let sim : ℝ := (1 - t) * Sim0 + 2 * t
    let w0 : ℂ := (r0 : ℂ) + ((-r0 : ℝ) : ℂ) * Complex.I
    let w1 : ℂ := (r1 : ℂ) + ((-r1 : ℝ) : ℂ) * Complex.I
    s62Vec3 w0 w1 (w0 + w1 - ((Sre : ℂ) + (sim : ℂ) * Complex.I))
  refine s62_extTube_of_path γC ?_ ?_ ?_ ?_ (s62_q4_case2_segD hSre)
  · exact (s62_q4_affine_continuous (fun t => (1 - t) * b0 + t) (fun t => (1 - t) * b1 + t)
      (fun t => -((1 - t) * b0 + t)) (fun t => -((1 - t) * b1 + t))
      (fun _ => (Sre : ℂ)) (fun t => (((1 - t) * Sim0 + 2 * t : ℝ) : ℂ) * Complex.I)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).continuousOn
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γC, s62Vec3]
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γC, s62Vec3]
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hr0 : bmin0 ≤ (1 - t) * b0 + t := by
      nlinarith [ht0, ht1, min_le_left b0 1, min_le_right b0 1]
    have hr1 : bmin1 ≤ (1 - t) * b1 + t := by
      nlinarith [ht0, ht1, min_le_left b1 1, min_le_right b1 1]
    have hr0_ub : (1 - t) * b0 + t ≤ max b0 1 := by
      nlinarith [ht0, ht1, le_max_left b0 1, le_max_right b0 1]
    have hr1_ub : (1 - t) * b1 + t ≤ max b1 1 := by
      nlinarith [ht0, ht1, le_max_left b1 1, le_max_right b1 1]
    have hsim_lb : smin ≤ (1 - t) * Sim0 + 2 * t := by
      nlinarith [ht0, ht1, min_le_left Sim0 2, min_le_right Sim0 2]
    have him0 : (γC t 0).im = -((1 - t) * b0 + t) := by dsimp [γC, s62Vec3]; simp
    have him1 : (γC t 1).im = -((1 - t) * b1 + t) := by dsimp [γC, s62Vec3]; simp
    have hre_s : (γC t 0 + γC t 1 - γC t 2).re = Sre := by
      have hring : γC t 0 + γC t 1 - γC t 2 = (Sre : ℂ) +
          (((1 - t) * Sim0 + 2 * t : ℝ) : ℂ) * Complex.I := by
        dsimp [γC, s62Vec3]; ring
      rw [hring]; simp
    have him_s : (γC t 0 + γC t 1 - γC t 2).im = (1 - t) * Sim0 + 2 * t := by
      have hring : γC t 0 + γC t 1 - γC t 2 = (Sre : ℂ) +
          (((1 - t) * Sim0 + 2 * t : ℝ) : ℂ) * Complex.I := by
        dsimp [γC, s62Vec3]; ring
      rw [hring]; simp
    have hpre : (γC t 0 * γC t 1).re = 0 := by
      dsimp [γC, s62Vec3]; simp [Complex.mul_re]; ring
    have hpim : (γC t 0 * γC t 1).im =
        -2 * ((1 - t) * b0 + t) * ((1 - t) * b1 + t) := by
      dsimp [γC, s62Vec3]; simp [Complex.mul_im]; ring
    refine s62_mem_invariantAlgSet3_of_q4 (by rw [him0]; linarith only [hbm0, hr0])
      (by rw [him1]; linarith only [hbm1, hr1]) (by rw [him_s]; linarith only [hsm, hsim_lb])
      (Or.inr ?_)
    have hr0_nn : 0 ≤ (1 - t) * b0 + t := by linarith only [hbm0, hr0]
    have hr1_nn : 0 ≤ (1 - t) * b1 + t := by linarith only [hbm1, hr1]
    have hr_prod_ub : ((1 - t) * b0 + t) * ((1 - t) * b1 + t) ≤ bmax :=
      mul_le_mul hr0_ub hr1_ub hr1_nn (by positivity)
    have hr_prod_lb : bmin0 * bmin1 ≤ ((1 - t) * b0 + t) * ((1 - t) * b1 + t) :=
      mul_le_mul hr0 hr1 hbm1.le hr0_nn
    have h_inv_clear : 2 * bmax ^ 2 + 1 ≤ (-Sre) * (bmin0 * bmin1 * smin) :=
      (div_le_iff₀ (mul_pos (mul_pos hbm0 hbm1) hsm)).mp hSre_bd
    have h_term : bmin0 * bmin1 * smin ≤
        ((1 - t) * b0 + t) * ((1 - t) * b1 + t) * ((1 - t) * Sim0 + 2 * t) :=
      mul_le_mul hr_prod_lb hsim_lb hsm.le (mul_nonneg hr0_nn hr1_nn)
    have h_sq_ub : (((1 - t) * b0 + t) * ((1 - t) * b1 + t)) ^ 2 ≤ bmax ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0_nn hr1_nn) hr_prod_ub 2
    have hneg_sre : 0 ≤ -Sre := by linarith only [hSre]
    change (γC t 0 * γC t 1).im ^ 2 -
        (γC t 0 * γC t 1).im * (γC t 0 + γC t 1 - γC t 2).re * (γC t 0 + γC t 1 - γC t 2).im +
      (γC t 0 * γC t 1).re * (γC t 0 + γC t 1 - γC t 2).im ^ 2 < 0
    rw [hre_s, him_s, hpre, hpim]
    nlinarith [h_inv_clear, h_sq_ub, mul_le_mul_of_nonneg_left h_term hneg_sre]

private lemma s62_q4_case2_segB {W : Fin 3 → ℂ} {b0 b1 Sre Sim δ CP : ℝ}
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hb0_eq : (W 0).im = -b0) (hb1_eq : (W 1).im = -b1)
    (hSim0 : 0 < Sim) (hδ_pos : 0 < δ) (hδ1 : δ ≤ -(W 0 * W 1).im)
    (hδ2 : δ ≤ 2 * b0 * b1)
    (hCP : CP = (|(W 0).re| + b0 + |(W 1).re| + b1 + 1) ^ 2)
    (hSre_bd : (CP ^ 2 + CP * Sim ^ 2 + 1) / (δ * Sim) ≤ -Sre)
    (hC0 : s62Vec3 ((b0 : ℂ) - (b0 : ℂ) * Complex.I) ((b1 : ℂ) - (b1 : ℂ) * Complex.I)
        (((b0 : ℂ) - (b0 : ℂ) * Complex.I) + ((b1 : ℂ) - (b1 : ℂ) * Complex.I) -
          ((Sre : ℂ) + (Sim : ℂ) * Complex.I)) ∈ invariantExtendedTube3) :
    s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((Sre : ℂ) + (Sim : ℂ) * Complex.I)) ∈
      invariantExtendedTube3 := by
  let S1 : ℂ := (Sre : ℂ) + (Sim : ℂ) * Complex.I
  let γB : ℝ → Fin 3 → ℂ := fun t =>
    let w0 : ℂ := (((1 - t) * (W 0).re + t * b0 : ℝ) : ℂ) + ((-b0 : ℝ) : ℂ) * Complex.I
    let w1 : ℂ := (((1 - t) * (W 1).re + t * b1 : ℝ) : ℂ) + ((-b1 : ℝ) : ℂ) * Complex.I
    s62Vec3 w0 w1 (w0 + w1 - (S1 + (0 : ℂ)))
  refine s62_extTube_of_path γB ?_ ?_ ?_ ?_ hC0
  · exact (s62_q4_affine_continuous (fun t => (1 - t) * (W 0).re + t * b0)
      (fun t => (1 - t) * (W 1).re + t * b1) (fun _ => -b0) (fun _ => -b1)
      (fun _ => S1) (fun _ => 0) (by fun_prop) (by fun_prop)
      continuous_const continuous_const continuous_const continuous_const).continuousOn
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γB, s62Vec3, hb0_eq, hb1_eq, S1]
  · ext k; fin_cases k <;> apply Complex.ext <;> simp [γB, s62Vec3, S1]
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have him0' : (γB t 0).im = -b0 := by dsimp [γB, s62Vec3]; simp
    have him1' : (γB t 1).im = -b1 := by dsimp [γB, s62Vec3]; simp
    have hre_s : (γB t 0 + γB t 1 - γB t 2).re = Sre := by
      have hring : γB t 0 + γB t 1 - γB t 2 = S1 := by dsimp [γB, s62Vec3]; ring
      rw [hring]; simp [S1]
    have him_s : (γB t 0 + γB t 1 - γB t 2).im = Sim := by
      have hring : γB t 0 + γB t 1 - γB t 2 = S1 := by dsimp [γB, s62Vec3]; ring
      rw [hring]; simp [S1]
    refine s62_mem_invariantAlgSet3_of_q4 (by rw [him0']; linarith only [hb0])
      (by rw [him1']; linarith only [hb1]) (by rw [him_s]; exact hSim0) (Or.inr ?_)
    have hpim_eq : (γB t 0 * γB t 1).im =
        (1 - t) * (W 0 * W 1).im - t * (2 * b0 * b1) := by
      dsimp [γB, s62Vec3]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hb0_eq, hb1_eq]
      ring
    have h_neg_pim : δ ≤ -(γB t 0 * γB t 1).im := by
      rw [hpim_eq]
      nlinarith [ht0, ht1, hδ1, hδ2]
    have ha0 : |(γB t 0).re| ≤ |(W 0).re| + b0 := by
      have hre0 : (γB t 0).re = (1 - t) * (W 0).re + t * b0 := by dsimp [γB, s62Vec3]; simp
      rw [hre0]
      exact abs_le.mpr
        ⟨by nlinarith [ht0, ht1, neg_le_abs (W 0).re, abs_nonneg (W 0).re, hb0],
          by nlinarith [ht0, ht1, le_abs_self (W 0).re, abs_nonneg (W 0).re, hb0]⟩
    have ha1 : |(γB t 1).re| ≤ |(W 1).re| + b1 := by
      have hre1 : (γB t 1).re = (1 - t) * (W 1).re + t * b1 := by dsimp [γB, s62Vec3]; simp
      rw [hre1]
      exact abs_le.mpr
        ⟨by nlinarith [ht0, ht1, neg_le_abs (W 1).re, abs_nonneg (W 1).re, hb1],
          by nlinarith [ht0, ht1, le_abs_self (W 1).re, abs_nonneg (W 1).re, hb1]⟩
    have hpre_ub : (γB t 0 * γB t 1).re ≤ CP := by
      rw [Complex.mul_re, him0', him1']
      have h_prod : (γB t 0).re * (γB t 1).re ≤ |(γB t 0).re| * |(γB t 1).re| :=
        le_trans (le_abs_self _) (by rw [abs_mul])
      have h_ab : |(γB t 0).re| * |(γB t 1).re| ≤
          (|(W 0).re| + b0) * (|(W 1).re| + b1) :=
        mul_le_mul ha0 ha1 (abs_nonneg _) (by positivity)
      set x0 := |(W 0).re|
      set x1 := |(W 1).re|
      have hx0 : 0 ≤ x0 := abs_nonneg _
      have hx1 : 0 ≤ x1 := abs_nonneg _
      rw [hCP]
      nlinarith only [h_prod, h_ab, hx0, hx1, hb0, hb1]
    have hpim_sq : (γB t 0 * γB t 1).im ^ 2 ≤ CP ^ 2 := by
      have h_abs : |(γB t 0 * γB t 1).im| ≤ CP := by
        rw [Complex.mul_im, him0', him1']
        have h1' : |(γB t 0).re * (-b1) + (-b0) * (γB t 1).re| ≤
            |(γB t 0).re| * b1 + b0 * |(γB t 1).re| := by
          calc |(γB t 0).re * (-b1) + (-b0) * (γB t 1).re|
              ≤ |(γB t 0).re * (-b1)| + |(-b0) * (γB t 1).re| := abs_add_le _ _
            _ = |(γB t 0).re| * b1 + b0 * |(γB t 1).re| := by
                rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos hb1, abs_of_pos hb0]
        have h2' : |(γB t 0).re| * b1 + b0 * |(γB t 1).re| ≤
            (|(W 0).re| + b0) * b1 + b0 * (|(W 1).re| + b1) :=
          add_le_add (mul_le_mul_of_nonneg_right ha0 hb1.le)
            (mul_le_mul_of_nonneg_left ha1 hb0.le)
        set x0 := |(W 0).re|
        set x1 := |(W 1).re|
        have hx0 : 0 ≤ x0 := abs_nonneg _
        have hx1 : 0 ≤ x1 := abs_nonneg _
        rw [hCP]
        nlinarith only [h1', h2', hx0, hx1, hb0, hb1]
      have hCP_nn : 0 ≤ CP := by rw [hCP]; positivity
      exact sq_le_sq' (by linarith only [(abs_le.mp h_abs).1, hCP_nn]) (abs_le.mp h_abs).2
    have h_inv : CP ^ 2 + CP * Sim ^ 2 + 1 ≤ (-Sre) * (δ * Sim) :=
      (div_le_iff₀ (mul_pos hδ_pos hSim0)).mp hSre_bd
    have hCP_nn : 0 ≤ CP := by rw [hCP]; positivity
    have hS1_pos_neg : 0 ≤ -Sre := by
      have h_rhs : 0 ≤ (CP ^ 2 + CP * Sim ^ 2 + 1) / (δ * Sim) := by positivity
      linarith only [hSre_bd, h_rhs]
    have hmid : δ * Sim ≤ (-(γB t 0 * γB t 1).im) * Sim :=
      mul_le_mul_of_nonneg_right h_neg_pim hSim0.le
    have hmid2 : (-Sre) * (δ * Sim) ≤ (-Sre) * ((-(γB t 0 * γB t 1).im) * Sim) :=
      mul_le_mul_of_nonneg_left hmid hS1_pos_neg
    set pi := (γB t 0 * γB t 1).im
    set pr := (γB t 0 * γB t 1).re
    have hpim_sq' : pi ^ 2 ≤ CP ^ 2 := hpim_sq
    have hpre_ub' : pr ≤ CP := hpre_ub
    have hmid2' : (-Sre) * (δ * Sim) ≤ (-Sre) * ((-pi) * Sim) := hmid2
    change pi ^ 2 - pi * (γB t 0 + γB t 1 - γB t 2).re * (γB t 0 + γB t 1 - γB t 2).im +
      pr * (γB t 0 + γB t 1 - γB t 2).im ^ 2 < 0
    rw [hre_s, him_s]
    nlinarith only [hpim_sq', hpre_ub', h_inv, hmid2', hSim0]

lemma s62_mem_invariantExtendedTube3_of_q4_alg {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (hs : 0 < (W 0 + W 1 - W 2).im)
    (hq : 0 < (W 0 * W 1).im ∨ s62Q4Res W < 0) :
    W ∈ invariantExtendedTube3 := by
  by_cases hpi : 0 ≤ (W 0 * W 1).im
  · exact s62_q4_case1_ext h0 h1 hs hq hpi
  · push Not at hpi
    have hres : s62Q4Res W < 0 := hq.elim (fun h => absurd h hpi.not_gt) id
    let b0 : ℝ := -(W 0).im
    let b1 : ℝ := -(W 1).im
    have hb0 : 0 < b0 := neg_pos.mpr h0
    have hb1 : 0 < b1 := neg_pos.mpr h1
    have hb0_eq : (W 0).im = -b0 := by dsimp [b0]; ring
    have hb1_eq : (W 1).im = -b1 := by dsimp [b1]; ring
    let S0 : ℂ := W 0 + W 1 - W 2
    have hSim0 : 0 < S0.im := hs
    let δ : ℝ := min (-(W 0 * W 1).im) (2 * b0 * b1)
    have hδ : 0 < δ := lt_min (neg_pos.mpr hpi) (by nlinarith only [hb0, hb1])
    let CP : ℝ := (|(W 0).re| + b0 + |(W 1).re| + b1 + 1) ^ 2
    let bmin0 : ℝ := min b0 1
    let bmin1 : ℝ := min b1 1
    let bmax : ℝ := max b0 1 * max b1 1
    let smin : ℝ := min S0.im 2
    have hbm0 : 0 < bmin0 := lt_min hb0 zero_lt_one
    have hbm1 : 0 < bmin1 := lt_min hb1 zero_lt_one
    have hsm : 0 < smin := lt_min hSim0 zero_lt_two
    let M : ℝ := |S0.re| + (CP ^ 2 + CP * S0.im ^ 2 + 1) / (δ * S0.im) +
      (2 * bmax ^ 2 + 1) / (bmin0 * bmin1 * smin) + 4
    have hM_pos : 0 < M := by positivity
    let S1 : ℂ := (S0.re - M : ℝ) + S0.im * Complex.I
    have hS1_re : S1.re = S0.re - M := by simp [S1]
    have hS1_le : S1.re ≤ -2 := by
      rw [hS1_re]
      have h1_nn : 0 ≤ (CP ^ 2 + CP * S0.im ^ 2 + 1) / (δ * S0.im) := by positivity
      have h2_nn : 0 ≤ (2 * bmax ^ 2 + 1) / (bmin0 * bmin1 * smin) := by positivity
      linarith [le_abs_self S0.re]
    have hS1_bdC : (2 * bmax ^ 2 + 1) / (bmin0 * bmin1 * smin) ≤ -S1.re := by
      rw [hS1_re]
      have h1_nn : 0 ≤ (CP ^ 2 + CP * S0.im ^ 2 + 1) / (δ * S0.im) := by positivity
      linarith [le_abs_self S0.re]
    have hS1_bdB : (CP ^ 2 + CP * S0.im ^ 2 + 1) / (δ * S0.im) ≤ -S1.re := by
      rw [hS1_re]
      have h2_nn : 0 ≤ (2 * bmax ^ 2 + 1) / (bmin0 * bmin1 * smin) := by positivity
      linarith [le_abs_self S0.re]
    have hC0_ext := s62_q4_case2_segC hb0 hb1 hSim0 hS1_le hS1_bdC
    have hB0_ext := s62_q4_case2_segB hb0 hb1 hb0_eq hb1_eq hSim0 hδ (min_le_left _ _)
      (min_le_right _ _) rfl hS1_bdB hC0_ext
    refine s62_extTube_of_path (fun t => s62Vec3 (W 0) (W 1)
        (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)))
      (s62_q4_linear_S_continuous _ _ _ _).continuousOn ?_ ?_ ?_ hB0_ext
    · ext k; fin_cases k <;> simp [S0]
    · ext k; fin_cases k <;> simp [S1]
    · intro t ht
      have hring : ∀ t : ℝ, W 0 + W 1 - (W 0 + W 1 -
          ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) = (1 - (t : ℂ)) * S0 + (t : ℂ) * S1 := by
        intro t; ring
      have hSre_t : (s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) 0 +
          s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) 1 -
          s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) 2).re =
          S0.re - t * M := by
        rw [s62Vec3_0, s62Vec3_1, s62Vec3_2, hring t]
        have hS1_eq : (1 - (t : ℂ)) * S0 + (t : ℂ) * S1 = S0 - (t : ℂ) * (M : ℂ) := by
          dsimp [S1]; apply Complex.ext <;> simp <;> ring
        rw [hS1_eq]
        simp [Complex.sub_re, Complex.mul_re]
      have hSim_t : (s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) 0 +
          s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) 1 -
          s62Vec3 (W 0) (W 1) (W 0 + W 1 - ((1 - (t : ℂ)) * S0 + (t : ℂ) * S1)) 2).im =
          S0.im := by
        rw [s62Vec3_0, s62Vec3_1, s62Vec3_2, hring t]
        have hS1_eq : (1 - (t : ℂ)) * S0 + (t : ℂ) * S1 = S0 - (t : ℂ) * (M : ℂ) := by
          dsimp [S1]; apply Complex.ext <;> simp <;> ring
        rw [hS1_eq]
        simp [Complex.sub_im, Complex.mul_im]
      refine s62_mem_invariantAlgSet3_of_q4 h0 h1 (by rw [hSim_t]; exact hSim0) (Or.inr ?_)
      change (s62Vec3 (W 0) (W 1) _ 0 * s62Vec3 (W 0) (W 1) _ 1).im ^ 2 -
          (s62Vec3 (W 0) (W 1) _ 0 * s62Vec3 (W 0) (W 1) _ 1).im *
            (s62Vec3 (W 0) (W 1) _ 0 + s62Vec3 (W 0) (W 1) _ 1 - s62Vec3 (W 0) (W 1) _ 2).re *
            (s62Vec3 (W 0) (W 1) _ 0 + s62Vec3 (W 0) (W 1) _ 1 - s62Vec3 (W 0) (W 1) _ 2).im +
          (s62Vec3 (W 0) (W 1) _ 0 * s62Vec3 (W 0) (W 1) _ 1).re *
            (s62Vec3 (W 0) (W 1) _ 0 + s62Vec3 (W 0) (W 1) _ 1 -
              s62Vec3 (W 0) (W 1) _ 2).im ^ 2 < 0
      rw [hSre_t, hSim_t, s62Vec3_0, s62Vec3_1]
      set si := S0.im
      set pi := (W 0 * W 1).im
      set pr := (W 0 * W 1).re
      have hres' : pi ^ 2 - pi * S0.re * si + pr * si ^ 2 < 0 := hres
      have hpi' : pi < 0 := hpi
      have hpt : pi * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpi'.le ht.1
      have hMs : 0 ≤ M * si := mul_nonneg hM_pos.le hSim0.le
      have h_shift : (pi * t) * (M * si) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpt hMs
      linarith only [hres', h_shift]

lemma s62_mem_invariantPermutedTube3_of_perm_q4_alg (π : Equiv.Perm (Fin 3))
    {W : Fin 3 → ℂ} (h0 : (permInv3 π W 0).im < 0) (h1 : (permInv3 π W 1).im < 0)
    (hs : 0 < (permInv3 π W 0 + permInv3 π W 1 - permInv3 π W 2).im)
    (hq : 0 < (permInv3 π W 0 * permInv3 π W 1).im ∨ s62Q4Res (permInv3 π W) < 0) :
    W ∈ invariantPermutedTube3 := by
  have het := s62_mem_invariantExtendedTube3_of_q4_alg h0 h1 hs hq
  have hperm : permInv3 π W ∈ invariantPermutedTube3 := by
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Set.mem_preimage]
    have h_one : permInv3 1 (permInv3 π W) = permInv3 π W := by
      ext k
      dsimp [permInv3]
      have h12 : (k + 2 + 1 + 2 : Fin 3) = k + 2 := by fin_cases k <;> decide
      rw [h12]
    rwa [h_one]
  have hback := invariantPermutedTube3_perm_invariant π⁻¹ hperm
  have hcyc : permInv3 π⁻¹ (permInv3 π W) = W := by
    ext k
    dsimp [permInv3]
    rw [s62_fin3_add12, π.apply_symm_apply, s62_fin3_add21]
  rwa [hcyc] at hback

lemma s62_cutArg_bounds_of_cos {w : ℂ} {R c xlo xhi : ℝ}
    (him : w.im < 0) (hnorm : ‖w‖ = R) (hR : 0 < R) (hre : (-w).re / R = c)
    (hxlo_pos : 0 < xlo) (hxlo_lt : xlo < xhi) (hxhi_lt : xhi < Real.pi)
    (hcos_hi : Real.cos xhi < c) (hcos_lo : c < Real.cos xlo) :
    xlo < cutArg w ∧ cutArg w < xhi := by
  have hca := s62_cutArg_pos_of_im_neg him
  have hcos_ca : Real.cos (cutArg w) = c := by
    have hre_mul := congrArg Complex.re (norm_mul_exp_cutArg w)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at hre_mul
    rw [hnorm] at hre_mul
    rw [← hre, ← hre_mul, mul_div_cancel_left₀ _ hR.ne']
  have hmem_ca : cutArg w ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hca.1.le, hca.2.le⟩
  have hmem_lo : xlo ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hxlo_pos.le, (lt_trans hxlo_lt hxhi_lt).le⟩
  have hmem_hi : xhi ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨(lt_trans hxlo_pos hxlo_lt).le, hxhi_lt.le⟩
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [← h_eq, hcos_ca] at hcos_lo
      exact lt_irrefl c hcos_lo
    · have hanti := Real.strictAntiOn_cos hmem_ca hmem_lo h_lt
      linarith only [hanti, hcos_ca, hcos_lo]
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [h_eq, hcos_ca] at hcos_hi
      exact lt_irrefl c hcos_hi
    · have hanti := Real.strictAntiOn_cos hmem_hi hmem_ca h_lt
      linarith only [hanti, hcos_ca, hcos_hi]

lemma s62_pi_gt_frac : (31415 / 10000 : ℝ) < Real.pi := by
  have h := Real.pi_gt_d4
  linarith only [h]

private lemma s62_pi_lt_frac : Real.pi < (31416 / 10000 : ℝ) := by
  have h := Real.pi_lt_d4
  linarith only [h]

private lemma s62_cos_Icc_bounds {x : ℝ} (hx0 : 8 / 5 ≤ x) (hx1 : x ≤ 5 / 2) :
    -(x - Real.pi / 2 - (x - Real.pi / 2) ^ 3 / 6 + (x - Real.pi / 2) ^ 5 / 100) ≤
        Real.cos x ∧
      Real.cos x ≤
        -(x - Real.pi / 2 - (x - Real.pi / 2) ^ 3 / 6 - (x - Real.pi / 2) ^ 5 / 100) := by
  let y := x - Real.pi / 2
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    linarith only [hx0, s62_pi_lt_frac]
  have hy_le1 : |y| ≤ 1 := by
    rw [abs_of_nonneg hy_nonneg]
    dsimp [y]
    linarith only [hx1, s62_pi_gt_frac]
  have hsb := Real.sin_bound hy_le1
  rw [abs_of_nonneg hy_nonneg, abs_le] at hsb
  have hcos : Real.cos x = -Real.sin y := by
    have hx_eq : x = y + Real.pi / 2 := by dsimp [y]; ring
    rw [hx_eq, Real.cos_add_pi_div_two]
  rw [hcos]
  dsimp [y] at hsb ⊢
  constructor <;> linarith only [hsb.1, hsb.2]

lemma s62_cutArg_three_sub_four_I :
    (2212 / 1000 : ℝ) < cutArg (3 - 4 * Complex.I) ∧
      cutArg (3 - 4 * Complex.I) < 2217 / 1000 := by
  let w : ℂ := 3 - 4 * Complex.I
  have hw_im : w.im < 0 := by simp [w]
  have hnorm : ‖w‖ = 5 := by
    have hsq : ‖w‖ ^ 2 = 5 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [w]; norm_num
    nlinarith [norm_nonneg w]
  have hre : (-w).re / 5 = -3 / 5 := by simp [w]
  have hb_lo := s62_cos_Icc_bounds (x := 2212 / 1000) (by norm_num) (by norm_num)
  have hb_hi := s62_cos_Icc_bounds (x := 2217 / 1000) (by norm_num) (by norm_num)
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := s62_pi_gt_frac
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := s62_pi_lt_frac
  have hy1_lo : (6412 / 10000 : ℝ) ≤ 2212 / 1000 - Real.pi / 2 := by linarith only [hpi_hi]
  have hy1_hi : 2212 / 1000 - Real.pi / 2 ≤ (6413 / 10000 : ℝ) := by linarith only [hpi_lo]
  have hpow3_1 : (6412 / 10000 : ℝ) ^ 3 ≤ (2212 / 1000 - Real.pi / 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hy1_lo 3
  have hpow5_1 : (2212 / 1000 - Real.pi / 2) ^ 5 ≤ (6413 / 10000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith only [hy1_lo]) hy1_hi 5
  have hnum_lo : (-3 / 5 : ℝ) <
      -((6413 / 10000 : ℝ) - (6412 / 10000 : ℝ) ^ 3 / 6 + (6413 / 10000 : ℝ) ^ 5 / 100) := by
    norm_num
  have hcos_lo : (-3 / 5 : ℝ) < Real.cos (2212 / 1000) := by
    linarith only [hb_lo.1, hy1_hi, hpow3_1, hpow5_1, hnum_lo]
  have hy2_lo : (6462 / 10000 : ℝ) ≤ 2217 / 1000 - Real.pi / 2 := by linarith only [hpi_hi]
  have hy2_hi : 2217 / 1000 - Real.pi / 2 ≤ (6463 / 10000 : ℝ) := by linarith only [hpi_lo]
  have hpow3_2 : (2217 / 1000 - Real.pi / 2) ^ 3 ≤ (6463 / 10000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [hy2_lo]) hy2_hi 3
  have hpow5_2 : (2217 / 1000 - Real.pi / 2) ^ 5 ≤ (6463 / 10000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith only [hy2_lo]) hy2_hi 5
  have hnum_hi :
      -((6462 / 10000 : ℝ) - (6463 / 10000 : ℝ) ^ 3 / 6 - (6463 / 10000 : ℝ) ^ 5 / 100) <
        (-3 / 5 : ℝ) := by
    norm_num
  have hcos_hi : Real.cos (2217 / 1000) < (-3 / 5 : ℝ) := by
    linarith only [hb_hi.2, hy2_lo, hpow3_2, hpow5_2, hnum_hi]
  exact s62_cutArg_bounds_of_cos hw_im hnorm (by norm_num) hre (by norm_num) (by norm_num)
    (by linarith only [hpi_lo]) hcos_hi hcos_lo

private lemma s62_cutArg_eq62 :
    (2101 / 1000 : ℝ) < cutArg (33 - 56 * Complex.I) ∧
      cutArg (33 - 56 * Complex.I) < 2106 / 1000 := by
  let w : ℂ := 33 - 56 * Complex.I
  have hw_im : w.im < 0 := by simp [w]
  have hnorm : ‖w‖ = 65 := by
    have hsq : ‖w‖ ^ 2 = 65 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [w]; norm_num
    nlinarith [norm_nonneg w]
  have hre : (-w).re / 65 = -33 / 65 := by simp [w]
  have hb_lo := s62_cos_Icc_bounds (x := 2101 / 1000) (by norm_num) (by norm_num)
  have hb_hi := s62_cos_Icc_bounds (x := 2106 / 1000) (by norm_num) (by norm_num)
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := s62_pi_gt_frac
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := s62_pi_lt_frac
  have hy1_lo : (5302 / 10000 : ℝ) ≤ 2101 / 1000 - Real.pi / 2 := by linarith only [hpi_hi]
  have hy1_hi : 2101 / 1000 - Real.pi / 2 ≤ (5303 / 10000 : ℝ) := by linarith only [hpi_lo]
  have hpow3_1 : (5302 / 10000 : ℝ) ^ 3 ≤ (2101 / 1000 - Real.pi / 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hy1_lo 3
  have hpow5_1 : (2101 / 1000 - Real.pi / 2) ^ 5 ≤ (5303 / 10000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith only [hy1_lo]) hy1_hi 5
  have hnum_lo : (-33 / 65 : ℝ) <
      -((5303 / 10000 : ℝ) - (5302 / 10000 : ℝ) ^ 3 / 6 + (5303 / 10000 : ℝ) ^ 5 / 100) := by
    norm_num
  have hcos_lo : (-33 / 65 : ℝ) < Real.cos (2101 / 1000) := by
    linarith only [hb_lo.1, hy1_hi, hpow3_1, hpow5_1, hnum_lo]
  have hy2_lo : (5352 / 10000 : ℝ) ≤ 2106 / 1000 - Real.pi / 2 := by linarith only [hpi_hi]
  have hy2_hi : 2106 / 1000 - Real.pi / 2 ≤ (5353 / 10000 : ℝ) := by linarith only [hpi_lo]
  have hpow3_2 : (2106 / 1000 - Real.pi / 2) ^ 3 ≤ (5353 / 10000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [hy2_lo]) hy2_hi 3
  have hpow5_2 : (2106 / 1000 - Real.pi / 2) ^ 5 ≤ (5353 / 10000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith only [hy2_lo]) hy2_hi 5
  have hnum_hi :
      -((5352 / 10000 : ℝ) - (5353 / 10000 : ℝ) ^ 3 / 6 - (5353 / 10000 : ℝ) ^ 5 / 100) <
        (-33 / 65 : ℝ) := by
    norm_num
  have hcos_hi : Real.cos (2106 / 1000) < (-33 / 65 : ℝ) := by
    linarith only [hb_hi.2, hy2_lo, hpow3_2, hpow5_2, hnum_hi]
  exact s62_cutArg_bounds_of_cos hw_im hnorm (by norm_num) hre (by norm_num) (by norm_num)
    (by linarith only [hpi_lo]) hcos_hi hcos_lo

def s62InCircleChart (ch : ℕ) (u : ℂ) : Prop :=
  u ∈ Metric.sphere (0 : ℂ) 1 ∧
    if ch = 0 then -4 / 5 ≤ u.re ∧ u.re ≤ 4 / 5 ∧ 3 / 5 ≤ u.im
    else if ch = 1 then -4 / 5 ≤ u.re ∧ u.re ≤ 4 / 5 ∧ u.im ≤ -3 / 5
    else if ch = 2 then -3 / 5 ≤ u.im ∧ u.im ≤ 3 / 5 ∧ 4 / 5 ≤ u.re
    else -3 / 5 ≤ u.im ∧ u.im ≤ 3 / 5 ∧ u.re ≤ -4 / 5

lemma s62_sphere_mem_charts {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    s62InCircleChart 0 u ∨ s62InCircleChart 1 u ∨
      s62InCircleChart 2 u ∨ s62InCircleChart 3 u := by
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hns := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply, hu, one_pow] at hns
    linarith [hns]
  by_cases hx : -4 / 5 ≤ u.re ∧ u.re ≤ 4 / 5
  · have hy2 : (3 / 5 : ℝ) ^ 2 ≤ u.im ^ 2 := by nlinarith [hu_sq, hx.1, hx.2]
    by_cases hy : 0 ≤ u.im
    · exact Or.inl ⟨hu, hx.1, hx.2, by nlinarith [hy2, hy]⟩
    · exact Or.inr (Or.inl ⟨hu, hx.1, hx.2, by nlinarith [hy2, hy]⟩)
  · have hy : -3 / 5 ≤ u.im ∧ u.im ≤ 3 / 5 := by
      have hx2 : (4 / 5 : ℝ) ^ 2 ≤ u.re ^ 2 := by
        rcases not_and_or.mp hx with hlt | hgt
        · nlinarith [not_le.mp hlt]
        · nlinarith [not_le.mp hgt]
      have hy2 : u.im ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by linarith only [hu_sq, hx2]
      exact ⟨by nlinarith [hy2], by nlinarith [hy2]⟩
    by_cases hxp : 0 ≤ u.re
    · have hx2 : (4 / 5 : ℝ) ^ 2 ≤ u.re ^ 2 := by nlinarith [hu_sq, hy.1, hy.2]
      exact Or.inr (Or.inr (Or.inl ⟨hu, hy.1, hy.2, by nlinarith [hx2, hxp]⟩))
    · have hx2 : (4 / 5 : ℝ) ^ 2 ≤ u.re ^ 2 := by nlinarith [hu_sq, hy.1, hy.2]
      exact Or.inr (Or.inr (Or.inr ⟨hu, hy.1, hy.2, by nlinarith [hx2, hxp]⟩))

lemma s62_circle_tangent_rem {a b ac bc da db : ℝ}
    (hsq : a ^ 2 + b ^ 2 = 1) (ha : |a - ac| ≤ da) (hb : |b - bc| ≤ db)
    (hbc_pos : 0 < bc) :
    |(b - bc) + (ac / bc) * (a - ac)| ≤
      (|1 - ac ^ 2 - bc ^ 2| + da ^ 2 + db ^ 2) / (2 * bc) := by
  have hid : 2 * bc * ((b - bc) + (ac / bc) * (a - ac)) =
      (1 - ac ^ 2 - bc ^ 2) - (a - ac) ^ 2 - (b - bc) ^ 2 := by
    have hmul : 2 * bc * (ac / bc * (a - ac)) = 2 * ac * (a - ac) := by
      field_simp [hbc_pos.ne']
    nlinarith only [hsq, hmul]
  have ha2 : (a - ac) ^ 2 ≤ da ^ 2 := by
    have h := abs_le.mp ha
    have hdn : 0 ≤ da := le_trans (abs_nonneg _) ha
    exact sq_le_sq' (by linarith only [h.1, hdn]) h.2
  have hb2 : (b - bc) ^ 2 ≤ db ^ 2 := by
    have h := abs_le.mp hb
    have hdn : 0 ≤ db := le_trans (abs_nonneg _) hb
    exact sq_le_sq' (by linarith only [h.1, hdn]) h.2
  have hnum : (2 * bc) * |(b - bc) + (ac / bc) * (a - ac)| ≤
      |1 - ac ^ 2 - bc ^ 2| + da ^ 2 + db ^ 2 := by
    rw [← abs_of_pos (mul_pos two_pos hbc_pos), ← abs_mul, hid]
    calc |(1 - ac ^ 2 - bc ^ 2) - (a - ac) ^ 2 - (b - bc) ^ 2|
        ≤ |(1 - ac ^ 2 - bc ^ 2) - (a - ac) ^ 2| + |(b - bc) ^ 2| := abs_sub _ _
      _ ≤ (|1 - ac ^ 2 - bc ^ 2| + |(a - ac) ^ 2|) + |(b - bc) ^ 2| := by
          gcongr; exact abs_sub _ _
      _ = |1 - ac ^ 2 - bc ^ 2| + (a - ac) ^ 2 + (b - bc) ^ 2 := by
          rw [abs_sq, abs_sq]
      _ ≤ |1 - ac ^ 2 - bc ^ 2| + da ^ 2 + db ^ 2 := by linarith only [ha2, hb2]
  exact (le_div_iff₀ (mul_pos two_pos hbc_pos)).mpr (by linarith only [hnum])

def s62Omega : ℂ := -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I

lemma s62Omega_norm_one : ‖s62Omega‖ = 1 := by
  have hsq : ‖s62Omega‖ ^ 2 = 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [s62Omega, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_self, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, zero_div, neg_zero, Complex.mul_im, mul_one, zero_add]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hs3]
  nlinarith [norm_nonneg s62Omega]

lemma s62Omega_sq :
    s62Omega ^ 2 = -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · dsimp [s62Omega]
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_self, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, zero_div, neg_zero, Complex.mul_im, mul_one]
    nlinarith only [hs3]
  · dsimp [s62Omega]
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.neg_re, Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.div_ofNat_im,
      Complex.neg_im, Complex.one_im, zero_div, neg_zero, mul_one]
    ring

lemma s62Omega_cube : s62Omega ^ 3 = 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [pow_succ, s62Omega_sq]
  apply Complex.ext
  · dsimp [s62Omega]
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.neg_re, Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_self, sub_zero, add_zero, Complex.sub_im, Complex.add_im,
      Complex.div_ofNat_im, Complex.neg_im, Complex.one_im, zero_div, neg_zero,
      Complex.mul_im, mul_one]
    nlinarith only [hs3]
  · dsimp [s62Omega]
    simp only [Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.neg_re, Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_self, sub_zero, add_zero, Complex.sub_im, Complex.add_im,
      Complex.div_ofNat_im, Complex.neg_im, Complex.one_im, zero_div, neg_zero,
      Complex.mul_re, mul_one]
    ring

lemma s62_one_third_circle_cover {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ m : Fin 3, (s62Omega ^ (m : ℕ) * u) ∈ Metric.sphere (0 : ℂ) 1 ∧
      0 ≤ (s62Omega ^ (m : ℕ) * u).im ∧ -1 / 2 ≤ (s62Omega ^ (m : ℕ) * u).re := by
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hns := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply, hu, one_pow] at hns
    linarith [hns]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_rot_norm : ∀ m : Fin 3, s62Omega ^ (m : ℕ) * u ∈ Metric.sphere (0 : ℂ) 1 := by
    intro m
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow, s62Omega_norm_one, one_pow,
      one_mul]
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact hu
  have h1_re : (s62Omega ^ 1 * u).re = -u.re / 2 - (Real.sqrt 3 / 2) * u.im := by
    dsimp [s62Omega]
    simp only [pow_one, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      sub_self, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, zero_div, neg_zero, Complex.mul_im, mul_one, zero_add]
    ring
  have h1_im : (s62Omega ^ 1 * u).im = (Real.sqrt 3 / 2) * u.re - u.im / 2 := by
    dsimp [s62Omega]
    simp only [pow_one, Complex.mul_im, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      sub_self, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, zero_div, neg_zero, Complex.mul_re, mul_one, zero_add]
    ring
  have h2_re : (s62Omega ^ 2 * u).re = -u.re / 2 + (Real.sqrt 3 / 2) * u.im := by
    rw [s62Omega_sq]
    simp only [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      sub_self, sub_zero, Complex.sub_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, zero_div, neg_zero, Complex.mul_im, mul_one]
    ring
  have h2_im : (s62Omega ^ 2 * u).im = -(Real.sqrt 3 / 2) * u.re - u.im / 2 := by
    rw [s62Omega_sq]
    simp only [Complex.mul_im, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      sub_self, sub_zero, Complex.sub_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, zero_div, neg_zero, Complex.mul_re, mul_one]
    ring
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hy : 0 ≤ u.im
  · by_cases hx : -1 / 2 ≤ u.re
    · exact ⟨0, h_rot_norm 0, by simpa using hy, by simpa using hx⟩
    · push Not at hx
      refine ⟨2, h_rot_norm 2, ?_, ?_⟩
      · change 0 ≤ (s62Omega ^ 2 * u).im
        rw [h2_im]
        have hy_sq : u.im ^ 2 ≤ 3 / 4 := by nlinarith [hu_sq, hx]
        have hy_ub : u.im ≤ Real.sqrt 3 / 2 := by nlinarith [hy_sq, hs3_sq, hs3_pos]
        nlinarith [hx, hs3_pos, hy_ub]
      · change -1 / 2 ≤ (s62Omega ^ 2 * u).re
        rw [h2_re]
        nlinarith [hx, hy, hs3_pos]
  · push Not at hy
    by_cases h1 : u.im / 2 ≤ (Real.sqrt 3 / 2) * u.re
    · refine ⟨1, h_rot_norm 1, ?_, ?_⟩
      · change 0 ≤ (s62Omega ^ 1 * u).im
        rw [h1_im]; linarith only [h1]
      · change -1 / 2 ≤ (s62Omega ^ 1 * u).re
        rw [h1_re]
        have hx_le : u.re ≤ 1 := by nlinarith [hu_sq]
        nlinarith [hx_le, hy, hs3_pos]
    · push Not at h1
      refine ⟨2, h_rot_norm 2, ?_, ?_⟩
      · change 0 ≤ (s62Omega ^ 2 * u).im
        rw [h2_im]; linarith only [h1, hy]
      · change -1 / 2 ≤ (s62Omega ^ 2 * u).re
        rw [h2_re]
        have hx_neg : u.re < 0 := by nlinarith [h1, hy, hs3_pos]
        have hx_half : u.re < -1 / 2 := by nlinarith [hu_sq, h1, hs3_sq, hy, hx_neg]
        have hx_ge : -1 ≤ u.re := by nlinarith [hu_sq]
        have hdiff : (1 - u.re) ^ 2 > (-Real.sqrt 3 * u.im) ^ 2 := by
          nlinarith [hu_sq, hs3_sq, hx_half, hx_ge]
        have hs_pos : -Real.sqrt 3 * u.im < 1 - u.re := by nlinarith [hdiff, hy, hs3_pos, hx_ge]
        linarith only [hs_pos]

end

def s62D : Int := 1000000

def s62Abs (x : Int) : Int := if x < 0 then -x else x

abbrev S62C := Int × Int

def s62Cadd (a b : S62C) : S62C := (a.1 + b.1, a.2 + b.2)
def s62Csub (a b : S62C) : S62C := (a.1 - b.1, a.2 - b.2)
def s62CmulD (a b : S62C) : S62C :=
  ((a.1 * b.1 - a.2 * b.2) / s62D, (a.1 * b.2 + a.2 * b.1) / s62D)
def s62CL1 (a : S62C) : Int := s62Abs a.1 + s62Abs a.2

def s62EvalUc (ch alo ahi bc : Int) : S62C :=
  let ac := 5 * (alo + ahi)
  if ch == 0 then (ac, bc)
  else if ch == 1 then (ac, -bc)
  else if ch == 2 then (bc, ac)
  else (-bc, ac)

def s62EvalTau (ch alo ahi bc : Int) : S62C :=
  let ac := 5 * (alo + ahi)
  let slope := (ac * s62D) / bc
  if ch == 0 then (s62D, -slope)
  else if ch == 1 then (s62D, slope)
  else if ch == 2 then (-slope, s62D)
  else (slope, s62D)

def s62CircleRem (alo ahi ch bc : Int) : Int × Int :=
  let ac := 5 * (alo + ahi)
  let da := 5 * (ahi - alo)
  let lb : Int := if ch < 2 then 600000 else 800000
  let diff := s62Abs (s62D * s62D - ac * ac - bc * bc)
  let numDb := diff + 2 * s62Abs ac * da + da * da
  let db := numDb / (lb + bc) + 1
  let numRem := diff + da * da + db * db
  let remB := numRem / (2 * bc) + 1
  (remB + da / s62D + 1, da + db)

def s62B2V1 : Nat → S62C
  | 0 => (425000, -300000)
  | 1 => (250000, 575000)
  | _ => (350000, -300000)

def s62B2V2 : Nat → S62C
  | 0 => (125000, -250000)
  | 1 => (-250000, -75000)
  | _ => (75000, -125000)

def s62B2WBase : Nat → S62C
  | 0 => (3000000, -4000000)
  | 1 => (3000000, -4000000)
  | _ => (9600000, -12800000)

def s62B2T4Sq (zr zi : Int) : S62C × Int × Int :=
  let h : S62C := (zr / 2, zi / 2)
  let h2 := s62CmulD h h
  let h3 := s62CmulD h2 h
  let h4 := s62CmulD h2 h2
  let pr := s62D + h.1 + h2.1 / 2 + h3.1 / 6 + h4.1 / 24
  let pi := h.2 + h2.2 / 2 + h3.2 / 6 + h4.2 / 24
  (s62CmulD (pr, pi) (pr, pi), pr, pi)

def s62CheckQ4Branch1D (wc0 wc1 wc2 wa0 wa1 wa2 : S62C) (e0 e1 e2 da : Int) : Bool :=
  let sc := s62Csub (s62Cadd wc0 wc1) wc2
  let sa := s62Csub (s62Cadd wa0 wa1) wa2
  let eS2 := e0 + e1 + e2 + 15
  if 0 < sc.2 - (s62Abs sa.2 * da) / s62D - eS2 then
    let pc := s62CmulD wc0 wc1
    let pa := s62Cadd (s62CmulD wa0 wc1) (s62CmulD wc0 wa1)
    let d0 := (s62CL1 wa0 * da) / s62D + e0 + 5
    let d1 := (s62CL1 wa1 * da) / s62D + e1 + 5
    let eP2 := (d0 * d1 + e0 * s62CL1 wc1 + e1 * s62CL1 wc0) / s62D + 20
    let pic := pc.2
    let prc := pc.1
    let src := sc.1
    let sic := sc.2
    let gpi := 2 * pic - (src * sic) / s62D
    let gsr := -(pic * sic) / s62D
    let gsi := (2 * prc * sic - pic * src) / s62D
    let gpr := (sic * sic) / s62D
    let resc := (pic * pic) / s62D - (((pic * src) / s62D) * sic) / s62D +
      (((prc * sic) / s62D) * sic) / s62D
    let resa := (gpi * pa.2 + gsr * sa.1 + gsi * sa.2 + gpr * pa.1) / s62D
    let dpi := (s62Abs pa.2 * da) / s62D + eP2 + 5
    let dpr := (s62Abs pa.1 * da) / s62D + eP2 + 5
    let dsr := (s62Abs sa.1 * da) / s62D + eS2 + 5
    let dsi := (s62Abs sa.2 * da) / s62D + eS2 + 5
    let remres := (s62Abs gpi * eP2 + s62Abs gsr * eS2 + s62Abs gsi * eS2 +
        s62Abs gpr * eP2) / s62D + (dpi * dpi) / s62D +
      (dpi * ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D)) / s62D +
      (s62Abs pic * ((dsr * dsi) / s62D)) / s62D +
      (s62Abs prc * ((dsi * dsi) / s62D)) / s62D +
      (dpr * ((2 * s62Abs sic * dsi + dsi * dsi) / s62D)) / s62D +
      (2 * s62Abs sic + s62Abs pic + s62Abs prc + 3 * dpi + 3 * dpr + dsr + 2 * dsi +
        2 * eP2 + 3 * eS2) / s62D + 200
    decide (resc + (s62Abs resa * da) / s62D + remres < 0)
  else false

def s62B2ZOff (uc u2 : S62C) (k : Nat) : S62C :=
  s62Cadd (s62CmulD uc (s62B2V1 k)) (s62CmulD u2 (s62B2V2 k))

def s62B2CheckLogBochAllT (z0 z1 z2 : S62C) (ru : Int) : Bool :=
  let eb := (130 * ru) / 100 + 50
  let hi0 := 2219000 + z0.2
  let hi1 := 2219000 + z1.2
  let hi2 := 2219000 + z2.2
  let lo0 := 1562000 + z0.2
  let lo1 := 1562000 + z1.2
  let lo2 := 1562000 + z2.2
  let db := 2 * eb
  decide (max (s62Abs hi0) (s62Abs lo0) + eb < 3141500 ∧
    max (s62Abs hi1) (s62Abs lo1) + eb < 3141500 ∧
    max (s62Abs hi2) (s62Abs lo2) + eb < 3141500 ∧
    s62Abs (z0.2 - z1.2) + db < 3141500 ∧ s62Abs (z0.2 - z2.2) + db < 3141500 ∧
    s62Abs (z1.2 - z2.2) + db < 3141500 ∧
    hi0 + hi1 + hi2 + 3 * eb < 6283000 ∧ lo0 + lo1 + lo2 - 3 * eb > -6283000)

def s62B2Coord1D (uc tau zoff : S62C) (da ru remu : Int) (k : Nat) :
    Option (S62C × S62C × Int) :=
  let zr := zoff.1
  let zi := 2000 + zoff.2
  let h2sq := (zr / 2) * (zr / 2) + (zi / 2) * (zi / 2)
  if h2sq > 85 * s62D * s62D / 100 then none
  else
    let (ezc, pr, pi) := s62B2T4Sq zr zi
    let h2d := h2sq / s62D + 1
    let errp := (h2d * h2d) / (100 * s62D) + 60
    let pl1 := s62Abs pr + s62Abs pi
    let errezl2 := ((2 * pl1 + errp) * errp) / s62D + 300
    let errez := (71 * errezl2) / 50 + 50
    let wb := s62B2WBase k
    let wck := s62CmulD wb ezc
    let errwc := (s62CL1 wb * errez) / s62D + 50
    let v12 := s62Cadd (s62B2V1 k) (s62CmulD (2 * uc.1, 2 * uc.2) (s62B2V2 k))
    let ak := s62CmulD v12 tau
    let wak := s62CmulD wck ak
    let remzl2 := (130 * remu) / 100 + (35 * ((ru * ru) / s62D)) / 100 + (10 * da) / s62D + 50
    let wcl1 := s62CL1 wck + errwc
    let dzub := (130 * ru) / 100 + 30
    let e2l2 := (wcl1 * ((dzub * dzub) / s62D + remzl2)) / s62D
    let e2k := (71 * e2l2) / 50 + errwc + (errwc * ((s62CL1 ak * da) / s62D)) / s62D + 50
    some (wck, wak, e2k)

def s62B2CheckLeaf1D (ch alo ahi bc : Int) : Bool :=
  if bc < 500000 || bc > s62D then false
  else
    let ac := 5 * (alo + ahi)
    if s62Abs (s62D * s62D - ac * ac - bc * bc) > 2 * s62D then false
    else
      let da := 5 * (ahi - alo)
      let (remu, ru) := s62CircleRem alo ahi ch bc
      if ru > 100000 then false
      else
        let uc := s62EvalUc ch alo ahi bc
        let tau := s62EvalTau ch alo ahi bc
        let u2 := s62CmulD uc uc
        let z0 := s62B2ZOff uc u2 0
        let z1 := s62B2ZOff uc u2 1
        let z2 := s62B2ZOff uc u2 2
        if s62B2CheckLogBochAllT z0 z1 z2 ru then true
        else
          match s62B2Coord1D uc tau z0 da ru remu 0,
                s62B2Coord1D uc tau z1 da ru remu 1,
                s62B2Coord1D uc tau z2 da ru remu 2 with
          | some (wc0, wa0, e0), some (wc1, wa1, e1), some (wc2, wa2, e2) =>
            let q4Ok :=
              decide (0 < wc0.1 - (s62Abs wa0.1 * da) / s62D - e0 - 5 ∧
                wc0.2 + (s62Abs wa0.2 * da) / s62D + e0 + 5 < 0 ∧
                0 < wc1.1 - (s62Abs wa1.1 * da) / s62D - e1 - 5 ∧
                wc1.2 + (s62Abs wa1.2 * da) / s62D + e1 + 5 < 0)
            q4Ok && s62CheckQ4Branch1D wc0 wc1 wc2 wa0 wa1 wa2 e0 e1 e2 da
          | _, _, _ => false

inductive S62Tree1D where
  | leaf (bc : Int)
  | splitA (mid : Int) (l r : S62Tree1D)

def s62B2CheckTree1D (ch alo ahi : Int) : S62Tree1D → Bool
  | .leaf bc => s62B2CheckLeaf1D ch alo ahi bc
  | .splitA am l r =>
    decide (alo ≤ am ∧ am ≤ ahi) &&
      s62B2CheckTree1D ch alo am l && s62B2CheckTree1D ch am ahi r

def s62CheckPairBoch (wc0 wc1 wt0 wt1 wa0 wa1 : S62C)
    (e0 e1 d0 d1 rt da : Int) : Bool :=
  let pab := s62CmulD wc0 wc1
  let pt := s62Cadd (s62CmulD wt0 wc1) (s62CmulD wc0 wt1)
  let pa := s62Cadd (s62CmulD wa0 wc1) (s62CmulD wc0 wa1)
  let e2 := (d0 * d1 + e0 * s62CL1 wc1 + e1 * s62CL1 wc0) / s62D + 20
  decide (0 < pab.2 - (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D - e2)

def s62CheckTripleBoch (wc0 wc1 wc2 wt0 wt1 wt2 wa0 wa1 wa2 : S62C)
    (e0 e1 e2 d0 d1 d2 rt da : Int) : Bool :=
  let p01 := s62CmulD wc0 wc1
  let p01t := s62Cadd (s62CmulD wt0 wc1) (s62CmulD wc0 wt1)
  let p01a := s62Cadd (s62CmulD wa0 wc1) (s62CmulD wc0 wa1)
  let e01 := (d0 * d1 + e0 * s62CL1 wc1 + e1 * s62CL1 wc0) / s62D + 20
  let p012 := s62CmulD p01 wc2
  let p012t := s62Cadd (s62CmulD p01t wc2) (s62CmulD p01 wt2)
  let p012a := s62Cadd (s62CmulD p01a wc2) (s62CmulD p01 wa2)
  let d01 := (s62CL1 p01t * rt + s62CL1 p01a * da) / s62D + e01
  let e012 := (d01 * d2 + e01 * s62CL1 wc2 + e2 * s62CL1 p01) / s62D + 20
  decide (0 < p012.2 - (s62Abs p012t.2 * rt + s62Abs p012a.2 * da) / s62D - e012)

def s62CheckQ4Branch (wca wcb wcc wta wtb wtc waa wab wac : S62C)
    (ea eb ec rt da : Int) : Bool :=
  let sc := s62Csub (s62Cadd wca wcb) wcc
  let st := s62Csub (s62Cadd wta wtb) wtc
  let sa := s62Csub (s62Cadd waa wab) wac
  let eS2 := ea + eb + ec + 15
  if 0 < sc.2 - (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D - eS2 then
    let pc := s62CmulD wca wcb
    let pt := s62Cadd (s62CmulD wta wcb) (s62CmulD wca wtb)
    let pa := s62Cadd (s62CmulD waa wcb) (s62CmulD wca wab)
    let dwa := (s62CL1 wta * rt + s62CL1 waa * da) / s62D + ea + 5
    let dwb := (s62CL1 wtb * rt + s62CL1 wab * da) / s62D + eb + 5
    let eP2 := (dwa * dwb + ea * s62CL1 wcb + eb * s62CL1 wca) / s62D + 20
    if 0 < pc.2 - (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D - eP2 then true
    else
      let pic := pc.2
      let prc := pc.1
      let src := sc.1
      let sic := sc.2
      let gpi := 2 * pic - (src * sic) / s62D
      let gsr := -(pic * sic) / s62D
      let gsi := (2 * prc * sic - pic * src) / s62D
      let gpr := (sic * sic) / s62D
      let resc := (pic * pic) / s62D - (((pic * src) / s62D) * sic) / s62D +
        (((prc * sic) / s62D) * sic) / s62D
      let rest := (gpi * pt.2 + gsr * st.1 + gsi * st.2 + gpr * pt.1) / s62D
      let resa := (gpi * pa.2 + gsr * sa.1 + gsi * sa.2 + gpr * pa.1) / s62D
      let dpi := (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D + eP2 + 5
      let dpr := (s62Abs pt.1 * rt + s62Abs pa.1 * da) / s62D + eP2 + 5
      let dsr := (s62Abs st.1 * rt + s62Abs sa.1 * da) / s62D + eS2 + 5
      let dsi := (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D + eS2 + 5
      let remres := (s62Abs gpi * eP2 + s62Abs gsr * eS2 + s62Abs gsi * eS2 +
          s62Abs gpr * eP2) / s62D + (dpi * dpi) / s62D +
        (dpi * ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D)) / s62D +
        (s62Abs pic * ((dsr * dsi) / s62D)) / s62D +
        (s62Abs prc * ((dsi * dsi) / s62D)) / s62D +
        (dpr * ((2 * s62Abs sic * dsi + dsi * dsi) / s62D)) / s62D +
        (2 * s62Abs sic + s62Abs pic + s62Abs prc + 3 * dpi + 3 * dpr + dsr + 2 * dsi +
          2 * eP2 + 3 * eS2) / s62D + 200
      decide (resc + (s62Abs rest * rt + s62Abs resa * da) / s62D + remres < 0)
  else false

def s62CheckGlobalBlock (wc0 wc1 wc2 wt0 wt1 wt2 wa0 wa1 wa2 : S62C)
    (e0 e1 e2 rt da : Int) : Bool :=
  let im0 := wc0.2 + (s62Abs wt0.2 * rt + s62Abs wa0.2 * da) / s62D + e0 + 5
  let im1 := wc1.2 + (s62Abs wt1.2 * rt + s62Abs wa1.2 * da) / s62D + e1 + 5
  let im2 := wc2.2 + (s62Abs wt2.2 * rt + s62Abs wa2.2 * da) / s62D + e2 + 5
  let d0 := (s62CL1 wt0 * rt + s62CL1 wa0 * da) / s62D + e0 + 5
  let d1 := (s62CL1 wt1 * rt + s62CL1 wa1 * da) / s62D + e1 + 5
  let d2 := (s62CL1 wt2 * rt + s62CL1 wa2 * da) / s62D + e2 + 5
  let bochOk := (im0 < 0 && im1 < 0 && im2 < 0) &&
    (s62CheckPairBoch wc0 wc1 wt0 wt1 wa0 wa1 e0 e1 d0 d1 rt da ||
     s62CheckPairBoch wc0 wc2 wt0 wt2 wa0 wa2 e0 e2 d0 d2 rt da ||
     s62CheckPairBoch wc1 wc2 wt1 wt2 wa1 wa2 e1 e2 d1 d2 rt da ||
     s62CheckTripleBoch wc0 wc1 wc2 wt0 wt1 wt2 wa0 wa1 wa2 e0 e1 e2 d0 d1 d2 rt da)
  bochOk ||
    ((im0 < 0 && im1 < 0) && s62CheckQ4Branch wc0 wc1 wc2 wt0 wt1 wt2 wa0 wa1 wa2 e0 e1 e2 rt da) ||
    ((im1 < 0 && im2 < 0) && s62CheckQ4Branch wc1 wc2 wc0 wt1 wt2 wt0 wa1 wa2 wa0 e1 e2 e0 rt da) ||
    ((im2 < 0 && im0 < 0) && s62CheckQ4Branch wc2 wc0 wc1 wt2 wt0 wt1 wa2 wa0 wa1 e2 e0 e1 rt da)

inductive S62Tree where
  | leaf (bc bd0 bd1 bd2 : Int)
  | splitT (mid : Int) (l r : S62Tree)
  | splitA (mid : Int) (l r : S62Tree)

def s62OmPow : Nat → S62C
  | 0 => (1000000, 0)
  | 1 => (-500000, 866025)
  | _ => (-500000, -866025)

def s62MulMu0 (z : S62C) : S62C :=
  ((1659 * z.1 + 2900 * z.2) / 3341, (1659 * z.2 - 2900 * z.1) / 3341)

def s62MulConjMu0 (z : S62C) : S62C :=
  ((1659 * z.1 - 2900 * z.2) / 3341, (1659 * z.2 + 2900 * z.1) / 3341)

def s62S9 : Int := 1000000000

def s62CmulS9 (a b : S62C) : S62C :=
  ((a.1 * b.1 - a.2 * b.2) / s62S9, (a.1 * b.2 + a.2 * b.1) / s62S9)

def s62B3ExpEq32 (sc : Int) : S62C :=
  let alpha9 := (sc * 2103300425) / s62D
  let hi := alpha9 / 32
  let h2 := -((hi * hi) / s62S9)
  let h3 := (h2 * hi) / s62S9
  let h4 := (h2 * h2) / s62S9
  let p1 : S62C := (s62S9 + h2 / 2 + h4 / 24, hi + h3 / 6)
  let p2 := s62CmulS9 p1 p1
  let p4 := s62CmulS9 p2 p2
  let p8 := s62CmulS9 p4 p4
  let p16 := s62CmulS9 p8 p8
  let p32 := s62CmulS9 p16 p16
  (p32.1 / 1000, p32.2 / 1000)

def s62B3Coord (uc tau e0 : S62C) (sc rs da remu dh erre0 bd : Int) (k : Nat) :
    Option (S62C × S62C × S62C × Int) :=
  let c1 : S62C := (-135000, -445000)
  let c2 : S62C := (-10000, 135000)
  let c3 : S62C := (-90000, 95000)
  let u1 := s62CmulD (s62OmPow k) uc
  let u12 := s62CmulD u1 u1
  let u13 := s62CmulD u12 u1
  let p0 := s62Cadd (s62CmulD c1 u1) (s62Cadd (s62CmulD c2 u12) (s62CmulD c3 u13))
  let dp := s62Cadd c1 (s62Cadd (s62CmulD (-20000, 270000) u1)
    (s62CmulD (-270000, 285000) u12))
  let p1 := s62CmulD dp (s62CmulD (s62OmPow k) tau)
  let hk : S62C := ((sc * p0.1) / s62D, (sc * p0.2) / s62D)
  let mh := s62MulMu0 hk
  let cmh := s62MulConjMu0 hk
  let num : S62C := (s62D + mh.1, mh.2)
  let den : S62C := (s62D - cmh.1, -cmh.2)
  let dn2 := den.1 * den.1 + den.2 * den.2
  if dn2 < s62D * s62D / 10 || bd < 0 || bd * bd > dn2 || dn2 ≥ (bd + 1) * (bd + 1) then
    none
  else
    let denlb := bd - dh - 10
    if denlb < 150000 then none
    else
      let invden : S62C := ((den.1 * s62D) * s62D / dn2, (-den.2 * s62D) * s62D / dn2)
      let q := s62CmulD num invden
      let f0 := s62CmulD q q
      let invden2 := s62CmulD invden invden
      let invden3 := s62CmulD invden2 invden
      let cmu := (6636 * s62D) / 3341
      let dfdh := s62CmulD ((cmu * num.1) / s62D, (cmu * num.2) / s62D) invden3
      let wck := s62CmulD e0 f0
      let itf0 : S62C := (-(2103500 * f0.2) / s62D, (2103500 * f0.1) / s62D)
      let wsk := s62CmulD e0 (s62Cadd itf0 (s62CmulD dfdh p0))
      let scP1 : S62C := ((sc * p1.1) / s62D, (sc * p1.2) / s62D)
      let wak := s62CmulD e0 (s62CmulD dfdh scP1)
      let inv1 := (s62D * s62D) / denlb + 1
      let inv2 := (inv1 * inv1) / s62D + 1
      let inv3 := (inv2 * inv1) / s62D + 1
      let inv4 := (inv2 * inv2) / s62D + 1
      let errwc := (erre0 * s62CL1 f0) / s62D + (20000 * max s62D inv3) / s62D + 500
      let errws := (erre0 * (s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0))) / s62D +
        (93 * 2500 * s62CL1 f0) / s62D + (30000 * max s62D inv4) / s62D + 500
      let errwa := (erre0 * s62CL1 (s62CmulD dfdh scP1)) / s62D +
        (50000 * max s62D inv4) / s62D + 500
      let quadh := (900 * inv4 * ((dh * dh) / s62D + 1)) / s62D
      let quads := (2000 * inv3 * ((rs * rs) / s62D + (dh * dh) / s62D + remu + 2)) / s62D
      let e2k := quadh + quads + errwc + (errws * rs + errwa * da) / s62D + 500
      some (wck, wsk, wak, e2k)

def s62B3CheckLeaf (slo shi ch alo ahi bc bd0 bd1 bd2 : Int) : Bool :=
  if bc < 500000 || bc > s62D then false
  else
    let ac := 5 * (alo + ahi)
    if s62Abs (s62D * s62D - ac * ac - bc * bc) > 2 * s62D then false
    else
      let sc := 5 * (slo + shi)
      let rs := 5 * (shi - slo)
      let da := 5 * (ahi - alo)
      let (remu, ru) := s62CircleRem alo ahi ch bc
      if ru > 100000 then false
      else
        let dh := (75 * rs) / 100 + (120 * ru) / 100 + 30
        if dh > 150000 then false
        else
          let uc := s62EvalUc ch alo ahi bc
          let tau := s62EvalTau ch alo ahi bc
          let ez := s62B3ExpEq32 sc
          let e0 : S62C := (-65 * ez.1, -65 * ez.2)
          let erre0 : Int := 600
          match s62B3Coord uc tau e0 sc rs da remu dh erre0 bd0 0,
                s62B3Coord uc tau e0 sc rs da remu dh erre0 bd1 1,
                s62B3Coord uc tau e0 sc rs da remu dh erre0 bd2 2 with
          | some (wc0, ws0, wa0, e0k), some (wc1, ws1, wa1, e1k), some (wc2, ws2, wa2, e2k) =>
            s62CheckGlobalBlock wc0 wc1 wc2 ws0 ws1 ws2 wa0 wa1 wa2 e0k e1k e2k rs da
          | _, _, _ => false

def s62B3CheckTree (slo shi ch alo ahi : Int) : S62Tree → Bool
  | .leaf bc bd0 bd1 bd2 => s62B3CheckLeaf slo shi ch alo ahi bc bd0 bd1 bd2
  | .splitT sm l r =>
    decide (slo ≤ sm ∧ sm ≤ shi) &&
      s62B3CheckTree slo sm ch alo ahi l && s62B3CheckTree sm shi ch alo ahi r
  | .splitA am l r =>
    decide (alo ≤ am ∧ am ≤ ahi) &&
      s62B3CheckTree slo shi ch alo am l && s62B3CheckTree slo shi ch am ahi r


end QFT
