import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.MinkowskiInv

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

lemma isConnected_hartogsTestShell : IsConnected hartogsTestShell := by
  let D₁ : Set (Fin 1 → Fin 4 → ℂ) := { z | (1 / 2 : ℝ) < ‖z 0 0‖ }
  let D₂ : Set (Fin 1 → Fin 4 → ℂ) := { z | 0 < (z 0 1).re }
  let z₀ : Fin 1 → Fin 4 → ℂ := fun _ => ![0, (1 / 8 : ℂ), 0, 0]
  have hz₀_D₂ : z₀ ∈ D₂ := by
    change 0 < (z₀ 0 1).re
    simp [z₀]
  have hD₂_conv : Convex ℝ D₂ := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < (x 0 1).re := hx
    have hy' : 0 < (y 0 1).re := hy
    have h_pos : 0 < a * (x 0 1).re + b * (y 0 1).re := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy'
      · have hb_nn : 0 ≤ b * (y 0 1).re := mul_nonneg hb hy'.le
        have ha_pos' : 0 < a * (x 0 1).re := mul_pos ha_pos hx'
        linarith
    simpa [D₂] using h_pos
  have hD₂_pre : IsPreconnected D₂ := hD₂_conv.isPreconnected
  have h_shell_eq : hartogsTestShell = D₁ ∪ D₂ := rfl
  refine ⟨⟨z₀, Or.inr hz₀_D₂⟩, ?_⟩
  rw [h_shell_eq]
  intro U V hU hV h_cov ⟨zU, hzU_D, hzU_U⟩ ⟨zV, hzV_D, hzV_V⟩
  have h_conn_to_D₂ : ∀ z ∈ D₁ ∪ D₂, ∃ P : Set (Fin 1 → Fin 4 → ℂ),
      IsPreconnected P ∧ z ∈ P ∧ P ⊆ D₁ ∪ D₂ ∧ (P ∩ D₂).Nonempty := by
    intro z hz
    rcases hz with hz₁ | hz₂
    · let P : Set (Fin 1 → Fin 4 → ℂ) := { w | w 0 0 = z 0 0 }
      have hP_conv : Convex ℝ P := by
        intro w₁ hw₁ w₂ hw₂ a b _ _ hab
        change a * (w₁ 0 0) + b * (w₂ 0 0) = z 0 0
        have hw₁c : w₁ 0 0 = z 0 0 := hw₁
        have hw₂c : w₂ 0 0 = z 0 0 := hw₂
        rw [hw₁c, hw₂c]
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc ((a : ℂ) * z 0 0 + (b : ℂ) * z 0 0) = ((a : ℂ) + (b : ℂ)) * z 0 0 := by ring
          _ = z 0 0 := by rw [habC, one_mul]
      have hP_sub : P ⊆ D₁ ∪ D₂ := fun w hw => Or.inl (by
        change (1 / 2 : ℝ) < ‖w 0 0‖
        have hwe : w 0 0 = z 0 0 := hw
        rw [hwe]
        exact hz₁)
      let wStar : Fin 1 → Fin 4 → ℂ := fun _ => ![z 0 0, 1, 0, 0]
      have hwP : wStar ∈ P := rfl
      have hwD₂ : wStar ∈ D₂ := by
        change 0 < (wStar 0 1).re
        simp [wStar]
      exact ⟨P, hP_conv.isPreconnected, rfl, hP_sub, ⟨wStar, hwP, hwD₂⟩⟩
    · exact ⟨D₂, hD₂_pre, hz₂, Set.subset_union_right, ⟨z, hz₂, hz₂⟩⟩
  by_cases hD₂U : (D₂ ∩ U).Nonempty
  · by_cases hD₂V : (D₂ ∩ V).Nonempty
    · obtain ⟨w, hwD₂, hwUV⟩ := hD₂_pre U V hU hV (Set.subset_union_right.trans h_cov) hD₂U hD₂V
      exact ⟨w, Or.inr hwD₂, hwUV⟩
    · have hD₂_sub_U : D₂ ⊆ U := fun w hw =>
        (h_cov (Or.inr hw)).elim id fun hwV => False.elim (hD₂V ⟨w, hw, hwV⟩)
      obtain ⟨P, hP_pre, hzVP, hP_sub, ⟨w₀, hw₀P, hw₀D₂⟩⟩ := h_conn_to_D₂ zV hzV_D
      obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans h_cov)
        ⟨w₀, hw₀P, hD₂_sub_U hw₀D₂⟩ ⟨zV, hzVP, hzV_V⟩
      exact ⟨w, hP_sub hwP, hwUV⟩
  · have hD₂_sub_V : D₂ ⊆ V := fun w hw =>
      (h_cov (Or.inr hw)).elim (fun hwU => False.elim (hD₂U ⟨w, hw, hwU⟩)) id
    obtain ⟨P, hP_pre, hzUP, hP_sub, ⟨w₀, hw₀P, hw₀D₂⟩⟩ := h_conn_to_D₂ zU hzU_D
    obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans h_cov)
      ⟨zU, hzUP, hzU_U⟩ ⟨w₀, hw₀P, hD₂_sub_V hw₀D₂⟩
    exact ⟨w, hP_sub hwP, hwUV⟩

theorem phase2_1_hartogs_and_particleMix_witness :
    (0 : Fin 1 → Fin 4 → ℂ) ∈ (hartogsTestShell ∪ hartogsTestBall) \ hartogsTestShell ∧
    IsHolomorphicExtensionDomain hartogsTestShell (hartogsTestShell ∪ hartogsTestBall) ∧
    IsAnalyticExtensionDomain hartogsTestShell (hartogsTestShell ∪ hartogsTestBall) ∧
    particleMixMap 1 (coeReal 3 ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]) ∈
      extended_tube_n 3 := by
  have h0_mem_W : (0 : Fin 1 → Fin 4 → ℂ) ∈ hartogsTestBall :=
    Metric.mem_ball_self (by norm_num)
  have h0_not_D : (0 : Fin 1 → Fin 4 → ℂ) ∉ hartogsTestShell := by
    rintro (h1 | h2)
    · norm_num at h1
    · norm_num at h2
  have hW_open : IsOpen hartogsTestBall := Metric.isOpen_ball
  have hW_conn : IsConnected hartogsTestBall :=
    (convex_ball (0 : Fin 1 → Fin 4 → ℂ) (1 / 4)).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))
  have h_inter_eq : hartogsTestBall ∩ hartogsTestShell =
      hartogsTestBall ∩ { z : Fin 1 → Fin 4 → ℂ | 0 < (z 0 1).re } := by
    ext z
    constructor
    · rintro ⟨hzW, hzD | hzD⟩
      · have hz_norm : ‖z 0 0‖ < 1 / 4 := by
          have hzW' : ‖z‖ < 1 / 4 := by simpa [hartogsTestBall, Metric.mem_ball] using hzW
          exact ((norm_le_pi_norm (z 0) 0).trans (norm_le_pi_norm z 0)).trans_lt hzW'
        linarith
      · exact ⟨hzW, hzD⟩
    · rintro ⟨hzW, hzD⟩
      exact ⟨hzW, Or.inr hzD⟩
  have h_inter_pre : IsPreconnected (hartogsTestBall ∩ hartogsTestShell) := by
    rw [h_inter_eq]
    have h_half_conv : Convex ℝ { z : Fin 1 → Fin 4 → ℂ | 0 < (z 0 1).re } := by
      intro x hx y hy a b ha hb hab
      have h_pos : 0 < a * (x 0 1).re + b * (y 0 1).re := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy
        · have hb_nn : 0 ≤ b * (y 0 1).re := mul_nonneg hb (le_of_lt hy)
          have ha_pos' : 0 < a * (x 0 1).re := mul_pos ha_pos hx
          linarith
      simpa using h_pos
    exact ((convex_ball (0 : Fin 1 → Fin 4 → ℂ) (1 / 4)).inter h_half_conv).isPreconnected
  let z₀ : Fin 1 → Fin 4 → ℂ := fun _ => ![0, (1 / 8 : ℂ), 0, 0]
  let B₀ : Set (Fin 1 → Fin 4 → ℂ) := Metric.ball z₀ (1 / 16)
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have hB₀_ne : B₀.Nonempty := Metric.nonempty_ball.mpr (by norm_num)
  have hz₀_norm : ‖z₀‖ ≤ 1 / 8 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => ?_
    fin_cases k
    · simp [z₀]
    · simp [z₀]
    · simp [z₀]
    · simp [z₀]
  have hB₀_sub : B₀ ⊆ hartogsTestBall ∩ hartogsTestShell := by
    intro z hz
    have hdist : ‖z - z₀‖ < 1 / 16 := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨?_, Or.inr ?_⟩
    · rw [hartogsTestBall, Metric.mem_ball, dist_zero_right]
      calc ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
        _ < 1 / 16 + 1 / 8 := by linarith
        _ < 1 / 4 := by norm_num
    · have h_re : |(z 0 1).re - (z₀ 0 1).re| < 1 / 16 := by
        have h_abs : |(z 0 1 - z₀ 0 1).re| ≤ ‖z 0 1 - z₀ 0 1‖ :=
          Complex.abs_re_le_norm (z 0 1 - z₀ 0 1)
        have h_pi : ‖z 0 1 - z₀ 0 1‖ ≤ ‖z - z₀‖ :=
          (norm_le_pi_norm (z 0 - z₀ 0) 1).trans (norm_le_pi_norm (z - z₀) 0)
        have h_sub_re : |(z 0 1 - z₀ 0 1).re| < 1 / 16 := h_abs.trans_lt (h_pi.trans_lt hdist)
        simpa only [Complex.sub_re] using h_sub_re
      have hz₀_re : (z₀ 0 1).re = 1 / 8 := by simp [z₀]
      rw [hz₀_re, abs_lt] at h_re
      linarith
  let γ : (Fin 1 → Fin 4 → ℂ) → ℂ → (Fin 1 → Fin 4 → ℂ) :=
    fun z u i k => if i = 0 ∧ k = 0 then z i k + u else z i k
  have hγ_cd : ContDiff ℂ 1 (Function.uncurry γ) := by
    let e00 : Fin 1 → Fin 4 → ℂ := fun i k => if i = 0 ∧ k = 0 then 1 else 0
    let L : (Fin 1 → Fin 4 → ℂ) × ℂ →L[ℂ] (Fin 1 → Fin 4 → ℂ) :=
      (ContinuousLinearMap.fst ℂ (Fin 1 → Fin 4 → ℂ) ℂ) +
        (ContinuousLinearMap.snd ℂ (Fin 1 → Fin 4 → ℂ) ℂ).smulRight e00
    have h_eq : Function.uncurry γ = L := by
      ext ⟨z, u⟩ i k
      dsimp [Function.uncurry, γ, L, e00]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [h_eq]
    exact L.contDiff
  have hγ0 : ∀ z ∈ B₀, γ z 0 = z := fun z _ => by
    ext i k
    dsimp [γ]
    split_ifs <;> simp
  have h_sphere : ∀ z ∈ hartogsTestBall, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      γ z u ∈ hartogsTestShell := by
    intro z hz u hu
    left
    have hz_norm : ‖z 0 0‖ < 1 / 4 := by
      have hz' : ‖z‖ < 1 / 4 := by simpa [hartogsTestBall, Metric.mem_ball] using hz
      exact ((norm_le_pi_norm (z 0) 0).trans (norm_le_pi_norm z 0)).trans_lt hz'
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have h_tri : ‖u‖ ≤ ‖z 0 0 + u‖ + ‖z 0 0‖ := by
      have h_eq : u = (z 0 0 + u) - z 0 0 := by ring
      calc ‖u‖ = ‖(z 0 0 + u) - z 0 0‖ := congrArg norm h_eq
        _ ≤ ‖z 0 0 + u‖ + ‖z 0 0‖ := norm_sub_le (z 0 0 + u) (z 0 0)
    have h_eq_gam : γ z u 0 0 = z 0 0 + u := by simp [γ]
    rw [h_eq_gam]
    linarith
  have h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      γ z u ∈ hartogsTestShell := by
    intro z hz u _
    right
    have hz_mem : (0 : ℝ) < (z 0 1).re := by
      rcases (hB₀_sub hz).2 with hz1 | hz2
      · have hz_norm : ‖z 0 0‖ < 1 / 4 := by
          have hz' : ‖z‖ < 1 / 4 := by
            simpa [hartogsTestBall, Metric.mem_ball] using (hB₀_sub hz).1
          exact ((norm_le_pi_norm (z 0) 0).trans (norm_le_pi_norm z 0)).trans_lt hz'
        linarith
      · exact hz2
    have h_eq_gam : γ z u 0 1 = z 0 1 := by simp [γ]
    rwa [h_eq_gam]
  have h_eq_cut :
      coeReal 3 ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] ∈ pairwiseCutDomain 3 := by
    intro i j hij
    have hm_neg : ∀ i j : Fin 3, i ≠ j →
        minkowskiInner (![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] i -
          ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] j)
          (![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] i -
            ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] j) = (-2 : ℝ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact False.elim (hab rfl) | (rw [minkowskiInner_explicit]; simp; norm_num)
    have h_diff : coeReal 3 ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] i -
        coeReal 3 ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] j =
        fun k => ((![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] i -
          ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] j) k : ℂ) := by
      ext k
      simp [coeReal]
    rw [h_diff, complexMinkowskiSq_coeReal, hm_neg i j hij]
    rintro ⟨_, hre⟩
    norm_num at hre
  refine ⟨⟨Or.inr h0_mem_W, h0_not_D⟩, ?_, ?_, particleMixMap_one_mem_extended_tube_three h_eq_cut⟩
  · exact isHolomorphicExtensionDomain_union_of_hartogsDisc isOpen_hartogsTestShell
      isConnected_hartogsTestShell hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      hγ_cd hγ0 h_sphere h_closed
  · exact isAnalyticExtensionDomain_union_of_hartogsDisc isOpen_hartogsTestShell
      isConnected_hartogsTestShell hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      hγ_cd hγ0 h_sphere h_closed

lemma forward_light_cone_smul_pos {t : ℝ} (ht : 0 < t) {y : Fin 4 → ℝ}
    (hy : y ∈ forward_light_cone) :
    (t • y) ∈ forward_light_cone := by
  refine ⟨mul_pos ht hy.1, ?_⟩
  have h_eq : minkowskiInner (t • y) (t • y) = t ^ 2 * minkowskiInner y y := by
    rw [minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h_eq]
  exact mul_pos (sq_pos_of_pos ht) hy.2

private lemma minkowskiInner_add_right (x y₁ y₂ : Fin 4 → ℝ) :
    minkowskiInner x (y₁ + y₂) = minkowskiInner x y₁ + minkowskiInner x y₂ := by
  simp only [minkowskiInner_explicit, Pi.add_apply]
  ring

private lemma minkowskiInner_sub_left (x₁ x₂ y : Fin 4 → ℝ) :
    minkowskiInner (x₁ - x₂) y = minkowskiInner x₁ y - minkowskiInner x₂ y := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]
  ring

private lemma minkowskiInner_sub_right (x y₁ y₂ : Fin 4 → ℝ) :
    minkowskiInner x (y₁ - y₂) = minkowskiInner x y₁ - minkowskiInner x y₂ := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]
  ring

private lemma complexMinkowskiBilin_explicit (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
  simp [complexMinkowskiBilin, dotProduct, mulVec, minkowskiMetric, Fin.sum_univ_four]
  ring

lemma complexMinkowskiSq_add (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiSq (ζ₁ + ζ₂) =
      complexMinkowskiSq ζ₁ + complexMinkowskiSq ζ₂ + 2 * complexMinkowskiBilin ζ₁ ζ₂ := by
  rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, complexMinkowskiSq_explicit,
    complexMinkowskiBilin_explicit]
  simp only [Pi.add_apply]
  ring

private lemma complexMinkowskiSq_re_im_decomp (ζ : Fin 4 → ℂ) :
    let x : Fin 4 → ℝ := fun k => (ζ k).re
    let y : Fin 4 → ℝ := fun k => -(ζ k).im
    (complexMinkowskiSq ζ).re = minkowskiInner x x - minkowskiInner y y ∧
      (complexMinkowskiSq ζ).im = -2 * minkowskiInner x y := by
  intro x y
  constructor
  · rw [complexMinkowskiSq_explicit, minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [x, y, Complex.sub_re, sq, Complex.mul_re]
    ring
  · rw [complexMinkowskiSq_explicit, minkowskiInner_explicit]
    simp only [x, y, Complex.sub_im, sq, Complex.mul_im]
    ring

theorem forward_tube_three_ray_obstruction {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 3)
    {t : ℝ} (ht : 0 < t) :
    complexMinkowskiSq ((t : ℂ) • (z 0 - z 1) + (z 1 - z 2)) ∉ nonnegRealRay := by
  have hy₁ : (fun k => -((z 0 - z 1) k).im) ∈ forward_light_cone := hz 0 (by decide)
  have hy₂ : (fun k => -((z 1 - z 2) k).im) ∈ forward_light_cone := hz 1 (by decide)
  have h_comb :
      (fun k => -(((t : ℂ) • (z 0 - z 1) + (z 1 - z 2)) k).im) =
        t • (fun k => -((z 0 - z 1) k).im) + (fun k => -((z 1 - z 2) k).im) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine complexMinkowskiSq_notMem_nonnegRealRay_of_neg_im_mem_cone ?_
  rw [h_comb]
  exact forward_light_cone_add (forward_light_cone_smul_pos ht hy₁) hy₂

theorem extended_tube_three_ray_obstruction {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ extended_tube_n 3)
    {t : ℝ} (ht : 0 < t) :
    complexMinkowskiSq ((t : ℂ) • (z 0 - z 1) + (z 1 - z 2)) ∉ nonnegRealRay := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  have h_eq : (t : ℂ) • (z 0 - z 1) + (z 1 - z 2) =
      Λ • ((t : ℂ) • (w 0 - w 1) + (w 1 - w 2)) := by
    rw [← hzw]
    change (t : ℂ) • (Λ.val.val *ᵥ w 0 - Λ.val.val *ᵥ w 1) +
        (Λ.val.val *ᵥ w 1 - Λ.val.val *ᵥ w 2) =
      Λ.val.val *ᵥ ((t : ℂ) • (w 0 - w 1) + (w 1 - w 2))
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  rw [h_eq, complexMinkowskiSq_lorentz_invariant]
  exact forward_tube_three_ray_obstruction hw ht

theorem not_mem_extended_tube_three_of_ray_ivt {z : Fin 3 → Fin 4 → ℂ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (h_re : ∀ t ∈ Set.Icc t₁ t₂,
      0 ≤ (complexMinkowskiSq ((t : ℂ) • (z 0 - z 1) + (z 1 - z 2))).re)
    (h_im :
      ((complexMinkowskiSq ((t₁ : ℂ) • (z 0 - z 1) + (z 1 - z 2))).im ≤ 0 ∧
        0 ≤ (complexMinkowskiSq ((t₂ : ℂ) • (z 0 - z 1) + (z 1 - z 2))).im) ∨
      (0 ≤ (complexMinkowskiSq ((t₁ : ℂ) • (z 0 - z 1) + (z 1 - z 2))).im ∧
        (complexMinkowskiSq ((t₂ : ℂ) • (z 0 - z 1) + (z 1 - z 2))).im ≤ 0)) :
    z ∉ extended_tube_n 3 := by
  intro hz
  let g : ℝ → ℂ := fun t => complexMinkowskiSq ((t : ℂ) • (z 0 - z 1) + (z 1 - z 2))
  have hg_cont : Continuous (fun t : ℝ => (g t).im) := by
    refine Complex.continuous_im.comp (continuous_complexMinkowskiSq.comp ?_)
    exact ((Complex.continuous_ofReal.smul continuous_const).add continuous_const)
  have ht₀_ex : ∃ t₀ ∈ Set.Icc t₁ t₂, (g t₀).im = 0 := by
    rcases h_im with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc hle hg_cont.continuousOn ⟨h1, h2⟩
    · exact intermediate_value_Icc' hle hg_cont.continuousOn ⟨h2, h1⟩
  rcases ht₀_ex with ⟨t₀, ht₀_mem, h_im0⟩
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht₁ ht₀_mem.1
  have h_ray : g t₀ ∈ nonnegRealRay := ⟨h_im0, h_re t₀ ht₀_mem⟩
  exact extended_tube_three_ray_obstruction hz ht₀_pos h_ray

lemma neg_re_mem_forward_light_cone_of_re_nonneg_im_pos {η : Fin 4 → ℂ}
    (hy : (fun k => -(η k).im) ∈ forward_light_cone)
    (hre : 0 ≤ (complexMinkowskiSq η).re) (him : 0 < (complexMinkowskiSq η).im) :
    (fun k => -(η k).re) ∈ forward_light_cone := by
  let x : Fin 4 → ℝ := fun k => (η k).re
  let y : Fin 4 → ℝ := fun k => -(η k).im
  have h_dec := complexMinkowskiSq_re_im_decomp η
  have hre_eq : (complexMinkowskiSq η).re = minkowskiInner x x - minkowskiInner y y := h_dec.1
  have him_eq : (complexMinkowskiSq η).im = -2 * minkowskiInner x y := h_dec.2
  have hxx : 0 < minkowskiInner x x := by linarith [hy.2]
  have hxy_neg : minkowskiInner x y < 0 := by linarith [him, him_eq]
  have hx0_ne : x 0 ≠ 0 := by
    intro hx0
    have h_xx_exp := minkowskiInner_explicit x x
    rw [hx0] at h_xx_exp
    have h_sq_nn : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
    linarith [hxx]
  have hx0_neg : x 0 < 0 := by
    rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
    · exact hlt
    · have hx_cone : x ∈ forward_light_cone := ⟨hgt, hxx⟩
      have hxy_pos : 0 < minkowskiInner x y := forward_light_cone_inner_pos hx_cone hy
      linarith
  refine ⟨by change 0 < -(η 0).re; linarith [hx0_neg], ?_⟩
  have h_neg_sq :
      minkowskiInner (fun k => -(η k).re) (fun k => -(η k).re) = minkowskiInner x x := by
    rw [minkowskiInner_explicit, minkowskiInner_explicit]
    dsimp [x]
    ring
  rw [h_neg_sq]
  exact hxx

theorem extended_tube_three_im_superadditive {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ extended_tube_n 3)
    (hre₁ : 0 ≤ (complexMinkowskiSq (z 0 - z 1)).re)
    (him₁ : 0 < (complexMinkowskiSq (z 0 - z 1)).im)
    (hre₂ : 0 ≤ (complexMinkowskiSq (z 1 - z 2)).re)
    (him₂ : 0 < (complexMinkowskiSq (z 1 - z 2)).im) :
    (complexMinkowskiSq (z 0 - z 1)).im + (complexMinkowskiSq (z 1 - z 2)).im <
      (complexMinkowskiSq (z 0 - z 2)).im := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  let η₁ : Fin 4 → ℂ := w 0 - w 1
  let η₂ : Fin 4 → ℂ := w 1 - w 2
  have h01_eq : z 0 - z 1 = Λ • η₁ := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 0) (w 1)
  have h12_eq : z 1 - z 2 = Λ • η₂ := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 1) (w 2)
  have h02_eq : z 0 - z 2 = Λ • (η₁ + η₂) := by
    have hw02 : w 0 - w 2 = η₁ + η₂ := by
      ext k
      simp only [η₁, η₂, Pi.add_apply, Pi.sub_apply]
      ring
    rw [← hzw, ← hw02]
    exact complexLorentz_smul_sub Λ (w 0) (w 2)
  rw [h01_eq, h12_eq, h02_eq, complexMinkowskiSq_lorentz_invariant,
    complexMinkowskiSq_lorentz_invariant, complexMinkowskiSq_lorentz_invariant]
  rw [h01_eq, complexMinkowskiSq_lorentz_invariant] at hre₁ him₁
  rw [h12_eq, complexMinkowskiSq_lorentz_invariant] at hre₂ him₂
  have hy₁ : (fun k => -(η₁ k).im) ∈ forward_light_cone := hw 0 (by decide)
  have hy₂ : (fun k => -(η₂ k).im) ∈ forward_light_cone := hw 1 (by decide)
  have hx₁ : (fun k => -(η₁ k).re) ∈ forward_light_cone :=
    neg_re_mem_forward_light_cone_of_re_nonneg_im_pos hy₁ hre₁ him₁
  have hx₂ : (fun k => -(η₂ k).re) ∈ forward_light_cone :=
    neg_re_mem_forward_light_cone_of_re_nonneg_im_pos hy₂ hre₂ him₂
  have h12 : 0 < minkowskiInner (fun k => -(η₁ k).re) (fun k => -(η₂ k).im) :=
    forward_light_cone_inner_pos hx₁ hy₂
  have h21 : 0 < minkowskiInner (fun k => -(η₂ k).re) (fun k => -(η₁ k).im) :=
    forward_light_cone_inner_pos hx₂ hy₁
  have h_gap :
      (complexMinkowskiSq (η₁ + η₂)).im - (complexMinkowskiSq η₁).im -
          (complexMinkowskiSq η₂).im =
        2 * minkowskiInner (fun k => -(η₁ k).re) (fun k => -(η₂ k).im) +
          2 * minkowskiInner (fun k => -(η₂ k).re) (fun k => -(η₁ k).im) := by
    simp only [complexMinkowskiSq_explicit, minkowskiInner_explicit, Pi.add_apply,
      Complex.sub_im, Complex.add_im, Complex.add_re, sq, Complex.mul_im]
    ring
  linarith only [h_gap, h12, h21]

def nonposRealRay : Set ℂ :=
  { w : ℂ | w.im = 0 ∧ w.re ≤ 0 }

def kallenWightmanPoly (W₁ W₂ W₃ : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ 2 + (t : ℂ) * (W₁ + W₂ - W₃) + W₁ * W₂

private lemma kw_disc_ring_id (d s p₁ q₁ p₂ q₂ : ℝ) :
    let I₁ := -(s * p₁ + d * q₁)
    let I₂ := -(d * p₂ + s * q₂)
    let ym := -(d * (p₁ + q₂))
    let yp := s * (p₂ + q₁)
    let Sim := yp - ym
    let U₁r := d * s - p₁ * q₁
    let U₂r := d * s - p₂ * q₂
    let Xr := d ^ 2 - p₁ * q₂
    let Yr := s ^ 2 - p₂ * q₁
    let L₁ := Sim ^ 2 * U₂r + (Yr - Xr) * (ym + yp) * I₂
    let L₂ := Sim ^ 2 * U₁r + (Yr - Xr) * (ym + yp) * I₁
    let t₀ := I₁ * U₂r + I₂ * U₁r
    L₁ * L₂ - Sim ^ 2 * t₀ ^ 2 =
      I₁ * I₂ * (Sim ^ 4 + (Yr - Xr) ^ 2 * (ym + yp) ^ 2) +
        ym * yp * Sim ^ 2 * (Sim ^ 2 + (Yr - Xr) ^ 2) := by
  intro I₁ I₂ ym yp Sim U₁r U₂r Xr Yr L₁ L₂ t₀
  dsimp [I₁, I₂, ym, yp, Sim, U₁r, U₂r, Xr, Yr, L₁, L₂, t₀]
  ring

private lemma kw_sos_split_id (I₁ I₂ ym yp U₁r U₂r Xr Yr c₁ c₂ : ℝ)
    (h_re : U₁r * U₂r - I₁ * I₂ = Xr * Yr + ym * yp)
    (h_im : I₁ * U₂r + I₂ * U₁r = ym * Yr - yp * Xr) :
    let Sim := yp - ym
    let t₀ := I₁ * U₂r + I₂ * U₁r
    let L₁ := Sim ^ 2 * U₂r + (Yr - Xr) * (ym + yp) * I₂
    let L₂ := Sim ^ 2 * U₁r + (Yr - Xr) * (ym + yp) * I₁
    let t_num := t₀ + c₁ ^ 2 * I₂ + c₂ ^ 2 * I₁
    let K_num := t_num ^ 2 + Sim * t_num * (Xr + Yr - 2 * c₁ * c₂) +
      Sim ^ 2 * ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂)
    L₁ * K_num =
      L₁ * (ym * yp * (Sim ^ 2 + (Yr - Xr) ^ 2) +
        (c₁ ^ 2 * I₂ + c₂ ^ 2 * I₁ - Sim * c₁ * c₂) ^ 2) +
        (L₁ * c₁ - Sim * t₀ * c₂) ^ 2 + (L₁ * L₂ - Sim ^ 2 * t₀ ^ 2) * c₂ ^ 2 := by
  intro Sim t₀ L₁ L₂ t_num K_num
  dsimp [Sim, t₀, L₁, L₂, t_num, K_num]
  have h_sub :
      (U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂ =
        Xr * Yr + ym * yp + c₁ ^ 2 * U₂r + c₂ ^ 2 * U₁r + c₁ ^ 2 * c₂ ^ 2 := by
    linear_combination h_re
  rw [h_sub, h_im]
  ring

private lemma kw_eps_scale_id (ε I₁ I₂ ym yp S α : ℝ) :
    (ε * I₁) * (ε * I₂) * ((ε * S) ^ 4 + α ^ 2 * (ε * (ym + yp)) ^ 2) +
        (ε * ym) * (ε * yp) * (ε * S) ^ 2 * ((ε * S) ^ 2 + α ^ 2) =
      ε ^ 4 * (I₁ * I₂ * (ε ^ 2 * S ^ 4 + α ^ 2 * (ym + yp) ^ 2) +
        ym * yp * S ^ 2 * (ε ^ 2 * S ^ 2 + α ^ 2)) := by
  ring

private lemma kw_eps_lhs_id (ε S u₁ u₂ I₁ I₂ α ym yp ϕe ψe τe : ℝ)
    (hϕ : ϕe = S ^ 2 * u₂ + α * (ym + yp) * I₂)
    (hψ : ψe = S ^ 2 * u₁ + α * (ym + yp) * I₁)
    (hτ : τe = I₁ * u₂ + I₂ * u₁) :
    ((ε * S) ^ 2 * u₂ + α * (ε * (ym + yp)) * (ε * I₂)) *
        ((ε * S) ^ 2 * u₁ + α * (ε * (ym + yp)) * (ε * I₁)) -
        (ε * S) ^ 2 * (ε * I₁ * u₂ + ε * I₂ * u₁) ^ 2 =
      ε ^ 4 * (ϕe * ψe - S ^ 2 * τe ^ 2) := by
  rw [hϕ, hψ, hτ]
  ring

private lemma kw_L1_pos {d s p₁ q₁ p₂ q₂ : ℝ}
    (hd : 0 < d) (hds : d < s)
    (hI₁ : 0 < -(s * p₁ + d * q₁)) (hI₂ : 0 < -(d * p₂ + s * q₂))
    (hSim : 0 < s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) :
    0 < (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) ^ 2 * (d * s - p₂ * q₂) +
      ((s ^ 2 - p₂ * q₁) - (d ^ 2 - p₁ * q₂)) *
        (-(d * (p₁ + q₂)) + s * (p₂ + q₁)) * (-(d * p₂ + s * q₂)) := by
  let I₁ : ℝ := -(s * p₁ + d * q₁)
  let I₂ : ℝ := -(d * p₂ + s * q₂)
  let ym : ℝ := -(d * (p₁ + q₂))
  let yp : ℝ := s * (p₂ + q₁)
  let Sim : ℝ := yp - ym
  have hI₁_pos : 0 < I₁ := hI₁
  have hI₂_pos : 0 < I₂ := hI₂
  have hSim_pos : 0 < Sim := hSim
  have hs_pos : 0 < s := lt_trans hd hds
  have hs2_d2_pos : 0 < s ^ 2 - d ^ 2 :=
    sub_pos.mpr (sq_lt_sq' (by linarith only [hd, hds]) hds)
  have hym_rel : (s ^ 2 - d ^ 2) * ym = d ^ 2 * Sim + d * s * (I₁ + I₂) := by
    dsimp [ym, Sim, yp, I₁, I₂]
    ring
  have hym_pos : 0 < ym := by
    have h_rhs : 0 < d ^ 2 * Sim + d * s * (I₁ + I₂) :=
      add_pos (mul_pos (sq_pos_of_pos hd) hSim_pos)
        (mul_pos (mul_pos hd hs_pos) (add_pos hI₁_pos hI₂_pos))
    rw [← hym_rel] at h_rhs
    exact pos_of_mul_pos_right h_rhs (le_of_lt hs2_d2_pos)
  have hyp_pos : 0 < yp := by linarith only [hym_pos, hSim_pos]
  let ϕ : ℝ → ℝ := fun ε =>
    Sim ^ 2 * (d * s - ε ^ 2 * (p₂ * q₂)) +
      ((s ^ 2 - d ^ 2) + ε ^ 2 * (p₁ * q₂ - p₂ * q₁)) * (ym + yp) * I₂
  let ψ : ℝ → ℝ := fun ε =>
    Sim ^ 2 * (d * s - ε ^ 2 * (p₁ * q₁)) +
      ((s ^ 2 - d ^ 2) + ε ^ 2 * (p₁ * q₂ - p₂ * q₁)) * (ym + yp) * I₁
  let τ₀ : ℝ → ℝ := fun ε =>
    I₁ * (d * s - ε ^ 2 * (p₂ * q₂)) + I₂ * (d * s - ε ^ 2 * (p₁ * q₁))
  have hϕ0 : 0 < ϕ 0 := by
    have h0_eq : ϕ 0 = Sim ^ 2 * (d * s) + (s ^ 2 - d ^ 2) * (ym + yp) * I₂ := by
      dsimp [ϕ]
      ring
    rw [h0_eq]
    have h1 : 0 < Sim ^ 2 * (d * s) := mul_pos (sq_pos_of_pos hSim_pos) (mul_pos hd hs_pos)
    have h2 : 0 ≤ (s ^ 2 - d ^ 2) * (ym + yp) * I₂ :=
      mul_nonneg (mul_nonneg (le_of_lt hs2_d2_pos) (by linarith only [hym_pos, hyp_pos]))
        (le_of_lt hI₂_pos)
    linarith only [h1, h2]
  have hϕ_cont : Continuous ϕ := by
    dsimp [ϕ]
    continuity
  by_contra h_le
  have hϕ1_le : ϕ 1 ≤ 0 := by
    have h1_le := not_lt.mp h_le
    have h1_eq : ϕ 1 =
        (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) ^ 2 * (d * s - p₂ * q₂) +
          ((s ^ 2 - p₂ * q₁) - (d ^ 2 - p₁ * q₂)) *
            (-(d * (p₁ + q₂)) + s * (p₂ + q₁)) * (-(d * p₂ + s * q₂)) := by
      dsimp [ϕ, Sim, ym, yp, I₂]
      ring
    linarith only [h1_le, h1_eq]
  obtain ⟨ε₀, hε₀_mem, hϕ_zero⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      hϕ_cont.continuousOn ⟨hϕ1_le, le_of_lt hϕ0⟩
  have hε₀_ne : ε₀ ≠ 0 := by
    rintro rfl
    linarith only [hϕ0, hϕ_zero]
  have hε₀_sq : 0 < ε₀ ^ 2 := sq_pos_iff.mpr hε₀_ne
  have h_eps := kw_disc_ring_id d s (ε₀ * p₁) (ε₀ * q₁) (ε₀ * p₂) (ε₀ * q₂)
  dsimp only at h_eps
  have h_eI1 : -(s * (ε₀ * p₁) + d * (ε₀ * q₁)) = ε₀ * I₁ := by dsimp [I₁]; ring
  have h_eI2 : -(d * (ε₀ * p₂) + s * (ε₀ * q₂)) = ε₀ * I₂ := by dsimp [I₂]; ring
  have h_eym : -(d * (ε₀ * p₁ + ε₀ * q₂)) = ε₀ * ym := by dsimp [ym]; ring
  have h_eyp : s * (ε₀ * p₂ + ε₀ * q₁) = ε₀ * yp := by dsimp [yp]; ring
  have h_eYX : (s ^ 2 - ε₀ * p₂ * (ε₀ * q₁)) - (d ^ 2 - ε₀ * p₁ * (ε₀ * q₂)) =
      (s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁) := by ring
  have h_eU1 : d * s - ε₀ * p₁ * (ε₀ * q₁) = d * s - ε₀ ^ 2 * (p₁ * q₁) := by ring
  have h_eU2 : d * s - ε₀ * p₂ * (ε₀ * q₂) = d * s - ε₀ ^ 2 * (p₂ * q₂) := by ring
  rw [h_eI1, h_eI2, h_eym, h_eyp, h_eYX, h_eU1, h_eU2] at h_eps
  have h_s1 : ε₀ * yp - ε₀ * ym = ε₀ * Sim := by dsimp [Sim]; ring
  have h_s2 : ε₀ * ym + ε₀ * yp = ε₀ * (ym + yp) := by ring
  rw [h_s1, h_s2] at h_eps
  have h_main_eps :
      ε₀ ^ 4 * (ϕ ε₀ * ψ ε₀ - Sim ^ 2 * (τ₀ ε₀) ^ 2) =
        ε₀ ^ 4 * (I₁ * I₂ * (ε₀ ^ 2 * Sim ^ 4 +
            ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2 * (ym + yp) ^ 2) +
          ym * yp * Sim ^ 2 * (ε₀ ^ 2 * Sim ^ 2 +
            ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2)) := by
    have h_lhs := kw_eps_lhs_id ε₀ Sim (d * s - ε₀ ^ 2 * (p₁ * q₁))
      (d * s - ε₀ ^ 2 * (p₂ * q₂)) I₁ I₂ ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁))
      ym yp (ϕ ε₀) (ψ ε₀) (τ₀ ε₀) rfl rfl rfl
    have h_rhs := kw_eps_scale_id ε₀ I₁ I₂ ym yp Sim
      ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁))
    exact h_lhs.symm.trans (h_eps.trans h_rhs)
  have h_eq4 : ϕ ε₀ * ψ ε₀ - Sim ^ 2 * (τ₀ ε₀) ^ 2 =
      I₁ * I₂ * (ε₀ ^ 2 * Sim ^ 4 +
          ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2 * (ym + yp) ^ 2) +
        ym * yp * Sim ^ 2 * (ε₀ ^ 2 * Sim ^ 2 +
          ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero 4 hε₀_ne) h_main_eps
  have h_pos_eps : 0 < ϕ ε₀ * ψ ε₀ - Sim ^ 2 * (τ₀ ε₀) ^ 2 := by
    rw [h_eq4]
    have h_s4 : 0 < ε₀ ^ 2 * Sim ^ 4 := mul_pos hε₀_sq (pow_pos hSim_pos 4)
    have h_sn : 0 ≤ ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2 * (ym + yp) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h_t1 : 0 < I₁ * I₂ * (ε₀ ^ 2 * Sim ^ 4 +
        ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2 * (ym + yp) ^ 2) :=
      mul_pos (mul_pos hI₁_pos hI₂_pos) (add_pos_of_pos_of_nonneg h_s4 h_sn)
    have h_t2 : 0 ≤ ym * yp * Sim ^ 2 * (ε₀ ^ 2 * Sim ^ 2 +
        ((s ^ 2 - d ^ 2) + ε₀ ^ 2 * (p₁ * q₂ - p₂ * q₁)) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hym_pos) (le_of_lt hyp_pos)) (sq_nonneg _))
        (add_nonneg (mul_nonneg (le_of_lt hε₀_sq) (sq_nonneg _)) (sq_nonneg _))
    linarith only [h_t1, h_t2]
  rw [hϕ_zero, zero_mul, zero_sub] at h_pos_eps
  linarith only [h_pos_eps, sq_nonneg (Sim * τ₀ ε₀)]

private lemma kw_poly_re_im (W₁ W₂ W₃ : ℂ) (t : ℝ) :
    (kallenWightmanPoly W₁ W₂ W₃ t).im =
        t * (W₁ + W₂ - W₃).im + (W₁.re * W₂.im + W₁.im * W₂.re) ∧
      (kallenWightmanPoly W₁ W₂ W₃ t).re =
        t ^ 2 + t * (W₁ + W₂ - W₃).re + (W₁.re * W₂.re - W₁.im * W₂.im) := by
  constructor
  · simp only [kallenWightmanPoly, sq, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [kallenWightmanPoly, sq, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma kw_sos_pos_from_ids (I₁ I₂ ym yp Sim U₁r U₂r Xr Yr L₁ L₂ t₀ c₁ c₂ d₁₂ t : ℝ)
    (hSim_eq : Sim = yp - ym)
    (hL₁_eq : L₁ = Sim ^ 2 * U₂r + (Yr - Xr) * (ym + yp) * I₂)
    (hL₂_eq : L₂ = Sim ^ 2 * U₁r + (Yr - Xr) * (ym + yp) * I₁)
    (ht₀_eq : t₀ = I₁ * U₂r + I₂ * U₁r)
    (h_re_id : U₁r * U₂r - I₁ * I₂ = Xr * Yr + ym * yp)
    (h_im_id : I₁ * U₂r + I₂ * U₁r = ym * Yr - yp * Xr)
    (h_disc : L₁ * L₂ - Sim ^ 2 * t₀ ^ 2 =
      I₁ * I₂ * (Sim ^ 4 + (Yr - Xr) ^ 2 * (ym + yp) ^ 2) +
        ym * yp * Sim ^ 2 * (Sim ^ 2 + (Yr - Xr) ^ 2))
    (hI₁_pos : 0 < I₁) (hI₂_pos : 0 < I₂) (hym_pos : 0 < ym) (hyp_pos : 0 < yp)
    (hSim_pos : 0 < Sim) (hL₁_pos : 0 < L₁) (hd₁₂ : -(c₁ * c₂) ≤ d₁₂) (ht : 0 < t)
    (h_sim_t : Sim * t = t₀ + c₁ ^ 2 * I₂ + c₂ ^ 2 * I₁) :
    0 < t ^ 2 + t * (Xr + Yr + 2 * d₁₂) + ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂) := by
  have h_t_mul : (-(2 * c₁ * c₂)) * t ≤ (2 * d₁₂) * t :=
    mul_le_mul_of_nonneg_right (by linarith only [hd₁₂]) (le_of_lt ht)
  have h_K_le :
      t ^ 2 + t * (Xr + Yr - 2 * c₁ * c₂) + ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂) ≤
        t ^ 2 + t * (Xr + Yr + 2 * d₁₂) + ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂) := by
    linarith only [h_t_mul]
  have h_scaled :
      Sim ^ 2 * (t ^ 2 + t * (Xr + Yr - 2 * c₁ * c₂) +
          ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂)) =
        (t₀ + c₁ ^ 2 * I₂ + c₂ ^ 2 * I₁) ^ 2 +
          Sim * (t₀ + c₁ ^ 2 * I₂ + c₂ ^ 2 * I₁) * (Xr + Yr - 2 * c₁ * c₂) +
          Sim ^ 2 * ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂) := by
    calc Sim ^ 2 * (t ^ 2 + t * (Xr + Yr - 2 * c₁ * c₂) +
          ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂))
      _ = (Sim * t) ^ 2 + Sim * (Sim * t) * (Xr + Yr - 2 * c₁ * c₂) +
            Sim ^ 2 * ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂) := by ring
      _ = _ := by rw [h_sim_t]
  have h_sos := kw_sos_split_id I₁ I₂ ym yp U₁r U₂r Xr Yr c₁ c₂ h_re_id h_im_id
  dsimp only at h_sos
  rw [← hSim_eq, ← ht₀_eq] at h_sos
  rw [← hL₁_eq, ← hL₂_eq] at h_sos
  rw [← h_scaled] at h_sos
  have h_disc_pos : 0 < L₁ * L₂ - Sim ^ 2 * t₀ ^ 2 := by
    rw [h_disc]
    have ht1 : 0 < I₁ * I₂ * (Sim ^ 4 + (Yr - Xr) ^ 2 * (ym + yp) ^ 2) :=
      mul_pos (mul_pos hI₁_pos hI₂_pos) (add_pos_of_pos_of_nonneg (pow_pos hSim_pos 4)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have ht2 : 0 ≤ ym * yp * Sim ^ 2 * (Sim ^ 2 + (Yr - Xr) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hym_pos) (le_of_lt hyp_pos))
        (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact add_pos_of_pos_of_nonneg ht1 ht2
  have h_prod_pos :
      0 < L₁ * (Sim ^ 2 * (t ^ 2 + t * (Xr + Yr - 2 * c₁ * c₂) +
        ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂))) := by
    rw [h_sos]
    have h_first : 0 < L₁ * (ym * yp * (Sim ^ 2 + (Yr - Xr) ^ 2)) :=
      mul_pos hL₁_pos (mul_pos (mul_pos hym_pos hyp_pos)
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hSim_pos) (sq_nonneg _)))
    have h_l1s : 0 ≤ L₁ * (c₁ ^ 2 * I₂ + c₂ ^ 2 * I₁ - Sim * c₁ * c₂) ^ 2 :=
      mul_nonneg (le_of_lt hL₁_pos) (sq_nonneg _)
    have h_sq2 : 0 ≤ (L₁ * c₁ - Sim * t₀ * c₂) ^ 2 := sq_nonneg _
    have h_last : 0 ≤ (L₁ * L₂ - Sim ^ 2 * t₀ ^ 2) * c₂ ^ 2 :=
      mul_nonneg (le_of_lt h_disc_pos) (sq_nonneg _)
    linarith only [h_first, h_l1s, h_sq2, h_last]
  have hK_scaled_pos :
      0 < Sim ^ 2 * (t ^ 2 + t * (Xr + Yr - 2 * c₁ * c₂) +
        ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂)) :=
    pos_of_mul_pos_right h_prod_pos (le_of_lt hL₁_pos)
  have hK_pos :
      0 < t ^ 2 + t * (Xr + Yr - 2 * c₁ * c₂) + ((U₁r + c₁ ^ 2) * (U₂r + c₂ ^ 2) - I₁ * I₂) :=
    pos_of_mul_pos_right hK_scaled_pos (sq_nonneg Sim)
  exact lt_of_lt_of_le hK_pos h_K_le

private lemma kw_real_frame_pos {d s p₁ q₁ p₂ q₂ c₁ c₂ d₁₂ t : ℝ}
    (hd : 0 < d) (hds : d < s) (hd₁₂ : -(c₁ * c₂) ≤ d₁₂) (ht : 0 < t)
    (hI₁ : 0 < -(s * p₁ + d * q₁)) (hI₂ : 0 < -(d * p₂ + s * q₂))
    (hSim : 0 < s * (p₂ + q₁) - (-(d * (p₁ + q₂))))
    (h_im0 :
      t * (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) -
        ((-(s * p₁ + d * q₁)) * (d * s - p₂ * q₂) + (-(d * p₂ + s * q₂)) * (d * s - p₁ * q₁) +
          c₁ ^ 2 * (-(d * p₂ + s * q₂)) + c₂ ^ 2 * (-(s * p₁ + d * q₁))) = 0) :
    0 < t ^ 2 + t * ((d ^ 2 - p₁ * q₂) + (s ^ 2 - p₂ * q₁) + 2 * d₁₂) +
      ((d * s - p₁ * q₁ + c₁ ^ 2) * (d * s - p₂ * q₂ + c₂ ^ 2) -
        (-(s * p₁ + d * q₁)) * (-(d * p₂ + s * q₂))) := by
  have hs_pos : 0 < s := lt_trans hd hds
  have hs2_d2_pos : 0 < s ^ 2 - d ^ 2 :=
    sub_pos.mpr (sq_lt_sq' (by linarith only [hd, hds]) hds)
  have hym_rel :
      (s ^ 2 - d ^ 2) * (-(d * (p₁ + q₂))) =
        d ^ 2 * (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) +
          d * s * (-(s * p₁ + d * q₁) + -(d * p₂ + s * q₂)) := by
    ring
  have hym_pos : 0 < -(d * (p₁ + q₂)) := by
    have h_rhs :
        0 < d ^ 2 * (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) +
          d * s * (-(s * p₁ + d * q₁) + -(d * p₂ + s * q₂)) :=
      add_pos (mul_pos (sq_pos_of_pos hd) hSim)
        (mul_pos (mul_pos hd hs_pos) (add_pos hI₁ hI₂))
    rw [← hym_rel] at h_rhs
    exact pos_of_mul_pos_right h_rhs (le_of_lt hs2_d2_pos)
  have hyp_pos : 0 < s * (p₂ + q₁) := by linarith only [hym_pos, hSim]
  have hL₁_pos :
      0 < (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) ^ 2 * (d * s - p₂ * q₂) +
        ((s ^ 2 - p₂ * q₁) - (d ^ 2 - p₁ * q₂)) *
          (-(d * (p₁ + q₂)) + s * (p₂ + q₁)) * (-(d * p₂ + s * q₂)) :=
    kw_L1_pos hd hds hI₁ hI₂ hSim
  have h_disc := kw_disc_ring_id d s p₁ q₁ p₂ q₂
  dsimp only at h_disc
  have h_sim_t :
      (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) * t =
        (-(s * p₁ + d * q₁) * (d * s - p₂ * q₂) + -(d * p₂ + s * q₂) * (d * s - p₁ * q₁)) +
          c₁ ^ 2 * (-(d * p₂ + s * q₂)) + c₂ ^ 2 * (-(s * p₁ + d * q₁)) := by
    linarith only [h_im0]
  exact kw_sos_pos_from_ids (-(s * p₁ + d * q₁)) (-(d * p₂ + s * q₂))
    (-(d * (p₁ + q₂))) (s * (p₂ + q₁)) (s * (p₂ + q₁) - (-(d * (p₁ + q₂))))
    (d * s - p₁ * q₁) (d * s - p₂ * q₂) (d ^ 2 - p₁ * q₂) (s ^ 2 - p₂ * q₁)
    ((s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) ^ 2 * (d * s - p₂ * q₂) +
      ((s ^ 2 - p₂ * q₁) - (d ^ 2 - p₁ * q₂)) *
        (-(d * (p₁ + q₂)) + s * (p₂ + q₁)) * (-(d * p₂ + s * q₂)))
    ((s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) ^ 2 * (d * s - p₁ * q₁) +
      ((s ^ 2 - p₂ * q₁) - (d ^ 2 - p₁ * q₂)) *
        (-(d * (p₁ + q₂)) + s * (p₂ + q₁)) * (-(s * p₁ + d * q₁)))
    (-(s * p₁ + d * q₁) * (d * s - p₂ * q₂) + -(d * p₂ + s * q₂) * (d * s - p₁ * q₁))
    c₁ c₂ d₁₂ t rfl rfl rfl rfl (by ring) (by ring) h_disc
    hI₁ hI₂ hym_pos hyp_pos hSim hL₁_pos hd₁₂ ht h_sim_t

private lemma kw_symmetric_frame_pos {d s p₁ q₁ p₂ q₂ c₁ c₂ d₁₂ t : ℝ}
    {W₁ W₂ W₃ : ℂ}
    (hd : 0 < d) (hds : d < s) (hd₁₂ : -(c₁ * c₂) ≤ d₁₂) (ht : 0 < t)
    (hI₁ : 0 < -(s * p₁ + d * q₁)) (hI₂ : 0 < -(d * p₂ + s * q₂))
    (hSim : 0 < s * (p₂ + q₁) - (-(d * (p₁ + q₂))))
    (hW₁ : W₁ = -(((d : ℂ) + (p₁ : ℂ) * Complex.I) * ((s : ℂ) + (q₁ : ℂ) * Complex.I) +
      (c₁ : ℂ) ^ 2))
    (hW₂ : W₂ = -(((s : ℂ) + (p₂ : ℂ) * Complex.I) * ((d : ℂ) + (q₂ : ℂ) * Complex.I) +
      (c₂ : ℂ) ^ 2))
    (hW₃ : W₃ = -((((d : ℂ) + (p₁ : ℂ) * Complex.I) + ((s : ℂ) + (p₂ : ℂ) * Complex.I)) *
        (((s : ℂ) + (q₁ : ℂ) * Complex.I) + ((d : ℂ) + (q₂ : ℂ) * Complex.I)) +
      (c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2 + 2 * (d₁₂ : ℂ)))
    (h_im0 : (kallenWightmanPoly W₁ W₂ W₃ t).im = 0) :
    0 < (kallenWightmanPoly W₁ W₂ W₃ t).re := by
  have h_re_im := kw_poly_re_im W₁ W₂ W₃ t
  have hW₁_re : W₁.re = -(d * s - p₁ * q₁ + c₁ ^ 2) := by
    rw [hW₁]
    simp [sq]
  have hW₁_im : W₁.im = -(s * p₁ + d * q₁) := by
    rw [hW₁]
    simp [sq]
    ring
  have hW₂_re : W₂.re = -(d * s - p₂ * q₂ + c₂ ^ 2) := by
    rw [hW₂]
    simp [sq]
    ring
  have hW₂_im : W₂.im = -(d * p₂ + s * q₂) := by
    rw [hW₂]
    simp [sq]
    ring
  have hS_eq :
      W₁ + W₂ - W₃ =
        ((d : ℂ) + (p₁ : ℂ) * Complex.I) * ((d : ℂ) + (q₂ : ℂ) * Complex.I) +
          ((s : ℂ) + (p₂ : ℂ) * Complex.I) * ((s : ℂ) + (q₁ : ℂ) * Complex.I) + 2 * (d₁₂ : ℂ) := by
    rw [hW₁, hW₂, hW₃]
    ring
  have hS_re : (W₁ + W₂ - W₃).re = (d ^ 2 - p₁ * q₂) + (s ^ 2 - p₂ * q₁) + 2 * d₁₂ := by
    rw [hS_eq]
    simp
    ring
  have hS_im : (W₁ + W₂ - W₃).im = s * (p₂ + q₁) - (-(d * (p₁ + q₂))) := by
    rw [hS_eq]
    simp
    ring
  rw [hW₁_re, hW₁_im, hW₂_re, hW₂_im, hS_re, hS_im] at h_re_im
  have h_im0' :
      t * (s * (p₂ + q₁) - (-(d * (p₁ + q₂)))) -
        ((-(s * p₁ + d * q₁)) * (d * s - p₂ * q₂) + (-(d * p₂ + s * q₂)) * (d * s - p₁ * q₁) +
          c₁ ^ 2 * (-(d * p₂ + s * q₂)) + c₂ ^ 2 * (-(s * p₁ + d * q₁))) = 0 := by
    linarith only [h_im0, h_re_im.1]
  have h_real := kw_real_frame_pos hd hds hd₁₂ ht hI₁ hI₂ hSim h_im0'
  linarith only [h_real, h_re_im.2]

private lemma eq_zero_of_orthog_timelike_sq_zero {v u : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone) (hvu : minkowskiInner v u = 0)
    (hvv : minkowskiInner v v = 0) :
    v = 0 := by
  have hu0 : 0 < u 0 := hu.1
  have huu : 0 < minkowskiInner u u := hu.2
  rw [minkowskiInner_explicit] at huu hvu hvv
  have hv0 : v 0 = 0 := by
    by_contra hv0_ne
    have hcs := cauchy_schwarz_3 (v 1) (v 2) (v 3) (u 1) (u 2) (u 3)
    have h_eq : v 0 * u 0 = v 1 * u 1 + v 2 * u 2 + v 3 * u 3 := by linarith [hvu]
    have h_vsq : v 0 ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by linarith [hvv]
    have h_le : v 0 ^ 2 * u 0 ^ 2 ≤ v 0 ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      calc v 0 ^ 2 * u 0 ^ 2
        _ = (v 1 * u 1 + v 2 * u 2 + v 3 * u 3) ^ 2 := by rw [← h_eq]; ring
        _ ≤ (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := hcs
        _ = v 0 ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by rw [h_vsq]
    have h_u_le : u 0 ^ 2 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 :=
      le_of_mul_le_mul_left h_le (sq_pos_iff.mpr hv0_ne)
    linarith [huu]
  rw [hv0] at hvv
  ext k
  fin_cases k <;> simp [hv0] <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private lemma orthog_timelike_cauchy_schwarz {v₁ v₂ u : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone) (hv₁ : minkowskiInner v₁ u = 0)
    (hv₂ : minkowskiInner v₂ u = 0) :
    -(Real.sqrt (-minkowskiInner v₁ v₁) * Real.sqrt (-minkowskiInner v₂ v₂)) ≤
      -minkowskiInner v₁ v₂ := by
  let c₁ : ℝ := Real.sqrt (-minkowskiInner v₁ v₁)
  let c₂ : ℝ := Real.sqrt (-minkowskiInner v₂ v₂)
  let d₁₂ : ℝ := -minkowskiInner v₁ v₂
  have hv₁_np : minkowskiInner v₁ v₁ ≤ 0 := minkowski_orthog_timelike_nonpos hu hv₁
  have hv₂_np : minkowskiInner v₂ v₂ ≤ 0 := minkowski_orthog_timelike_nonpos hu hv₂
  have hc₁_sq : c₁ ^ 2 = -minkowskiInner v₁ v₁ := Real.sq_sqrt (by linarith [hv₁_np])
  have hc₂_sq : c₂ ^ 2 = -minkowskiInner v₂ v₂ := Real.sq_sqrt (by linarith [hv₂_np])
  by_cases hc10 : c₁ = 0
  · have hv₁_sq0 : minkowskiInner v₁ v₁ = 0 := by nlinarith [hc₁_sq, hc10]
    have hv₁_zero : v₁ = 0 := eq_zero_of_orthog_timelike_sq_zero hu hv₁ hv₁_sq0
    have hd_zero : d₁₂ = 0 := by
      dsimp [d₁₂]
      rw [hv₁_zero, minkowskiInner_explicit]
      simp
    simp only [c₁, d₁₂] at hc10 hd_zero ⊢
    rw [hc10, zero_mul, neg_zero, hd_zero]
  · by_cases hc20 : c₂ = 0
    · have hv₂_sq0 : minkowskiInner v₂ v₂ = 0 := by nlinarith [hc₂_sq, hc20]
      have hv₂_zero : v₂ = 0 := eq_zero_of_orthog_timelike_sq_zero hu hv₂ hv₂_sq0
      have hd_zero : d₁₂ = 0 := by
        dsimp [d₁₂]
        rw [hv₂_zero, minkowskiInner_explicit]
        simp
      simp only [c₂, d₁₂] at hc20 hd_zero ⊢
      rw [hc20, mul_zero, neg_zero, hd_zero]
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hc10)
      have hc₂_pos : 0 < c₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hc20)
      let w : Fin 4 → ℝ := c₂ • v₁ + c₁ • v₂
      have hw_u : minkowskiInner w u = 0 := by
        dsimp [w]
        rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left, hv₁, hv₂]
        ring
      have hw_np : minkowskiInner w w ≤ 0 := minkowski_orthog_timelike_nonpos hu hw_u
      have hw_exp : minkowskiInner w w = -2 * c₁ * c₂ * (d₁₂ + c₁ * c₂) := by
        have hv1_eq : minkowskiInner v₁ v₁ = -(c₁ ^ 2) := by linarith only [hc₁_sq]
        have hv2_eq : minkowskiInner v₂ v₂ = -(c₂ ^ 2) := by linarith only [hc₂_sq]
        have hv12_eq : minkowskiInner v₁ v₂ = -d₁₂ := by dsimp [d₁₂]; ring
        have hv21_eq : minkowskiInner v₂ v₁ = -d₁₂ := by rw [minkowskiInner_comm]; exact hv12_eq
        dsimp [w]
        simp only [minkowskiInner_add_left, minkowskiInner_add_right,
          minkowskiInner_smul_left, minkowskiInner_smul_right,
          hv1_eq, hv2_eq, hv12_eq, hv21_eq]
        ring
      rw [hw_exp] at hw_np
      have h_mul_nn : 0 ≤ (c₁ * c₂) * (d₁₂ + c₁ * c₂) := by linarith only [hw_np]
      have h_sum_nn : 0 ≤ d₁₂ + c₁ * c₂ :=
        nonneg_of_mul_nonneg_right h_mul_nn (mul_pos hc₁_pos hc₂_pos)
      change -(c₁ * c₂) ≤ d₁₂
      linarith only [h_sum_nn]

private lemma minkowskiInner_proj_ortho_fst {x e₀ e₁ : Fin 4 → ℝ}
    (he₀ : minkowskiInner e₀ e₀ = 1) (he₀₁ : minkowskiInner e₀ e₁ = 0) :
    minkowskiInner (x - minkowskiInner x e₀ • e₀ - (-minkowskiInner x e₁) • e₁) e₀ = 0 := by
  rw [minkowskiInner_sub_left, minkowskiInner_sub_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_comm e₁ e₀, he₀₁, he₀]
  ring

private lemma minkowskiInner_proj_ortho_snd {x e₀ e₁ : Fin 4 → ℝ}
    (he₁ : minkowskiInner e₁ e₁ = -1) (he₀₁ : minkowskiInner e₀ e₁ = 0) :
    minkowskiInner (x - minkowskiInner x e₀ • e₀ - (-minkowskiInner x e₁) • e₁) e₁ = 0 := by
  rw [minkowskiInner_sub_left, minkowskiInner_sub_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, he₀₁, he₁]
  ring

private lemma minkowskiInner_onb_pair {e₀ e₁ v₁ v₂ : Fin 4 → ℝ} (α₁ β₁ α₂ β₂ : ℝ)
    (he₀ : minkowskiInner e₀ e₀ = 1) (he₁ : minkowskiInner e₁ e₁ = -1)
    (he₀₁ : minkowskiInner e₀ e₁ = 0)
    (hv₁₀ : minkowskiInner v₁ e₀ = 0) (hv₁₁ : minkowskiInner v₁ e₁ = 0)
    (hv₂₀ : minkowskiInner v₂ e₀ = 0) (hv₂₁ : minkowskiInner v₂ e₁ = 0) :
    minkowskiInner (α₁ • e₀ + β₁ • e₁ + v₁) (α₂ • e₀ + β₂ • e₁ + v₂) =
      α₁ * α₂ - β₁ * β₂ + minkowskiInner v₁ v₂ := by
  have he₁₀ : minkowskiInner e₁ e₀ = 0 := by rw [minkowskiInner_comm]; exact he₀₁
  have hv₀₂ : minkowskiInner e₀ v₂ = 0 := by rw [minkowskiInner_comm]; exact hv₂₀
  have hv₁₂ : minkowskiInner e₁ v₂ = 0 := by rw [minkowskiInner_comm]; exact hv₂₁
  simp only [minkowskiInner_add_left, minkowskiInner_add_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right,
    he₀, he₁, he₀₁, he₁₀, hv₁₀, hv₁₁, hv₀₂, hv₁₂]
  ring

private lemma minkowskiInner_onb_vec {e₀ e₁ v : Fin 4 → ℝ} (α₁ β₁ α₂ β₂ : ℝ)
    (he₀ : minkowskiInner e₀ e₀ = 1) (he₁ : minkowskiInner e₁ e₁ = -1)
    (he₀₁ : minkowskiInner e₀ e₁ = 0)
    (hv₀ : minkowskiInner v e₀ = 0) (hv₁ : minkowskiInner v e₁ = 0) :
    minkowskiInner (α₁ • e₀ + β₁ • e₁ + v) (α₂ • e₀ + β₂ • e₁) = α₁ * α₂ - β₁ * β₂ := by
  have he₁₀ : minkowskiInner e₁ e₀ = 0 := by rw [minkowskiInner_comm]; exact he₀₁
  simp only [minkowskiInner_add_left, minkowskiInner_add_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right,
    he₀, he₁, he₀₁, he₁₀, hv₀, hv₁]
  ring

theorem forward_tube_three_kw_obstruction {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 3)
    (hI₁ : 0 < (complexMinkowskiSq (z 0 - z 1)).im)
    (hI₂ : 0 < (complexMinkowskiSq (z 1 - z 2)).im)
    (hSim : 0 < (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
      complexMinkowskiSq (z 0 - z 2)).im)
    {t : ℝ} (ht : 0 < t) :
    kallenWightmanPoly (complexMinkowskiSq (z 0 - z 1)) (complexMinkowskiSq (z 1 - z 2))
      (complexMinkowskiSq (z 0 - z 2)) t ∉ nonposRealRay := by
  let η₁ : Fin 4 → ℂ := z 0 - z 1
  let η₂ : Fin 4 → ℂ := z 1 - z 2
  have hη₁_cone : (fun k => -(η₁ k).im) ∈ forward_light_cone := hz 0 (by decide)
  have hη₂_cone : (fun k => -(η₂ k).im) ∈ forward_light_cone := hz 1 (by decide)
  let r : ℝ := Real.sqrt (Real.sqrt
    (minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) /
     minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im)))
  have hq₁_pos : 0 < minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im) := hη₁_cone.2
  have hq₂_pos : 0 < minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) := hη₂_cone.2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hq₂_pos hq₁_pos))
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr4 : r ^ 4 =
      minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) /
      minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im) := by
    have h_div_nn : 0 ≤ minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) /
        minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im) :=
      div_nonneg (le_of_lt hq₂_pos) (le_of_lt hq₁_pos)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) /
            minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im))) ^ 2 := by
          rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = _ := Real.sq_sqrt h_div_nn
  let ηt₁ : Fin 4 → ℂ := (r : ℂ) • η₁
  let ηt₂ : Fin 4 → ℂ := (r⁻¹ : ℂ) • η₂
  let x₁ : Fin 4 → ℝ := fun k => (ηt₁ k).re
  let y₁ : Fin 4 → ℝ := fun k => -(ηt₁ k).im
  let x₂ : Fin 4 → ℝ := fun k => (ηt₂ k).re
  let y₂ : Fin 4 → ℝ := fun k => -(ηt₂ k).im
  have hy₁_eq : y₁ = r • (fun k => -(η₁ k).im) := by
    ext k
    simp [y₁, ηt₁]
  have hy₂_eq : y₂ = r⁻¹ • (fun k => -(η₂ k).im) := by
    ext k
    simp [y₂, ηt₂]
  have hy₁_cone : y₁ ∈ forward_light_cone := hy₁_eq ▸ forward_light_cone_smul_pos hr_pos hη₁_cone
  have hy₂_cone : y₂ ∈ forward_light_cone :=
    hy₂_eq ▸ forward_light_cone_smul_pos (inv_pos.mpr hr_pos) hη₂_cone
  have hy_norm_eq : minkowskiInner y₁ y₁ = minkowskiInner y₂ y₂ := by
    have h1 : minkowskiInner y₁ y₁ =
        r ^ 2 * minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im) := by
      rw [hy₁_eq, minkowskiInner_smul_left, minkowskiInner_smul_right]
      ring
    have h2 : minkowskiInner y₂ y₂ =
        (r⁻¹) ^ 2 * minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) := by
      rw [hy₂_eq, minkowskiInner_smul_left, minkowskiInner_smul_right]
      ring
    have h_cross :
        minkowskiInner (fun k => -(η₂ k).im) (fun k => -(η₂ k).im) =
          r ^ 4 * minkowskiInner (fun k => -(η₁ k).im) (fun k => -(η₁ k).im) := by
      rw [hr4, div_mul_cancel₀ _ (ne_of_gt hq₁_pos)]
    rw [h1, h2, h_cross]
    field_simp [hr_ne]
  have hW₁_scale : complexMinkowskiSq ηt₁ = ((r ^ 2 : ℝ) : ℂ) * complexMinkowskiSq η₁ := by
    rw [show ηt₁ = (r : ℂ) • η₁ from rfl, complexMinkowskiSq_smul]
    push_cast
    ring
  have hW₂_scale : complexMinkowskiSq ηt₂ = ((r⁻¹ ^ 2 : ℝ) : ℂ) * complexMinkowskiSq η₂ := by
    rw [show ηt₂ = (r⁻¹ : ℂ) • η₂ from rfl, complexMinkowskiSq_smul]
    push_cast
    ring
  have h_bilin_eq : complexMinkowskiBilin ηt₁ ηt₂ = complexMinkowskiBilin η₁ η₂ := by
    rw [complexMinkowskiBilin_explicit, complexMinkowskiBilin_explicit]
    simp only [ηt₁, ηt₂, Pi.smul_apply, smul_eq_mul]
    have h_rc : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by
      norm_cast
      exact mul_inv_cancel₀ hr_ne
    calc
        (r : ℂ) * η₁ 0 * ((r⁻¹ : ℂ) * η₂ 0) - (r : ℂ) * η₁ 1 * ((r⁻¹ : ℂ) * η₂ 1) -
          (r : ℂ) * η₁ 2 * ((r⁻¹ : ℂ) * η₂ 2) - (r : ℂ) * η₁ 3 * ((r⁻¹ : ℂ) * η₂ 3)
      _ = ((r : ℂ) * (r⁻¹ : ℂ)) *
            (η₁ 0 * η₂ 0 - η₁ 1 * η₂ 1 - η₁ 2 * η₂ 2 - η₁ 3 * η₂ 3) := by ring
      _ = _ := by rw [h_rc, one_mul]
  have h_sum_diff_eq :
      complexMinkowskiSq ηt₁ + complexMinkowskiSq ηt₂ - complexMinkowskiSq (ηt₁ + ηt₂) =
        complexMinkowskiSq η₁ + complexMinkowskiSq η₂ - complexMinkowskiSq (z 0 - z 2) := by
    have h02 : z 0 - z 2 = η₁ + η₂ := by
      ext k
      simp only [η₁, η₂, Pi.add_apply, Pi.sub_apply]
      ring
    rw [h02, complexMinkowskiSq_add, complexMinkowskiSq_add, h_bilin_eq]
    ring
  have h_prod_eq : complexMinkowskiSq ηt₁ * complexMinkowskiSq ηt₂ =
      complexMinkowskiSq η₁ * complexMinkowskiSq η₂ := by
    rw [hW₁_scale, hW₂_scale]
    have h_rr : ((r ^ 2 : ℝ) : ℂ) * ((r⁻¹ ^ 2 : ℝ) : ℂ) = 1 := by
      norm_cast
      field_simp [hr_ne]
    calc ((r ^ 2 : ℝ) : ℂ) * complexMinkowskiSq η₁ * (((r⁻¹ ^ 2 : ℝ) : ℂ) * complexMinkowskiSq η₂)
      _ = (((r ^ 2 : ℝ) : ℂ) * ((r⁻¹ ^ 2 : ℝ) : ℂ)) *
            (complexMinkowskiSq η₁ * complexMinkowskiSq η₂) := by ring
      _ = complexMinkowskiSq η₁ * complexMinkowskiSq η₂ := by rw [h_rr, one_mul]
  have h_poly_eq :
      kallenWightmanPoly (complexMinkowskiSq ηt₁) (complexMinkowskiSq ηt₂)
          (complexMinkowskiSq (ηt₁ + ηt₂)) t =
        kallenWightmanPoly (complexMinkowskiSq (z 0 - z 1)) (complexMinkowskiSq (z 1 - z 2))
          (complexMinkowskiSq (z 0 - z 2)) t := by
    dsimp [kallenWightmanPoly]
    rw [h_sum_diff_eq, h_prod_eq]
  rw [← h_poly_eq]
  have hIt₁ : 0 < (complexMinkowskiSq ηt₁).im := by
    rw [hW₁_scale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (sq_pos_of_pos hr_pos) hI₁
  have hIt₂ : 0 < (complexMinkowskiSq ηt₂).im := by
    rw [hW₂_scale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hr_pos)) hI₂
  have hSimt :
      0 < (complexMinkowskiSq ηt₁ + complexMinkowskiSq ηt₂ -
        complexMinkowskiSq (ηt₁ + ηt₂)).im := by
    rw [h_sum_diff_eq]
    exact hSim
  let yp_v : Fin 4 → ℝ := y₁ + y₂
  let ym_v : Fin 4 → ℝ := y₁ - y₂
  have hyp_cone : yp_v ∈ forward_light_cone := forward_light_cone_add hy₁_cone hy₂_cone
  have hyp_ym_orthog : minkowskiInner ym_v yp_v = 0 := by
    dsimp [ym_v, yp_v]
    rw [minkowskiInner_sub_left, minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_comm y₂ y₁, hy_norm_eq]
    ring
  have hym_np : minkowskiInner ym_v ym_v ≤ 0 :=
    minkowski_orthog_timelike_nonpos hyp_cone hyp_ym_orthog
  have hym_neg : minkowskiInner ym_v ym_v < 0 := by
    refine lt_of_le_of_ne hym_np ?_
    intro h_eq0
    have hym_zero : ym_v = 0 := eq_zero_of_orthog_timelike_sq_zero hyp_cone hyp_ym_orthog h_eq0
    have hy_eq : y₁ = y₂ := sub_eq_zero.mp hym_zero
    have h_dec1 := complexMinkowskiSq_re_im_decomp ηt₁
    have h_dec2 := complexMinkowskiSq_re_im_decomp ηt₂
    have h_dec3 := complexMinkowskiSq_re_im_decomp (ηt₁ + ηt₂)
    have him_sum : (complexMinkowskiSq (ηt₁ + ηt₂)).im =
        -2 * minkowskiInner (x₁ + x₂) (y₁ + y₂) := by
      have hx_eq : (fun k => ((ηt₁ + ηt₂) k).re) = x₁ + x₂ := rfl
      have hy_eq_s : (fun k => -((ηt₁ + ηt₂) k).im) = y₁ + y₂ := by
        ext k
        simp only [y₁, y₂, Pi.add_apply, Complex.add_im]
        ring
      have h_tmp := h_dec3.2
      rw [hx_eq, hy_eq_s] at h_tmp
      exact h_tmp
    have h_im_rel :
        (complexMinkowskiSq ηt₁ + complexMinkowskiSq ηt₂ -
          complexMinkowskiSq (ηt₁ + ηt₂)).im =
          2 * minkowskiInner x₁ y₂ + 2 * minkowskiInner x₂ y₁ := by
      rw [Complex.sub_im, Complex.add_im, h_dec1.2, h_dec2.2, him_sum,
        minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right]
      dsimp [x₁, x₂, y₁, y₂]
      ring
    rw [h_im_rel, ← hy_eq] at hSimt
    have h1_im : (complexMinkowskiSq ηt₁).im = -2 * minkowskiInner x₁ y₁ := h_dec1.2
    have h2_im : (complexMinkowskiSq ηt₂).im = -2 * minkowskiInner x₂ y₂ := h_dec2.2
    rw [← hy_eq] at h2_im
    linarith only [hIt₁, hIt₂, h1_im, h2_im, hSimt]
  let a : ℝ := Real.sqrt (minkowskiInner yp_v yp_v)
  let b : ℝ := Real.sqrt (-minkowskiInner ym_v ym_v)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hyp_cone.2
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith [hym_neg])
  have ha_sq : a ^ 2 = minkowskiInner yp_v yp_v := Real.sq_sqrt (le_of_lt hyp_cone.2)
  have hb_sq : b ^ 2 = -minkowskiInner ym_v ym_v := Real.sq_sqrt (by linarith [hym_neg])
  have hab_diff : a ^ 2 - b ^ 2 = 4 * minkowskiInner y₁ y₁ := by
    rw [ha_sq, hb_sq]
    dsimp [yp_v, ym_v]
    rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right,
      hy_norm_eq]
    ring
  have hb_lt_a : b < a := by
    have h_sq_lt : b ^ 2 < a ^ 2 := by linarith [hab_diff, hy₁_cone.2]
    nlinarith [ha_pos, hb_pos]
  let e₀ : Fin 4 → ℝ := a⁻¹ • yp_v
  let e₁ : Fin 4 → ℝ := b⁻¹ • ym_v
  have he₀_cone : e₀ ∈ forward_light_cone :=
    forward_light_cone_smul_pos (inv_pos.mpr ha_pos) hyp_cone
  have he₀_sq : minkowskiInner e₀ e₀ = 1 := by
    dsimp [e₀]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, ← ha_sq]
    field_simp [ne_of_gt ha_pos]
  have he₁_sq : minkowskiInner e₁ e₁ = -1 := by
    dsimp [e₁]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right,
      show minkowskiInner ym_v ym_v = -(b ^ 2) by linarith [hb_sq]]
    field_simp [ne_of_gt hb_pos]
  have he₀₁ : minkowskiInner e₀ e₁ = 0 := by
    dsimp [e₀, e₁]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_comm yp_v ym_v,
      hyp_ym_orthog]
    ring
  let C : ℝ := a / 2
  let V : ℝ := b / 2
  let d : ℝ := C - V
  let s : ℝ := C + V
  have hd_pos : 0 < d := by dsimp [d, C, V]; linarith only [hb_lt_a]
  have hds : d < s := by dsimp [d, s, C, V]; linarith only [hb_pos]
  let α₁ : ℝ := minkowskiInner x₁ e₀
  let β₁ : ℝ := -minkowskiInner x₁ e₁
  let α₂ : ℝ := minkowskiInner x₂ e₀
  let β₂ : ℝ := -minkowskiInner x₂ e₁
  let v₁ : Fin 4 → ℝ := x₁ - α₁ • e₀ - β₁ • e₁
  let v₂ : Fin 4 → ℝ := x₂ - α₂ • e₀ - β₂ • e₁
  have hv₁_e₀ : minkowskiInner v₁ e₀ = 0 := minkowskiInner_proj_ortho_fst he₀_sq he₀₁
  have hv₂_e₀ : minkowskiInner v₂ e₀ = 0 := minkowskiInner_proj_ortho_fst he₀_sq he₀₁
  let p₁ : ℝ := α₁ - β₁
  let q₁ : ℝ := α₁ + β₁
  let p₂ : ℝ := α₂ - β₂
  let q₂ : ℝ := α₂ + β₂
  let c₁ : ℝ := Real.sqrt (-minkowskiInner v₁ v₁)
  let c₂ : ℝ := Real.sqrt (-minkowskiInner v₂ v₂)
  let d₁₂ : ℝ := -minkowskiInner v₁ v₂
  have hd₁₂ : -(c₁ * c₂) ≤ d₁₂ := orthog_timelike_cauchy_schwarz he₀_cone hv₁_e₀ hv₂_e₀
  have hv₁_np : minkowskiInner v₁ v₁ ≤ 0 := minkowski_orthog_timelike_nonpos he₀_cone hv₁_e₀
  have hv₂_np : minkowskiInner v₂ v₂ ≤ 0 := minkowski_orthog_timelike_nonpos he₀_cone hv₂_e₀
  have hc₁_sq : c₁ ^ 2 = -minkowskiInner v₁ v₁ := Real.sq_sqrt (by linarith only [hv₁_np])
  have hc₂_sq : c₂ ^ 2 = -minkowskiInner v₂ v₂ := Real.sq_sqrt (by linarith only [hv₂_np])
  have hy₁_decomp : y₁ = C • e₀ + V • e₁ := by
    ext k
    simp only [C, V, e₀, e₁, yp_v, ym_v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    field_simp [ha_ne, hb_ne]
    ring
  have hy₂_decomp : y₂ = C • e₀ - V • e₁ := by
    ext k
    simp only [C, V, e₀, e₁, yp_v, ym_v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    field_simp [ha_ne, hb_ne]
    ring
  have hx₁_decomp : x₁ = α₁ • e₀ + β₁ • e₁ + v₁ := by
    ext k
    simp only [v₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx₂_decomp : x₂ = α₂ • e₀ + β₂ • e₁ + v₂ := by
    ext k
    simp only [v₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv₁_e₁ : minkowskiInner v₁ e₁ = 0 := minkowskiInner_proj_ortho_snd he₁_sq he₀₁
  have hv₂_e₁ : minkowskiInner v₂ e₁ = 0 := minkowskiInner_proj_ortho_snd he₁_sq he₀₁
  let A₁ : ℂ := (d : ℂ) + (p₁ : ℂ) * Complex.I
  let B₁ : ℂ := (s : ℂ) + (q₁ : ℂ) * Complex.I
  let A₂ : ℂ := (s : ℂ) + (p₂ : ℂ) * Complex.I
  let B₂ : ℂ := (d : ℂ) + (q₂ : ℂ) * Complex.I
  have h00 : minkowskiInner (0 : Fin 4 → ℝ) e₀ = 0 := minkowskiInner_zero_left e₀
  have h01' : minkowskiInner (0 : Fin 4 → ℝ) e₁ = 0 := minkowskiInner_zero_left e₁
  have hW₁_eq : complexMinkowskiSq ηt₁ = -(A₁ * B₁ + (c₁ : ℂ) ^ 2) := by
    have h_dec := complexMinkowskiSq_re_im_decomp ηt₁
    have hy1_sq : minkowskiInner y₁ y₁ = d * s := by
      have hy1_zero : y₁ = C • e₀ + V • e₁ + (0 : Fin 4 → ℝ) := by rw [hy₁_decomp, add_zero]
      rw [hy1_zero,
        minkowskiInner_onb_pair C V C V he₀_sq he₁_sq he₀₁ h00 h01' h00 h01',
        minkowskiInner_zero_left]
      dsimp [d, s]
      ring
    have hx1_sq : minkowskiInner x₁ x₁ = α₁ ^ 2 - β₁ ^ 2 - c₁ ^ 2 := by
      have hv1_eq : minkowskiInner v₁ v₁ = -(c₁ ^ 2) := by linarith only [hc₁_sq]
      rw [hx₁_decomp,
        minkowskiInner_onb_pair α₁ β₁ α₁ β₁ he₀_sq he₁_sq he₀₁ hv₁_e₀ hv₁_e₁ hv₁_e₀ hv₁_e₁,
        hv1_eq]
      ring
    have hx1_y1 : minkowskiInner x₁ y₁ = α₁ * C - β₁ * V := by
      rw [hx₁_decomp, hy₁_decomp,
        minkowskiInner_onb_vec α₁ β₁ C V he₀_sq he₁_sq he₀₁ hv₁_e₀ hv₁_e₁]
    apply Complex.ext
    · rw [h_dec.1, hx1_sq, hy1_sq]
      simp [A₁, B₁, Complex.neg_re, Complex.add_re, Complex.mul_re, sq]
      dsimp [p₁, q₁]
      ring
    · rw [h_dec.2, hx1_y1]
      simp [A₁, B₁, Complex.neg_im, Complex.add_im, Complex.mul_im, sq]
      dsimp [s, d, p₁, q₁]
      ring
  have hW₂_eq : complexMinkowskiSq ηt₂ = -(A₂ * B₂ + (c₂ : ℂ) ^ 2) := by
    have h_dec := complexMinkowskiSq_re_im_decomp ηt₂
    have hy2' : y₂ = C • e₀ + (-V) • e₁ := by rw [hy₂_decomp, neg_smul, sub_eq_add_neg]
    have hy2_sq : minkowskiInner y₂ y₂ = d * s := by
      have hy2_zero : y₂ = C • e₀ + (-V) • e₁ + (0 : Fin 4 → ℝ) := by rw [hy2', add_zero]
      rw [hy2_zero,
        minkowskiInner_onb_pair C (-V) C (-V) he₀_sq he₁_sq he₀₁ h00 h01' h00 h01',
        minkowskiInner_zero_left]
      dsimp [d, s]
      ring
    have hx2_sq : minkowskiInner x₂ x₂ = α₂ ^ 2 - β₂ ^ 2 - c₂ ^ 2 := by
      have hv2_eq : minkowskiInner v₂ v₂ = -(c₂ ^ 2) := by linarith only [hc₂_sq]
      rw [hx₂_decomp,
        minkowskiInner_onb_pair α₂ β₂ α₂ β₂ he₀_sq he₁_sq he₀₁ hv₂_e₀ hv₂_e₁ hv₂_e₀ hv₂_e₁,
        hv2_eq]
      ring
    have hx2_y2 : minkowskiInner x₂ y₂ = α₂ * C + β₂ * V := by
      rw [hx₂_decomp, hy2',
        minkowskiInner_onb_vec α₂ β₂ C (-V) he₀_sq he₁_sq he₀₁ hv₂_e₀ hv₂_e₁]
      ring
    apply Complex.ext
    · rw [h_dec.1, hx2_sq, hy2_sq]
      simp [A₂, B₂, Complex.neg_re, Complex.add_re, Complex.mul_re, sq]
      dsimp [p₂, q₂]
      ring
    · rw [h_dec.2, hx2_y2]
      simp [A₂, B₂, Complex.neg_im, Complex.add_im, Complex.mul_im, sq]
      dsimp [s, d, p₂, q₂]
      ring
  have hW₃_eq : complexMinkowskiSq (ηt₁ + ηt₂) =
      -((A₁ + A₂) * (B₁ + B₂) + (c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2 + 2 * (d₁₂ : ℂ)) := by
    have h_dec := complexMinkowskiSq_re_im_decomp (ηt₁ + ηt₂)
    have hy_sum_eq : (fun k => -((ηt₁ + ηt₂) k).im) = (2 * C) • e₀ := by
      have h_s : (fun k => -((ηt₁ + ηt₂) k).im) = y₁ + y₂ := by
        ext k
        simp only [y₁, y₂, Pi.add_apply, Complex.add_im]
        ring
      rw [h_s, hy₁_decomp, hy₂_decomp]
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hx_sum_eq : (fun k => ((ηt₁ + ηt₂) k).re) =
        (α₁ + α₂) • e₀ + (β₁ + β₂) • e₁ + (v₁ + v₂) := by
      have h_s : (fun k => ((ηt₁ + ηt₂) k).re) = x₁ + x₂ := rfl
      rw [h_s, hx₁_decomp, hx₂_decomp]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hy_sum_sq : minkowskiInner (fun k => -((ηt₁ + ηt₂) k).im)
        (fun k => -((ηt₁ + ηt₂) k).im) = 4 * C ^ 2 := by
      rw [hy_sum_eq, minkowskiInner_smul_left e₀ ((2 * C) • e₀) (2 * C),
        minkowskiInner_smul_right e₀ e₀ (2 * C), he₀_sq]
      ring
    have hx_sum_sq : minkowskiInner (fun k => ((ηt₁ + ηt₂) k).re)
        (fun k => ((ηt₁ + ηt₂) k).re) =
        (α₁ + α₂) ^ 2 - (β₁ + β₂) ^ 2 - (c₁ ^ 2 + c₂ ^ 2 + 2 * d₁₂) := by
      have hv1_eq : minkowskiInner v₁ v₁ = -(c₁ ^ 2) := by linarith only [hc₁_sq]
      have hv2_eq : minkowskiInner v₂ v₂ = -(c₂ ^ 2) := by linarith only [hc₂_sq]
      have hv12_eq : minkowskiInner v₁ v₂ = -d₁₂ := by dsimp [d₁₂]; ring
      have hv21_eq : minkowskiInner v₂ v₁ = -d₁₂ := by rw [minkowskiInner_comm]; exact hv12_eq
      have hv_sum_e₀ : minkowskiInner (v₁ + v₂) e₀ = 0 := by
        rw [minkowskiInner_add_left, hv₁_e₀, hv₂_e₀, add_zero]
      have hv_sum_e₁ : minkowskiInner (v₁ + v₂) e₁ = 0 := by
        rw [minkowskiInner_add_left, hv₁_e₁, hv₂_e₁, add_zero]
      have hv_sum_sq : minkowskiInner (v₁ + v₂) (v₁ + v₂) = -(c₁ ^ 2 + c₂ ^ 2 + 2 * d₁₂) := by
        rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
          hv1_eq, hv2_eq, hv12_eq, hv21_eq]
        ring
      rw [hx_sum_eq, minkowskiInner_onb_pair (α₁ + α₂) (β₁ + β₂) (α₁ + α₂) (β₁ + β₂)
        he₀_sq he₁_sq he₀₁ hv_sum_e₀ hv_sum_e₁ hv_sum_e₀ hv_sum_e₁, hv_sum_sq]
      ring
    have hxy_sum : minkowskiInner (fun k => ((ηt₁ + ηt₂) k).re)
        (fun k => -((ηt₁ + ηt₂) k).im) = (α₁ + α₂) * (2 * C) := by
      have hv_sum_e₀ : minkowskiInner (v₁ + v₂) e₀ = 0 := by
        rw [minkowskiInner_add_left, hv₁_e₀, hv₂_e₀, add_zero]
      have hv_sum_e₁ : minkowskiInner (v₁ + v₂) e₁ = 0 := by
        rw [minkowskiInner_add_left, hv₁_e₁, hv₂_e₁, add_zero]
      have hy2C : (fun k => -((ηt₁ + ηt₂) k).im) = (2 * C) • e₀ + (0 : ℝ) • e₁ := by
        rw [hy_sum_eq, zero_smul, add_zero]
      rw [hx_sum_eq, hy2C, minkowskiInner_onb_vec (α₁ + α₂) (β₁ + β₂) (2 * C) 0
        he₀_sq he₁_sq he₀₁ hv_sum_e₀ hv_sum_e₁]
      ring
    apply Complex.ext
    · rw [h_dec.1, hx_sum_sq, hy_sum_sq]
      simp [A₁, B₁, A₂, B₂, Complex.neg_re, Complex.add_re, Complex.mul_re, sq]
      dsimp [d, s, p₁, q₁, p₂, q₂]
      ring
    · rw [h_dec.2, hxy_sum]
      simp [A₁, B₁, A₂, B₂, Complex.neg_im, Complex.add_im, Complex.mul_im, sq]
      dsimp [d, s, p₁, q₁, p₂, q₂]
      ring
  have hI₁_rw : 0 < -(s * p₁ + d * q₁) := by
    have h_eq : (complexMinkowskiSq ηt₁).im = -(s * p₁ + d * q₁) := by
      rw [hW₁_eq]
      simp [A₁, B₁, Complex.neg_im, Complex.add_im, Complex.mul_im, sq]
      ring
    linarith only [hIt₁, h_eq]
  have hI₂_rw : 0 < -(d * p₂ + s * q₂) := by
    have h_eq : (complexMinkowskiSq ηt₂).im = -(d * p₂ + s * q₂) := by
      rw [hW₂_eq]
      simp [A₂, B₂, Complex.neg_im, Complex.add_im, Complex.mul_im, sq]
      ring
    linarith only [hIt₂, h_eq]
  have hSim_rw : 0 < s * (p₂ + q₁) - (-(d * (p₁ + q₂))) := by
    have h_eq : (complexMinkowskiSq ηt₁ + complexMinkowskiSq ηt₂ -
        complexMinkowskiSq (ηt₁ + ηt₂)).im = s * (p₂ + q₁) - (-(d * (p₁ + q₂))) := by
      rw [hW₁_eq, hW₂_eq, hW₃_eq]
      simp [A₁, B₁, A₂, B₂, Complex.neg_im, Complex.add_im, Complex.sub_im, Complex.mul_im, sq]
      ring
    linarith only [hSimt, h_eq]
  rintro ⟨h_im0, h_re_le⟩
  have hW₁_raw :
      complexMinkowskiSq ηt₁ =
        -(((d : ℂ) + (p₁ : ℂ) * Complex.I) * ((s : ℂ) + (q₁ : ℂ) * Complex.I) +
          (c₁ : ℂ) ^ 2) := hW₁_eq
  have hW₂_raw :
      complexMinkowskiSq ηt₂ =
        -(((s : ℂ) + (p₂ : ℂ) * Complex.I) * ((d : ℂ) + (q₂ : ℂ) * Complex.I) +
          (c₂ : ℂ) ^ 2) := hW₂_eq
  have hW₃_raw :
      complexMinkowskiSq (ηt₁ + ηt₂) =
        -((((d : ℂ) + (p₁ : ℂ) * Complex.I) + ((s : ℂ) + (p₂ : ℂ) * Complex.I)) *
            (((s : ℂ) + (q₁ : ℂ) * Complex.I) + ((d : ℂ) + (q₂ : ℂ) * Complex.I)) +
          (c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2 + 2 * (d₁₂ : ℂ)) := hW₃_eq
  have h_pos := kw_symmetric_frame_pos hd_pos hds hd₁₂ ht hI₁_rw hI₂_rw hSim_rw
    hW₁_raw hW₂_raw hW₃_raw h_im0
  linarith only [h_pos, h_re_le]

theorem extended_tube_three_kw_obstruction {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ extended_tube_n 3)
    (hI₁ : 0 < (complexMinkowskiSq (z 0 - z 1)).im)
    (hI₂ : 0 < (complexMinkowskiSq (z 1 - z 2)).im)
    (hSim : 0 < (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
      complexMinkowskiSq (z 0 - z 2)).im)
    {t : ℝ} (ht : 0 < t) :
    kallenWightmanPoly (complexMinkowskiSq (z 0 - z 1)) (complexMinkowskiSq (z 1 - z 2))
      (complexMinkowskiSq (z 0 - z 2)) t ∉ nonposRealRay := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  have h01 : z 0 - z 1 = Λ • (w 0 - w 1) := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 0) (w 1)
  have h12 : z 1 - z 2 = Λ • (w 1 - w 2) := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 1) (w 2)
  have h02 : z 0 - z 2 = Λ • (w 0 - w 2) := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 0) (w 2)
  have hI₁' : 0 < (complexMinkowskiSq (w 0 - w 1)).im := by
    simpa [h01, complexMinkowskiSq_lorentz_invariant] using hI₁
  have hI₂' : 0 < (complexMinkowskiSq (w 1 - w 2)).im := by
    simpa [h12, complexMinkowskiSq_lorentz_invariant] using hI₂
  have hSim' : 0 < (complexMinkowskiSq (w 0 - w 1) + complexMinkowskiSq (w 1 - w 2) -
      complexMinkowskiSq (w 0 - w 2)).im := by
    simpa [h01, h12, h02, complexMinkowskiSq_lorentz_invariant] using hSim
  rw [h01, h12, h02, complexMinkowskiSq_lorentz_invariant,
    complexMinkowskiSq_lorentz_invariant, complexMinkowskiSq_lorentz_invariant]
  exact forward_tube_three_kw_obstruction hw hI₁' hI₂' hSim' ht

theorem not_mem_extended_tube_three_of_kw_root {z : Fin 3 → Fin 4 → ℂ}
    (hI₁ : 0 < (complexMinkowskiSq (z 0 - z 1)).im)
    (hI₂ : 0 < (complexMinkowskiSq (z 1 - z 2)).im)
    (hSim : 0 < (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
      complexMinkowskiSq (z 0 - z 2)).im)
    (hPim : (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im < 0)
    (h_poly :
      let W₁ := complexMinkowskiSq (z 0 - z 1)
      let W₂ := complexMinkowskiSq (z 1 - z 2)
      let W₃ := complexMinkowskiSq (z 0 - z 2)
      let S := W₁ + W₂ - W₃
      let P := W₁ * W₂
      P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 ≤ 0) :
    z ∉ extended_tube_n 3 := by
  intro hz
  let W₁ : ℂ := complexMinkowskiSq (z 0 - z 1)
  let W₂ : ℂ := complexMinkowskiSq (z 1 - z 2)
  let W₃ : ℂ := complexMinkowskiSq (z 0 - z 2)
  let S : ℂ := W₁ + W₂ - W₃
  let P : ℂ := W₁ * W₂
  let t : ℝ := -P.im / S.im
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hPim) hSim
  have hS_ne : S.im ≠ 0 := ne_of_gt hSim
  have h_im0 : (kallenWightmanPoly W₁ W₂ W₃ t).im = 0 := by
    have h_st : t * S.im = -P.im := div_mul_cancel₀ (-P.im) hS_ne
    have h_exp : (kallenWightmanPoly W₁ W₂ W₃ t).im = t * S.im + P.im := by
      simp only [kallenWightmanPoly, S, P, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, sq]
      ring
    linarith [h_exp, h_st]
  have h_re_le : (kallenWightmanPoly W₁ W₂ W₃ t).re ≤ 0 := by
    have h_eq : S.im ^ 2 * (kallenWightmanPoly W₁ W₂ W₃ t).re =
        P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 := by
      have h_re_exp : (kallenWightmanPoly W₁ W₂ W₃ t).re = t ^ 2 + t * S.re + P.re := by
        simp only [kallenWightmanPoly, S, P, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, sq]
        ring
      rw [h_re_exp]
      dsimp [t]
      field_simp [hS_ne]
      ring
    have h_mul_le : S.im ^ 2 * (kallenWightmanPoly W₁ W₂ W₃ t).re ≤ 0 := by
      rw [h_eq]
      exact h_poly
    exact nonpos_of_mul_nonpos_right h_mul_le (sq_pos_of_pos hSim)
  exact extended_tube_three_kw_obstruction hz hI₁ hI₂ hSim ht_pos ⟨h_im0, h_re_le⟩

def xEq3 : Fin 3 → Fin 4 → ℝ :=
  ![![(0 : ℝ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

def zStar3 : Fin 3 → Fin 4 → ℂ :=
  fun i k => ((5 : ℂ) - 3 * Complex.I) * (xEq3 i k : ℂ)

def kwObstructedSet3 (π : Equiv.Perm (Fin 3)) : Set (Fin 3 → Fin 4 → ℂ) :=
  { z |
    let w := z ∘ π
    let W₁ := complexMinkowskiSq (w 0 - w 1)
    let W₂ := complexMinkowskiSq (w 1 - w 2)
    let W₃ := complexMinkowskiSq (w 0 - w 2)
    let S := W₁ + W₂ - W₃
    let P := W₁ * W₂
    0 < W₁.im ∧ 0 < W₂.im ∧ 0 < S.im ∧ P.im < 0 ∧
      P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 < 0 }

lemma zStar3_diff_sq {i j : Fin 3} (hij : i ≠ j) :
    complexMinkowskiSq (zStar3 i - zStar3 j) = (-32 : ℂ) + 60 * Complex.I := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact False.elim (hij rfl)
    | (apply Complex.ext <;>
       simp [complexMinkowskiSq_explicit, zStar3, xEq3, sq] <;> norm_num)

theorem zStar3_mem_pairwiseCutDomain : zStar3 ∈ pairwiseCutDomain 3 := by
  intro i j hij
  rw [zStar3_diff_sq hij]
  rintro ⟨h_im, _⟩
  norm_num at h_im

lemma isOpen_kwObstructedSet3 (π : Equiv.Perm (Fin 3)) : IsOpen (kwObstructedSet3 π) := by
  let W₁f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => complexMinkowskiSq (z (π 0) - z (π 1))
  let W₂f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => complexMinkowskiSq (z (π 1) - z (π 2))
  let W₃f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => complexMinkowskiSq (z (π 0) - z (π 2))
  let Sf : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => W₁f z + W₂f z - W₃f z
  let Pf : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => W₁f z * W₂f z
  have hW₁ : Continuous W₁f :=
    continuous_complexMinkowskiSq.comp ((continuous_apply (π 0)).sub (continuous_apply (π 1)))
  have hW₂ : Continuous W₂f :=
    continuous_complexMinkowskiSq.comp ((continuous_apply (π 1)).sub (continuous_apply (π 2)))
  have hW₃ : Continuous W₃f :=
    continuous_complexMinkowskiSq.comp ((continuous_apply (π 0)).sub (continuous_apply (π 2)))
  have hS : Continuous Sf := (hW₁.add hW₂).sub hW₃
  have hP : Continuous Pf := hW₁.mul hW₂
  have h1 : IsOpen { z : Fin 3 → Fin 4 → ℂ | 0 < (W₁f z).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW₁)
  have h2 : IsOpen { z : Fin 3 → Fin 4 → ℂ | 0 < (W₂f z).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW₂)
  have h3 : IsOpen { z : Fin 3 → Fin 4 → ℂ | 0 < (Sf z).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hS)
  have h4 : IsOpen { z : Fin 3 → Fin 4 → ℂ | (Pf z).im < 0 } :=
    isOpen_lt (Complex.continuous_im.comp hP) continuous_const
  have h5 : IsOpen { z : Fin 3 → Fin 4 → ℂ |
      (Pf z).im ^ 2 - (Sf z).re * (Sf z).im * (Pf z).im + (Pf z).re * (Sf z).im ^ 2 < 0 } := by
    refine isOpen_lt ?_ continuous_const
    have hc1 : Continuous (fun z => (Pf z).im ^ 2) :=
      (Complex.continuous_im.comp hP).pow 2
    have hc2 : Continuous (fun z => (Sf z).re * (Sf z).im * (Pf z).im) :=
      ((Complex.continuous_re.comp hS).mul (Complex.continuous_im.comp hS)).mul
        (Complex.continuous_im.comp hP)
    have hc3 : Continuous (fun z => (Pf z).re * (Sf z).im ^ 2) :=
      (Complex.continuous_re.comp hP).mul ((Complex.continuous_im.comp hS).pow 2)
    exact (hc1.sub hc2).add hc3
  have h_eq : kwObstructedSet3 π =
      { z | 0 < (W₁f z).im } ∩ ({ z | 0 < (W₂f z).im } ∩ ({ z | 0 < (Sf z).im } ∩
        ({ z | (Pf z).im < 0 } ∩ { z |
          (Pf z).im ^ 2 - (Sf z).re * (Sf z).im * (Pf z).im +
            (Pf z).re * (Sf z).im ^ 2 < 0 }))) := by
    ext z
    simp only [kwObstructedSet3, Set.mem_ofPred_eq, Set.mem_inter_iff, W₁f, W₂f, W₃f, Sf, Pf,
      Function.comp_apply]
  rw [h_eq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

lemma not_mem_extendedTube_of_mem_kwObstructedSet3 {π : Equiv.Perm (Fin 3)}
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ kwObstructedSet3 π) :
    (z ∘ π) ∉ extended_tube_n 3 := by
  rcases hz with ⟨hI₁, hI₂, hSim, hPim, h_poly⟩
  exact not_mem_extended_tube_three_of_kw_root hI₁ hI₂ hSim hPim (le_of_lt h_poly)

lemma zStar3_mem_kwObstructedSet3 (π : Equiv.Perm (Fin 3)) : zStar3 ∈ kwObstructedSet3 π := by
  have h01 : complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) = (-32 : ℂ) + 60 * Complex.I :=
    zStar3_diff_sq (π.injective.ne (by decide))
  have h12 : complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2)) = (-32 : ℂ) + 60 * Complex.I :=
    zStar3_diff_sq (π.injective.ne (by decide))
  have h02 : complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 2)) = (-32 : ℂ) + 60 * Complex.I :=
    zStar3_diff_sq (π.injective.ne (by decide))
  dsimp [kwObstructedSet3]
  change
    0 < (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1))).im ∧
      0 < (complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2))).im ∧
      0 < (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) +
        complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2)) -
        complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 2))).im ∧
      (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) *
        complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2))).im < 0 ∧
      (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) *
        complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2))).im ^ 2 -
        (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) +
          complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2)) -
          complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 2))).re *
          (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) +
            complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2)) -
            complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 2))).im *
          (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) *
            complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2))).im +
        (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) *
          complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2))).re *
          (complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 1)) +
            complexMinkowskiSq (zStar3 (π 1) - zStar3 (π 2)) -
            complexMinkowskiSq (zStar3 (π 0) - zStar3 (π 2))).im ^ 2 < 0
  rw [h01, h12, h02]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  norm_num

theorem exists_ball_zStar3_disjoint_permutedExtendedTube :
    ∃ r > 0, Disjoint (Metric.ball zStar3 r) (permutedExtendedTube 3) := by
  let U : Set (Fin 3 → Fin 4 → ℂ) := ⋂ k : Fin 3, kwObstructedSet3 (permMidThree k)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun k => isOpen_kwObstructedSet3 (permMidThree k)
  have hU_mem : zStar3 ∈ U :=
    Set.mem_iInter.mpr fun k => zStar3_mem_kwObstructedSet3 (permMidThree k)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open zStar3 hU_mem
  refine ⟨r, hr, Set.disjoint_left.mpr fun z hz_ball hz_perm => ?_⟩
  have hz_U : ∀ k : Fin 3, z ∈ kwObstructedSet3 (permMidThree k) :=
    Set.mem_iInter.mp (hr_sub hz_ball)
  rw [mem_permutedExtendedTube_three_iff] at hz_perm
  rcases hz_perm with h0 | h1 | h2
  · exact not_mem_extendedTube_of_mem_kwObstructedSet3 (hz_U 0) h0
  · exact not_mem_extendedTube_of_mem_kwObstructedSet3 (hz_U 1) h1
  · exact not_mem_extendedTube_of_mem_kwObstructedSet3 (hz_U 2) h2

theorem zStar3_not_mem_closure_permutedExtendedTube :
    zStar3 ∉ closure (permutedExtendedTube 3) := by
  obtain ⟨r, hr, h_disj⟩ := exists_ball_zStar3_disjoint_permutedExtendedTube
  intro h_cl
  obtain ⟨y, hy_perm, hy_dist⟩ := Metric.mem_closure_iff.mp h_cl r hr
  have hy_ball : y ∈ Metric.ball zStar3 r := by
    rw [Metric.mem_ball, dist_comm]
    exact hy_dist
  exact Set.disjoint_left.mp h_disj hy_ball hy_perm

theorem zStar3_not_mem_permutedExtendedTube : zStar3 ∉ permutedExtendedTube 3 :=
  fun h => zStar3_not_mem_closure_permutedExtendedTube (subset_closure h)

private lemma permMidThree0_0 : permMidThree 0 0 = 1 := rfl
private lemma permMidThree0_1 : permMidThree 0 1 = 0 := rfl
private lemma permMidThree0_2 : permMidThree 0 2 = 2 := rfl
private lemma permMidThree2_0 : permMidThree 2 0 = 0 := rfl
private lemma permMidThree2_1 : permMidThree 2 1 = 2 := rfl
private lemma permMidThree2_2 : permMidThree 2 2 = 1 := rfl

lemma particleMixMap_zStar3_diff01_sq (s : ℝ) :
    complexMinkowskiSq (particleMixMap s zStar3 0 - particleMixMap s zStar3 1) =
      ((1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2 : ℝ) : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
  have hv : particleMixMap s zStar3 0 - particleMixMap s zStar3 1 =
      (((5 : ℂ) - 3 * Complex.I) •
        ![(0 : ℂ), (1 - s / 2 : ℝ), -(1 - s : ℝ), -(s / 2 : ℝ)]) := by
    ext k
    fin_cases k <;> simp [particleMixMap, zStar3, xEq3] <;> ring
  rw [hv, complexMinkowskiSq_smul, complexMinkowskiSq_explicit]
  apply Complex.ext
  · simp [sq, Complex.mul_re]
    ring
  · simp [sq, Complex.mul_im]
    ring

private lemma particleMixMap_zStar3_diff12_sq (s : ℝ) :
    complexMinkowskiSq (particleMixMap s zStar3 1 - particleMixMap s zStar3 2) =
      ((1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2 : ℝ) : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
  have hv : particleMixMap s zStar3 1 - particleMixMap s zStar3 2 =
      (((5 : ℂ) - 3 * Complex.I) •
        ![(0 : ℂ), (s / 2 : ℝ), (1 - s : ℝ), -(1 - s / 2 : ℝ)]) := by
    ext k
    fin_cases k <;> simp [particleMixMap, zStar3, xEq3] <;> ring
  rw [hv, complexMinkowskiSq_smul, complexMinkowskiSq_explicit]
  apply Complex.ext
  · simp [sq, Complex.mul_re]
    ring
  · simp [sq, Complex.mul_im]
    ring

private lemma particleMixMap_zStar3_diff02_sq (s : ℝ) :
    complexMinkowskiSq (particleMixMap s zStar3 0 - particleMixMap s zStar3 2) =
      (-32 : ℂ) + 60 * Complex.I := by
  have h02 : particleMixMap s zStar3 0 - particleMixMap s zStar3 2 = zStar3 0 - zStar3 2 := by
    ext k
    simp [particleMixMap]
  rw [h02]
  exact zStar3_diff_sq (by decide)

lemma particleMixMap_zStar3_mem_kwObstructed_branch02 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    particleMixMap s zStar3 ∈
      kwObstructedSet3 (permMidThree 0) ∩ kwObstructedSet3 (permMidThree 2) := by
  let μ : ℝ := 1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2
  have hμ_lo : (7 / 16 : ℝ) ≤ μ := by
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 / 2 := hs.2
    dsimp [μ]
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hμ_hi : μ ≤ 1 := by
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 / 2 := hs.2
    dsimp [μ]
    nlinarith
  have hμ_pos : 0 < μ := by linarith [hμ_lo]
  have h01 : complexMinkowskiSq (particleMixMap s zStar3 0 - particleMixMap s zStar3 1) =
      (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := particleMixMap_zStar3_diff01_sq s
  have h12 : complexMinkowskiSq (particleMixMap s zStar3 1 - particleMixMap s zStar3 2) =
      (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := particleMixMap_zStar3_diff12_sq s
  have h02 : complexMinkowskiSq (particleMixMap s zStar3 0 - particleMixMap s zStar3 2) =
      (-32 : ℂ) + 60 * Complex.I := particleMixMap_zStar3_diff02_sq s
  have h_poly_lt :
      (-3840 * μ) ^ 2 - (-32) * 60 * (-3840 * μ) + (-2576 * μ) * 60 ^ 2 < 0 := by
    have h_fac :
        (-3840 * μ) ^ 2 - (-32 : ℝ) * 60 * (-3840 * μ) + (-2576 * μ) * 60 ^ 2 =
          14745600 * μ ^ 2 - 16646400 * μ := by ring
    rw [h_fac]
    nlinarith [hμ_pos, hμ_hi]
  refine ⟨?_, ?_⟩
  · have ha : complexMinkowskiSq
        (particleMixMap s zStar3 (permMidThree 0 0) -
         particleMixMap s zStar3 (permMidThree 0 1)) =
        (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
      rw [permMidThree0_0, permMidThree0_1,
        show particleMixMap s zStar3 1 - particleMixMap s zStar3 0 =
          -(particleMixMap s zStar3 0 - particleMixMap s zStar3 1) from by abel,
        complexMinkowskiSq_neg, h01]
    have hb : complexMinkowskiSq
        (particleMixMap s zStar3 (permMidThree 0 1) -
         particleMixMap s zStar3 (permMidThree 0 2)) = (-32 : ℂ) + 60 * Complex.I := by
      rw [permMidThree0_1, permMidThree0_2, h02]
    have hc : complexMinkowskiSq
        (particleMixMap s zStar3 (permMidThree 0 0) -
         particleMixMap s zStar3 (permMidThree 0 2)) =
        (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
      rw [permMidThree0_0, permMidThree0_2, h12]
    dsimp [kwObstructedSet3]
    change
      0 < (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
          particleMixMap s zStar3 (permMidThree 0 1))).im ∧
        0 < (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
          particleMixMap s zStar3 (permMidThree 0 2))).im ∧
        0 < (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
          particleMixMap s zStar3 (permMidThree 0 1)) +
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
            particleMixMap s zStar3 (permMidThree 0 2)) -
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
            particleMixMap s zStar3 (permMidThree 0 2))).im ∧
        (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
          particleMixMap s zStar3 (permMidThree 0 1)) *
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
            particleMixMap s zStar3 (permMidThree 0 2))).im < 0 ∧
        (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
          particleMixMap s zStar3 (permMidThree 0 1)) *
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
            particleMixMap s zStar3 (permMidThree 0 2))).im ^ 2 -
          (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
            particleMixMap s zStar3 (permMidThree 0 1)) +
            complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
              particleMixMap s zStar3 (permMidThree 0 2)) -
            complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
              particleMixMap s zStar3 (permMidThree 0 2))).re *
            (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
              particleMixMap s zStar3 (permMidThree 0 1)) +
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
                particleMixMap s zStar3 (permMidThree 0 2)) -
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
                particleMixMap s zStar3 (permMidThree 0 2))).im *
            (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
              particleMixMap s zStar3 (permMidThree 0 1)) *
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
                particleMixMap s zStar3 (permMidThree 0 2))).im +
          (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
            particleMixMap s zStar3 (permMidThree 0 1)) *
            complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
              particleMixMap s zStar3 (permMidThree 0 2))).re *
            (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
              particleMixMap s zStar3 (permMidThree 0 1)) +
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 1) -
                particleMixMap s zStar3 (permMidThree 0 2)) -
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 0 0) -
                particleMixMap s zStar3 (permMidThree 0 2))).im ^ 2 < 0
    rw [ha, hb, hc]
    have h_S : (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) + ((-32 : ℂ) + 60 * Complex.I) -
        (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) = (-32 : ℂ) + 60 * Complex.I := by ring
    have h_P : ((μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I)) * ((-32 : ℂ) + 60 * Complex.I) =
        ((-2576 * μ : ℝ) : ℂ) + ((-3840 * μ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
    have h_W1 : ((μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I)).im = 60 * μ := by
      simp [Complex.mul_im]
      ring
    have h_Sre : ((-32 : ℂ) + 60 * Complex.I).re = -32 := by norm_num
    have h_Sim : ((-32 : ℂ) + 60 * Complex.I).im = 60 := by norm_num
    have h_Pre :
        (((-2576 * μ : ℝ) : ℂ) + ((-3840 * μ : ℝ) : ℂ) * Complex.I).re = -2576 * μ := by
      simp [Complex.add_re, Complex.mul_re]
    have h_Pim :
        (((-2576 * μ : ℝ) : ℂ) + ((-3840 * μ : ℝ) : ℂ) * Complex.I).im = -3840 * μ := by
      simp [Complex.add_im, Complex.mul_im]
    rw [h_S, h_P, h_W1, h_Sre, h_Sim, h_Pre, h_Pim]
    refine ⟨mul_pos (by norm_num) hμ_pos, by norm_num, by norm_num, ?_, ?_⟩
    · linarith only [hμ_pos]
    · linarith only [h_poly_lt]
  · have ha : complexMinkowskiSq
        (particleMixMap s zStar3 (permMidThree 2 0) -
         particleMixMap s zStar3 (permMidThree 2 1)) = (-32 : ℂ) + 60 * Complex.I := by
      rw [permMidThree2_0, permMidThree2_1, h02]
    have hb : complexMinkowskiSq
        (particleMixMap s zStar3 (permMidThree 2 1) -
         particleMixMap s zStar3 (permMidThree 2 2)) =
        (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
      rw [permMidThree2_1, permMidThree2_2,
        show particleMixMap s zStar3 2 - particleMixMap s zStar3 1 =
          -(particleMixMap s zStar3 1 - particleMixMap s zStar3 2) from by abel,
        complexMinkowskiSq_neg, h12]
    have hc : complexMinkowskiSq
        (particleMixMap s zStar3 (permMidThree 2 0) -
         particleMixMap s zStar3 (permMidThree 2 2)) =
        (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
      rw [permMidThree2_0, permMidThree2_2, h01]
    dsimp [kwObstructedSet3]
    change
      0 < (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
          particleMixMap s zStar3 (permMidThree 2 1))).im ∧
        0 < (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
          particleMixMap s zStar3 (permMidThree 2 2))).im ∧
        0 < (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
          particleMixMap s zStar3 (permMidThree 2 1)) +
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
            particleMixMap s zStar3 (permMidThree 2 2)) -
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
            particleMixMap s zStar3 (permMidThree 2 2))).im ∧
        (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
          particleMixMap s zStar3 (permMidThree 2 1)) *
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
            particleMixMap s zStar3 (permMidThree 2 2))).im < 0 ∧
        (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
          particleMixMap s zStar3 (permMidThree 2 1)) *
          complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
            particleMixMap s zStar3 (permMidThree 2 2))).im ^ 2 -
          (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
            particleMixMap s zStar3 (permMidThree 2 1)) +
            complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
              particleMixMap s zStar3 (permMidThree 2 2)) -
            complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
              particleMixMap s zStar3 (permMidThree 2 2))).re *
            (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
              particleMixMap s zStar3 (permMidThree 2 1)) +
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
                particleMixMap s zStar3 (permMidThree 2 2)) -
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
                particleMixMap s zStar3 (permMidThree 2 2))).im *
            (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
              particleMixMap s zStar3 (permMidThree 2 1)) *
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
                particleMixMap s zStar3 (permMidThree 2 2))).im +
          (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
            particleMixMap s zStar3 (permMidThree 2 1)) *
            complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
              particleMixMap s zStar3 (permMidThree 2 2))).re *
            (complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
              particleMixMap s zStar3 (permMidThree 2 1)) +
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 1) -
                particleMixMap s zStar3 (permMidThree 2 2)) -
              complexMinkowskiSq (particleMixMap s zStar3 (permMidThree 2 0) -
                particleMixMap s zStar3 (permMidThree 2 2))).im ^ 2 < 0
    rw [ha, hb, hc]
    have h_S : ((-32 : ℂ) + 60 * Complex.I) + (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) -
        (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) = (-32 : ℂ) + 60 * Complex.I := by ring
    have h_P : ((-32 : ℂ) + 60 * Complex.I) * ((μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I)) =
        ((-2576 * μ : ℝ) : ℂ) + ((-3840 * μ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
    have h_W2 : ((μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I)).im = 60 * μ := by
      simp [Complex.mul_im]
      ring
    have h_Sre : ((-32 : ℂ) + 60 * Complex.I).re = -32 := by norm_num
    have h_Sim : ((-32 : ℂ) + 60 * Complex.I).im = 60 := by norm_num
    have h_Pre :
        (((-2576 * μ : ℝ) : ℂ) + ((-3840 * μ : ℝ) : ℂ) * Complex.I).re = -2576 * μ := by
      simp [Complex.add_re, Complex.mul_re]
    have h_Pim :
        (((-2576 * μ : ℝ) : ℂ) + ((-3840 * μ : ℝ) : ℂ) * Complex.I).im = -3840 * μ := by
      simp [Complex.add_im, Complex.mul_im]
    rw [h_S, h_P, h_W2, h_Sre, h_Sim, h_Pre, h_Pim]
    refine ⟨by norm_num, mul_pos (by norm_num) hμ_pos, by norm_num, ?_, ?_⟩
    · linarith only [hμ_pos]
    · linarith only [h_poly_lt]

private lemma exists_ball_prod_subset_Icc_half
    {V : Set (Fin 3 → Fin 4 → ℂ)} (hV : IsOpen V)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), particleMixMap s zStar3 ∈ V) :
    ∃ r > 0, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b ∈ Metric.ball zStar3 r,
      particleMixMap s b ∈ V := by
  classical
  have hW : IsOpen ((fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => particleMixMap p.1 p.2) ⁻¹' V) :=
    hV.preimage continuous_uncurry_particleMixMap
  have h_pt : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ δ > 0,
      Metric.ball (s, zStar3) δ ⊆
        (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => particleMixMap p.1 p.2) ⁻¹' V :=
    fun s hs => Metric.isOpen_iff.mp hW (s, zStar3) (hsub s hs)
  have h_all : ∀ s : ℝ, ∃ d : ℝ, 0 < d ∧
      (s ∈ Set.Icc (0 : ℝ) (1 / 2) →
        ∀ p ∈ Metric.ball (s, zStar3) d, particleMixMap p.1 p.2 ∈ V) := fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)
    · obtain ⟨d, hd0, hdW⟩ := h_pt s hs
      exact ⟨d, hd0, fun _ p hp => hdW hp⟩
    · exact ⟨1, one_pos, fun h => False.elim (hs h)⟩
  choose δ hδ_pos hδ_sub using h_all
  obtain ⟨t, ht_sub, ht_cover⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2))).elim_nhds_subcover
    (fun s => Metric.ball s (δ s)) (fun s _ => Metric.ball_mem_nhds s (hδ_pos s))
  have ht_ne : t.Nonempty := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have hc := ht_cover h0_mem
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨s, hs, _⟩
    exact ⟨s, hs⟩
  refine ⟨t.inf' ht_ne δ,
    (Finset.lt_inf'_iff ht_ne).mpr fun s _ => hδ_pos s, ?_⟩
  intro s hs b hb_ball
  have hc := ht_cover hs
  rw [Set.mem_iUnion₂] at hc
  rcases hc with ⟨s₀, hs₀_t, hs_ball⟩
  have h_dist_s : dist s s₀ < δ s₀ := Metric.mem_ball.mp hs_ball
  have h_dist_b : dist b zStar3 < δ s₀ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hb_ball) (Finset.inf'_le δ hs₀_t)
  have h_pair : (s, b) ∈ Metric.ball (s₀, zStar3) (δ s₀) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt h_dist_s h_dist_b
  exact hδ_sub s₀ (ht_sub s₀ hs₀_t) (s, b) h_pair

theorem exists_ball_zStar3_particleMixTube_disjoint_branch02 :
    ∃ r > 0, Disjoint (Metric.ball zStar3 r) (permutedExtendedTube 3) ∧
      Disjoint (particleMixTube (Metric.ball zStar3 r) (1 / 2))
        (extendedTubeBranch3 0 ∪ extendedTubeBranch3 2) := by
  obtain ⟨r₀, hr₀, h_disj0⟩ := exists_ball_zStar3_disjoint_permutedExtendedTube
  let V : Set (Fin 3 → Fin 4 → ℂ) :=
    kwObstructedSet3 (permMidThree 0) ∩ kwObstructedSet3 (permMidThree 2)
  have hV_open : IsOpen V :=
    (isOpen_kwObstructedSet3 (permMidThree 0)).inter (isOpen_kwObstructedSet3 (permMidThree 2))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := exists_ball_prod_subset_Icc_half hV_open
    (fun s hs => particleMixMap_zStar3_mem_kwObstructed_branch02 hs)
  let r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁_pos
  refine ⟨r, hr_pos, Set.disjoint_left.mpr fun z hz => ?_, Set.disjoint_left.mpr fun z hz hbr => ?_⟩
  · exact Set.disjoint_left.mp h_disj0 (Metric.ball_subset_ball (min_le_left r₀ r₁) hz)
  · rcases Set.mem_iUnion.mp hz with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb_ball, rfl⟩
    have h_memV : particleMixMap s b ∈ V :=
      hr₁_sub s hs_Icc b (Metric.ball_subset_ball (min_le_right r₀ r₁) hb_ball)
    rcases hbr with hb0 | hb2
    · have h0_obs : particleMixMap s b ∈ kwObstructedSet3 (permMidThree 0) := h_memV.1
      have hb0_et : (particleMixMap s b ∘ permMidThree 0) ∈ extended_tube_n 3 := hb0
      exact not_mem_extendedTube_of_mem_kwObstructedSet3 h0_obs hb0_et
    · have h2_obs : particleMixMap s b ∈ kwObstructedSet3 (permMidThree 2) := h_memV.2
      have hb2_et : (particleMixMap s b ∘ permMidThree 2) ∈ extended_tube_n 3 := hb2
      exact not_mem_extendedTube_of_mem_kwObstructedSet3 h2_obs hb2_et

theorem phase2_2_kallenWightman_obstruction_summary :
    zStar3 ∈ pairwiseCutDomain 3 ∧
      zStar3 ∉ closure (permutedExtendedTube 3) ∧
      zStar3 ∉ permutedExtendedTube 3 ∧
      (∃ r > 0, Disjoint (Metric.ball zStar3 r) (permutedExtendedTube 3) ∧
        Disjoint (particleMixTube (Metric.ball zStar3 r) (1 / 2))
          (extendedTubeBranch3 0 ∪ extendedTubeBranch3 2)) ∧
      (∃ z_ray : Fin 3 → Fin 4 → ℂ, z_ray ∈ pairwiseCutDomain 3 ∧ z_ray ∉ extended_tube_n 3) ∧
      (∃ z_sup : Fin 3 → Fin 4 → ℂ,
        z_sup ∈ pairwiseCutDomain 3 ∧ z_sup ∉ extended_tube_n 3) := by
  let z_ray : Fin 3 → Fin 4 → ℂ :=
    ![![2 - Complex.I, 0, 0, 0], ![1 - 2 * Complex.I, 0, 0, 0], ![0, 0, 0, 0]]
  have hz_ray_cut : z_ray ∈ pairwiseCutDomain 3 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hij rfl)
      | (rintro ⟨h_im, _⟩
         simp [z_ray, complexMinkowskiSq_explicit, sq] at h_im
         done)
      | (rintro ⟨h_im, _⟩
         simp [z_ray, complexMinkowskiSq_explicit, sq] at h_im
         linarith)
  have hz_ray_out : z_ray ∉ extended_tube_n 3 := by
    refine not_mem_extended_tube_three_of_ray_ivt (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 3) ?_ (Or.inl ⟨?_, ?_⟩)
    · intro t ht
      have hre : (complexMinkowskiSq ((t : ℂ) • (z_ray 0 - z_ray 1) + (z_ray 1 - z_ray 2))).re =
          6 * t - 3 := by
        simp [z_ray, complexMinkowskiSq_explicit, sq, Complex.mul_re]
        ring
      rw [hre]
      linarith only [ht.1]
    · have him :
          (complexMinkowskiSq (((1 : ℝ) : ℂ) • (z_ray 0 - z_ray 1) +
            (z_ray 1 - z_ray 2))).im = -4 := by
        simp [z_ray, complexMinkowskiSq_explicit, sq, Complex.mul_im]
        norm_num
      linarith only [him]
    · have him :
          (complexMinkowskiSq (((3 : ℝ) : ℂ) • (z_ray 0 - z_ray 1) +
            (z_ray 1 - z_ray 2))).im = 8 := by
        simp [z_ray, complexMinkowskiSq_explicit, sq, Complex.mul_im]
        norm_num
      linarith only [him]
  let z_sup : Fin 3 → Fin 4 → ℂ :=
    ![![2 + Complex.I, 1, 0, 0], ![0, 0, 0, 0], ![2 + Complex.I, -1, 0, 0]]
  have hz_sup_cut : z_sup ∈ pairwiseCutDomain 3 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hij rfl)
      | (rintro ⟨h_im, h_re⟩
         simp [z_sup, complexMinkowskiSq_explicit, sq] at h_im h_re
         done)
      | (rintro ⟨h_im, h_re⟩
         simp [z_sup, complexMinkowskiSq_explicit, sq] at h_im h_re
         linarith)
  have hz_sup_out : z_sup ∉ extended_tube_n 3 := by
    intro hz
    have hre₁ : 0 ≤ (complexMinkowskiSq (z_sup 0 - z_sup 1)).re := by
      simp [z_sup, complexMinkowskiSq_explicit, sq]
      norm_num
    have him₁ : 0 < (complexMinkowskiSq (z_sup 0 - z_sup 1)).im := by
      simp [z_sup, complexMinkowskiSq_explicit, sq]
    have hre₂ : 0 ≤ (complexMinkowskiSq (z_sup 1 - z_sup 2)).re := by
      simp [z_sup, complexMinkowskiSq_explicit, sq]
      norm_num
    have him₂ : 0 < (complexMinkowskiSq (z_sup 1 - z_sup 2)).im := by
      simp [z_sup, complexMinkowskiSq_explicit, sq]
    have h_sup := extended_tube_three_im_superadditive hz hre₁ him₁ hre₂ him₂
    have him02 : (complexMinkowskiSq (z_sup 0 - z_sup 2)).im = 0 := by
      simp [z_sup, complexMinkowskiSq_explicit, sq]
    linarith only [him₁, him₂, him02, h_sup]
  exact ⟨zStar3_mem_pairwiseCutDomain, zStar3_not_mem_closure_permutedExtendedTube,
    zStar3_not_mem_permutedExtendedTube, exists_ball_zStar3_particleMixTube_disjoint_branch02,
    ⟨z_ray, hz_ray_cut, hz_ray_out⟩, ⟨z_sup, hz_sup_cut, hz_sup_out⟩⟩


private lemma exists_lorentz_two_diff_canonical {η₁ η₂ : Fin 4 → ℂ} {α β γ : ℂ}
    (hα : α ≠ 0) (hγ : γ ≠ 0) (h₁ : complexMinkowskiSq η₁ = α ^ 2)
    (h₁₂ : complexMinkowskiBilin η₁ η₂ = α * β)
    (h₂ : complexMinkowskiSq η₂ = β ^ 2 - γ ^ 2) :
    ∃ Λ : SpecialSpecialComplexLorentzGroup,
      Λ • η₁ = ![α, 0, 0, 0] ∧ Λ • η₂ = ![β, γ, 0, 0] := by
  let v₁ : Fin 4 → ℂ := α⁻¹ • η₁
  have hv₁_sq : complexMinkowskiSq v₁ = 1 := by
    dsimp [v₁]
    rw [complexMinkowskiSq_smul, h₁, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hα)]
  have hv₁_eq : v₁ 0 ^ 2 - (v₁ 1 ^ 2 + v₁ 2 ^ 2 + v₁ 3 ^ 2) = 1 := by
    have hex := complexMinkowskiSq_explicit v₁
    rw [hv₁_sq] at hex
    linear_combination -hex
  obtain ⟨G₁, hG₁, hG₁v⟩ := reduce_to_e0 v₁ hv₁_eq
  have hG₁_η₁ : G₁ *ᵥ η₁ = ![α, 0, 0, 0] := by
    have h_scale : G₁ *ᵥ η₁ = α • (G₁ *ᵥ v₁) := by
      change G₁ *ᵥ η₁ = α • (G₁ *ᵥ (α⁻¹ • η₁))
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]
    rw [h_scale, hG₁v]
    ext k
    fin_cases k <;> simp
  let u : Fin 4 → ℂ := G₁ *ᵥ η₂
  have hu_bilin : complexMinkowskiBilin (G₁ *ᵥ η₁) u = complexMinkowskiBilin η₁ η₂ :=
    complexMinkowskiBilin_mulVec_eq G₁ (IsGivens_preserves_metric hG₁) η₁ η₂
  have hu0 : u 0 = β := by
    rw [hG₁_η₁, h₁₂, complexMinkowskiBilin_explicit] at hu_bilin
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero] at hu_bilin
    exact mul_left_cancel₀ hα hu_bilin
  have hu_mass : u 0 ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) =
      η₂ 0 ^ 2 - (η₂ 1 ^ 2 + η₂ 2 ^ 2 + η₂ 3 ^ 2) :=
    IsGivens_preserves_mass_shell hG₁ η₂
  have hη₂_mass : η₂ 0 ^ 2 - (η₂ 1 ^ 2 + η₂ 2 ^ 2 + η₂ 3 ^ 2) = β ^ 2 - γ ^ 2 := by
    have hex := complexMinkowskiSq_explicit η₂
    rw [h₂] at hex
    linear_combination -hex
  have hu_sp_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = γ ^ 2 := by
    rw [hu0, hη₂_mass] at hu_mass
    linear_combination -hu_mass
  let v₂ : Fin 4 → ℂ := ![0, γ⁻¹ * u 1, γ⁻¹ * u 2, γ⁻¹ * u 3]
  have hv₂_0 : v₂ 0 = 0 := rfl
  have hv₂_norm : v₂ 1 ^ 2 + v₂ 2 ^ 2 + v₂ 3 ^ 2 = 1 := by
    dsimp [v₂]
    calc (γ⁻¹ * u 1) ^ 2 + (γ⁻¹ * u 2) ^ 2 + (γ⁻¹ * u 3) ^ 2
        = (γ ^ 2)⁻¹ * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
      _ = (γ ^ 2)⁻¹ * γ ^ 2 := by rw [hu_sp_sq]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hγ)
  obtain ⟨G₂, hG₂, hG₂_e0, hG₂_0, hG₂_1, hG₂_2, hG₂_3⟩ :=
    reduce_spatial_3d_to_e1 v₂ hv₂_0 hv₂_norm
  refine ⟨givensToSpecialComplexLorentz (IsGivens.mul hG₂ hG₁), ?_, ?_⟩
  · change (G₂ * G₁) *ᵥ η₁ = ![α, 0, 0, 0]
    rw [← Matrix.mulVec_mulVec, hG₁_η₁]
    have h_e0_scale : ![α, (0 : ℂ), 0, 0] = α • ![1, 0, 0, 0] := by
      ext k
      fin_cases k <;> simp
    rw [h_e0_scale, Matrix.mulVec_smul, hG₂_e0]
  · change (G₂ * G₁) *ᵥ η₂ = ![β, γ, 0, 0]
    rw [← Matrix.mulVec_mulVec]
    change G₂ *ᵥ u = ![β, γ, 0, 0]
    have hu_dec : u = β • ![1, 0, 0, 0] + γ • v₂ := by
      ext k
      fin_cases k <;> simp [v₂, hu0, mul_inv_cancel_left₀ hγ]
    rw [hu_dec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hG₂_e0]
    have hG₂_v₂ : G₂ *ᵥ v₂ = ![0, 1, 0, 0] := by
      ext k
      fin_cases k <;> simp [hG₂_0, hG₂_1, hG₂_2, hG₂_3]
    rw [hG₂_v₂]
    ext k
    fin_cases k <;> simp

theorem mem_extended_tube_three_of_null_witness {z : Fin 3 → Fin 4 → ℂ} {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ}
    (hζ₁ : 0 < -ζ₁.im) (hζ₂ : 0 < -ζ₂.im) (hξ₁ : 0 < -ξ₁.im) (hξ₂ : 0 < -ξ₂.im)
    (hW₁ : ζ₁ * ζ₂ = complexMinkowskiSq (z 0 - z 1))
    (hW₂ : ξ₁ * ξ₂ = complexMinkowskiSq (z 1 - z 2))
    (hS : ζ₁ * ξ₂ + ζ₂ * ξ₁ =
      complexMinkowskiSq (z 0 - z 2) - complexMinkowskiSq (z 0 - z 1) -
        complexMinkowskiSq (z 1 - z 2))
    (hdet : ζ₁ * ξ₂ - ζ₂ * ξ₁ ≠ 0) :
    z ∈ extended_tube_n 3 := by
  let d₁ : Fin 4 → ℂ := ![(ζ₁ + ζ₂) / 2, (ζ₁ - ζ₂) / 2, 0, 0]
  let d₂ : Fin 4 → ℂ := ![(ξ₁ + ξ₂) / 2, (ξ₁ - ξ₂) / 2, 0, 0]
  let w₀ : Fin 3 → Fin 4 → ℂ := ![d₁ + d₂, d₂, 0]
  have hd₁_cone : (fun k => -(d₁ k).im) ∈ forward_light_cone := by
    have h0 : -(((ζ₁ + ζ₂) / 2).im) = (-ζ₁.im + -ζ₂.im) / 2 := by
      simp [Complex.add_im]
      ring
    have h1 : -(((ζ₁ - ζ₂) / 2).im) = (-ζ₁.im - -ζ₂.im) / 2 := by
      simp [Complex.sub_im]
      ring
    refine ⟨?_, ?_⟩
    · simp only [d₁, Matrix.cons_val_zero]
      linarith [h0, hζ₁, hζ₂]
    · rw [minkowskiInner_explicit]
      simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_im, neg_zero]
      rw [h0, h1]
      nlinarith [hζ₁, hζ₂]
  have hd₂_cone : (fun k => -(d₂ k).im) ∈ forward_light_cone := by
    have h0 : -(((ξ₁ + ξ₂) / 2).im) = (-ξ₁.im + -ξ₂.im) / 2 := by
      simp [Complex.add_im]
      ring
    have h1 : -(((ξ₁ - ξ₂) / 2).im) = (-ξ₁.im - -ξ₂.im) / 2 := by
      simp [Complex.sub_im]
      ring
    refine ⟨?_, ?_⟩
    · simp only [d₂, Matrix.cons_val_zero]
      linarith [h0, hξ₁, hξ₂]
    · rw [minkowskiInner_explicit]
      simp only [d₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_im, neg_zero]
      rw [h0, h1]
      nlinarith [hξ₁, hξ₂]
  have hw₀_fwd : w₀ ∈ forward_tube_n 3 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · have hsub : w₀ 0 - w₀ 1 = d₁ := by ext k; simp [w₀]
      change (fun k => -((w₀ 0 - w₀ 1) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hd₁_cone
    · have hsub : w₀ 1 - w₀ 2 = d₂ := by ext k; simp [w₀]
      change (fun k => -((w₀ 1 - w₀ 2) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hd₂_cone
  have hζ₁_ne : ζ₁ ≠ 0 := fun h => by
    rw [h, Complex.zero_im, neg_zero] at hζ₁
    exact lt_irrefl 0 hζ₁
  have hζ₂_ne : ζ₂ ≠ 0 := fun h => by
    rw [h, Complex.zero_im, neg_zero] at hζ₂
    exact lt_irrefl 0 hζ₂
  obtain ⟨α, hα_sq, hα_ne⟩ := complex_exists_sq_of_ne_zero (mul_ne_zero hζ₁_ne hζ₂_ne)
  let β : ℂ := (ζ₁ * ξ₂ + ζ₂ * ξ₁) / (2 * α)
  let γ : ℂ := (ζ₁ * ξ₂ - ζ₂ * ξ₁) / (2 * α)
  have h2α_ne : 2 * α ≠ 0 := mul_ne_zero (by norm_num) hα_ne
  have hγ_ne : γ ≠ 0 := div_ne_zero hdet h2α_ne
  have hd₁_sq : complexMinkowskiSq d₁ = α ^ 2 := by
    rw [hα_sq, complexMinkowskiSq_explicit]
    simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hd₁₂ : complexMinkowskiBilin d₁ d₂ = α * β := by
    rw [complexMinkowskiBilin_explicit]
    simp only [d₁, d₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [β]
    field_simp [hα_ne]
    ring
  have hd₂_sq : complexMinkowskiSq d₂ = β ^ 2 - γ ^ 2 := by
    rw [complexMinkowskiSq_explicit]
    simp only [d₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [β, γ]
    have h4α : 4 * α ^ 2 = 4 * (ζ₁ * ζ₂) := by rw [hα_sq]
    field_simp [hα_ne]
    linear_combination (ξ₁ * ξ₂) * h4α
  have hη₁_sq : complexMinkowskiSq (z 0 - z 1) = α ^ 2 := by
    rw [hα_sq, hW₁]
  have hη₁₂ : complexMinkowskiBilin (z 0 - z 1) (z 1 - z 2) = α * β := by
    have h_add := complexMinkowskiSq_add (z 0 - z 1) (z 1 - z 2)
    have h02_eq : (z 0 - z 1) + (z 1 - z 2) = z 0 - z 2 := by
      ext k
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [h02_eq] at h_add
    have h2b : 2 * complexMinkowskiBilin (z 0 - z 1) (z 1 - z 2) = ζ₁ * ξ₂ + ζ₂ * ξ₁ := by
      linear_combination -hS - h_add
    dsimp [β]
    field_simp [hα_ne]
    linear_combination h2b
  have hη₂_sq : complexMinkowskiSq (z 1 - z 2) = β ^ 2 - γ ^ 2 := by
    rw [← hW₂]
    dsimp [β, γ]
    have h4α : 4 * α ^ 2 = 4 * (ζ₁ * ζ₂) := by rw [hα_sq]
    field_simp [hα_ne]
    linear_combination (ξ₁ * ξ₂) * h4α
  obtain ⟨Λ_w, hΛw₁, hΛw₂⟩ := exists_lorentz_two_diff_canonical hα_ne hγ_ne hd₁_sq hd₁₂ hd₂_sq
  obtain ⟨Λ_z, hΛz₁, hΛz₂⟩ :=
    exists_lorentz_two_diff_canonical hα_ne hγ_ne hη₁_sq hη₁₂ hη₂_sq
  let Λ : SpecialSpecialComplexLorentzGroup := Λ_z⁻¹ * Λ_w
  have h_inv_mat : Λ_z⁻¹.val.val * Λ_z.val.val = 1 :=
    congrArg (fun g : SpecialSpecialComplexLorentzGroup => g.val.val) (inv_mul_cancel Λ_z)
  have hΛ_d₁ : Λ • d₁ = z 0 - z 1 := by
    have hw_mat : Λ_w.val.val *ᵥ d₁ = Λ_z.val.val *ᵥ (z 0 - z 1) :=
      hΛw₁.trans hΛz₁.symm
    change (Λ_z⁻¹ * Λ_w).val.val *ᵥ d₁ = z 0 - z 1
    have hval : (Λ_z⁻¹ * Λ_w).val.val = Λ_z⁻¹.val.val * Λ_w.val.val := rfl
    rw [hval, ← Matrix.mulVec_mulVec, hw_mat, Matrix.mulVec_mulVec]
    rw [h_inv_mat, Matrix.one_mulVec]
  have hΛ_d₂ : Λ • d₂ = z 1 - z 2 := by
    have hw_mat : Λ_w.val.val *ᵥ d₂ = Λ_z.val.val *ᵥ (z 1 - z 2) :=
      hΛw₂.trans hΛz₂.symm
    change (Λ_z⁻¹ * Λ_w).val.val *ᵥ d₂ = z 1 - z 2
    have hval : (Λ_z⁻¹ * Λ_w).val.val = Λ_z⁻¹.val.val * Λ_w.val.val := rfl
    rw [hval, ← Matrix.mulVec_mulVec, hw_mat, Matrix.mulVec_mulVec]
    rw [h_inv_mat, Matrix.one_mulVec]
  have h_et_w : Λ • w₀ ∈ extended_tube_n 3 :=
    extended_tube_lorentz_invariant 3 Λ (forward_tube_subset_extended_tube_n 3 hw₀_fwd)
  have hz_eq : z = fun i => (Λ • w₀) i + z 2 := by
    funext i
    fin_cases i
    · change z 0 = (Λ • w₀) 0 + z 2
      have h_smul : (Λ • w₀) 0 = Λ • d₁ + Λ • d₂ := by
        change Λ.val.val *ᵥ (d₁ + d₂) = Λ.val.val *ᵥ d₁ + Λ.val.val *ᵥ d₂
        rw [Matrix.mulVec_add]
      have hz0 : z 0 = (z 0 - z 1) + (z 1 - z 2) + z 2 := by
        ext m; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [h_smul, hΛ_d₁, hΛ_d₂, ← hz0]
    · change z 1 = (Λ • w₀) 1 + z 2
      have h_smul : (Λ • w₀) 1 = Λ • d₂ := rfl
      have hz1 : z 1 = (z 1 - z 2) + z 2 := by
        ext m; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [h_smul, hΛ_d₂, ← hz1]
    · change z 2 = (Λ • w₀) 2 + z 2
      have h_smul : (Λ • w₀) 2 = 0 := by
        change Λ.val.val *ᵥ (0 : Fin 4 → ℂ) = 0
        rw [Matrix.mulVec_zero]
      rw [h_smul, zero_add]
  rw [hz_eq]
  exact extended_tube_add_const 3 (z 2) h_et_w

private lemma exists_canonical_sqrt_complex {w : ℂ} (hw : w ≠ 0) :
    ∃ δ : ℂ, δ ^ 2 = w ∧ (0 < δ.im ∨ (δ.im = 0 ∧ 0 < δ.re)) := by
  obtain ⟨δ₀, hδ₀_sq, hδ₀_ne⟩ := complex_exists_sq_of_ne_zero hw
  rcases lt_trichotomy 0 δ₀.im with h_pos | h_zero | h_neg
  · exact ⟨δ₀, hδ₀_sq, Or.inl h_pos⟩
  · have h_re_ne : δ₀.re ≠ 0 := fun h_re0 => hδ₀_ne (Complex.ext h_re0 h_zero.symm)
    rcases lt_or_gt_of_ne h_re_ne with h_re_neg | h_re_pos
    · refine ⟨-δ₀, by rw [neg_sq]; exact hδ₀_sq, Or.inr ⟨?_, ?_⟩⟩
      · simp [h_zero.symm]
      · simp [h_re_neg]
    · exact ⟨δ₀, hδ₀_sq, Or.inr ⟨h_zero.symm, h_re_pos⟩⟩
  · refine ⟨-δ₀, by rw [neg_sq]; exact hδ₀_sq, Or.inl ?_⟩
    simp [h_neg]

private lemma exists_null_witness_of_kw_pos (W₁ W₂ W₃ : ℂ)
    (hI₁ : 0 < W₁.im) (hI₂ : 0 < W₂.im) (hPim : (W₁ * W₂).im < 0)
    (hQ :
      let S := W₁ + W₂ - W₃
      let P := W₁ * W₂
      0 < P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2) :
    ∃ ζ₁ ζ₂ ξ₁ ξ₂ : ℂ,
      0 < -ζ₁.im ∧ 0 < -ζ₂.im ∧ 0 < -ξ₁.im ∧ 0 < -ξ₂.im ∧
      ζ₁ * ζ₂ = W₁ ∧ ξ₁ * ξ₂ = W₂ ∧ ζ₁ * ξ₂ + ζ₂ * ξ₁ = W₃ - W₁ - W₂ ∧
      ζ₁ * ξ₂ - ζ₂ * ξ₁ ≠ 0 := by
  obtain ⟨S, hS_def⟩ : ∃ S : ℂ, S = W₁ + W₂ - W₃ := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P : ℂ, P = W₁ * W₂ := ⟨_, rfl⟩
  have hW₁_ne : W₁ ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hI₁
    exact lt_irrefl 0 hI₁
  have hPim' : P.im < 0 := by rw [hP_def]; exact hPim
  have hQ' : 0 < P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 := by
    rw [hS_def, hP_def]; exact hQ
  have h_disc_ne : S ^ 2 - 4 * P ≠ 0 := by
    intro h0
    have h4P : 4 * P = S ^ 2 := (sub_eq_zero.mp h0).symm
    have h_pre : 4 * P.re = S.re ^ 2 - S.im ^ 2 := by
      have hr := congrArg Complex.re h4P
      simp only [Complex.mul_re, sq, Complex.re_ofNat, Complex.im_ofNat] at hr
      linarith
    have h_pim : 4 * P.im = 2 * S.re * S.im := by
      have hi := congrArg Complex.im h4P
      simp only [Complex.mul_im, sq, Complex.re_ofNat, Complex.im_ofNat] at hi
      linarith
    have h4Q_id : 4 * (P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2) =
        (4 * P.im) ^ 2 / 4 - S.re * S.im * (4 * P.im) + (4 * P.re) * S.im ^ 2 := by ring
    rw [h_pre, h_pim] at h4Q_id
    have h4Q_neg : 4 * (P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2) = -(S.im ^ 4) := by
      linarith [h4Q_id]
    have h_nn : 0 ≤ S.im ^ 4 := by positivity
    linarith [hQ']
  obtain ⟨δ, hδ_sq, hδ_sign⟩ := exists_canonical_sqrt_complex h_disc_ne
  have h_dre : δ.re ^ 2 - δ.im ^ 2 = S.re ^ 2 - S.im ^ 2 - 4 * P.re := by
    have hr := congrArg Complex.re hδ_sq
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hr
    linarith
  have h_dim : 2 * δ.re * δ.im = 2 * S.re * S.im - 4 * P.im := by
    have hi := congrArg Complex.im hδ_sq
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero] at hi
    linarith
  have h4Q_fact : 4 * (P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2) =
      (δ.im ^ 2 - S.im ^ 2) * (δ.re ^ 2 + S.im ^ 2) := by
    have h4P_re : 4 * P.re = S.re ^ 2 - S.im ^ 2 - δ.re ^ 2 + δ.im ^ 2 := by linarith [h_dre]
    have h2P_im : 2 * P.im = S.re * S.im - δ.re * δ.im := by linarith [h_dim]
    calc 4 * (P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2)
        = (2 * P.im) ^ 2 - 2 * S.re * S.im * (2 * P.im) + (4 * P.re) * S.im ^ 2 := by ring
      _ = (S.re * S.im - δ.re * δ.im) ^ 2 - 2 * S.re * S.im * (S.re * S.im - δ.re * δ.im) +
            (S.re ^ 2 - S.im ^ 2 - δ.re ^ 2 + δ.im ^ 2) * S.im ^ 2 := by
          rw [h2P_im, h4P_re]
      _ = (δ.im ^ 2 - S.im ^ 2) * (δ.re ^ 2 + S.im ^ 2) := by ring
  have h_dim_sq_gt : S.im ^ 2 < δ.im ^ 2 := by
    have h_prod_pos : 0 < (δ.im ^ 2 - S.im ^ 2) * (δ.re ^ 2 + S.im ^ 2) := by
      linarith [h4Q_fact, hQ']
    have h_fac_nn : 0 ≤ δ.re ^ 2 + S.im ^ 2 := by positivity
    rcases mul_pos_iff.mp h_prod_pos with ⟨h_a, _⟩ | ⟨_, h_b⟩
    · linarith
    · linarith
  have h_dim_ne : δ.im ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at h_dim_sq_gt
    nlinarith [sq_nonneg S.im]
  have h_dim_pos : 0 < δ.im := by
    rcases hδ_sign with h_pos | ⟨h0, _⟩
    · exact h_pos
    · exact False.elim (h_dim_ne h0)
  have h_abs_sim : |S.im| < δ.im := by
    have h_abs_lt : |S.im| < |δ.im| := sq_lt_sq.mp h_dim_sq_gt
    rwa [abs_of_pos h_dim_pos] at h_abs_lt
  obtain ⟨t₁, ht₁_def⟩ : ∃ t₁ : ℂ, t₁ = (-S + δ) / 2 := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂_def⟩ : ∃ t₂ : ℂ, t₂ = (-S - δ) / 2 := ⟨_, rfl⟩
  have ht₁_im : 0 < t₁.im := by
    have ht1 : t₁.im = (-S.im + δ.im) / 2 := by
      rw [ht₁_def]; simp [Complex.add_im]
    linarith [ht1, (abs_lt.mp h_abs_sim).2]
  have ht₂_im : t₂.im < 0 := by
    have ht2 : t₂.im = (-S.im - δ.im) / 2 := by
      rw [ht₂_def]; simp [Complex.sub_im]
    linarith [ht2, (abs_lt.mp h_abs_sim).1]
  have ht₁_t₂ : t₁ * t₂ = P := by
    rw [ht₁_def, ht₂_def]
    calc ((-S + δ) / 2) * ((-S - δ) / 2) = (S ^ 2 - δ ^ 2) / 4 := by ring
      _ = (S ^ 2 - (S ^ 2 - 4 * P)) / 4 := by rw [hδ_sq]
      _ = P := by ring
  obtain ⟨q, hq_def⟩ : ∃ q : ℂ, q = t₂ / W₁ := ⟨_, rfl⟩
  have hqW₁ : q * W₁ = t₂ := by rw [hq_def]; exact div_mul_cancel₀ t₂ hW₁_ne
  have hqt₁ : q * t₁ = W₂ := by
    rw [hq_def]
    calc (t₂ / W₁) * t₁ = (t₁ * t₂) / W₁ := by ring
      _ = (W₁ * W₂) / W₁ := by rw [ht₁_t₂, hP_def]
      _ = W₂ := mul_div_cancel_left₀ W₂ hW₁_ne
  have h_qP_id : q.im * P.im = t₂.im * W₂.im - W₁.im * t₁.im * (q.re ^ 2 + q.im ^ 2) := by
    have h_t2im : t₂.im = q.re * W₁.im + q.im * W₁.re := by
      rw [← hqW₁, Complex.mul_im]
    have h_w2im : W₂.im = q.re * t₁.im + q.im * t₁.re := by
      rw [← hqt₁, Complex.mul_im]
    have h_w2re : W₂.re = q.re * t₁.re - q.im * t₁.im := by
      rw [← hqt₁, Complex.mul_re]
    have h_pim : P.im = W₁.re * W₂.im + W₁.im * W₂.re := by
      rw [hP_def]; exact Complex.mul_im W₁ W₂
    rw [h_pim, h_w2re]
    have h1 : q.im * W₁.re = t₂.im - q.re * W₁.im := by linarith [h_t2im]
    have h2 : q.im * t₁.re = W₂.im - q.re * t₁.im := by linarith [h_w2im]
    calc q.im * (W₁.re * W₂.im + W₁.im * (q.re * t₁.re - q.im * t₁.im))
        = (q.im * W₁.re) * W₂.im + W₁.im * (q.re * (q.im * t₁.re) - q.im ^ 2 * t₁.im) := by ring
      _ = (t₂.im - q.re * W₁.im) * W₂.im +
            W₁.im * (q.re * (W₂.im - q.re * t₁.im) - q.im ^ 2 * t₁.im) := by rw [h1, h2]
      _ = t₂.im * W₂.im - W₁.im * t₁.im * (q.re ^ 2 + q.im ^ 2) := by ring
  have hq_im : 0 < q.im := by
    have h_rhs_neg : t₂.im * W₂.im - W₁.im * t₁.im * (q.re ^ 2 + q.im ^ 2) < 0 := by
      have h_t2w2 : t₂.im * W₂.im < 0 := mul_neg_of_neg_of_pos ht₂_im hI₂
      have h_sub_nn : 0 ≤ W₁.im * t₁.im * (q.re ^ 2 + q.im ^ 2) :=
        mul_nonneg (mul_nonneg hI₁.le ht₁_im.le) (by positivity)
      linarith
    have h_mul_neg : q.im * P.im < 0 := by linarith [h_qP_id, h_rhs_neg]
    exact pos_of_mul_neg_left h_mul_neg hPim'.le
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ,
      x = max (W₁.re / W₁.im) (max (t₁.re / t₁.im) (-q.re / q.im)) + 1 := ⟨_, rfl⟩
  let ω : ℂ := (x : ℂ) + Complex.I
  have hω_re : ω.re = x := by simp [ω]
  have hω_im : ω.im = 1 := by simp [ω]
  have hω_ne : ω ≠ 0 := fun h => by
    have hi := congrArg Complex.im h
    rw [hω_im, Complex.zero_im] at hi
    exact one_ne_zero hi
  have hx_w1 : W₁.re < W₁.im * x := by
    have hx_gt : W₁.re / W₁.im < x := by
      have h1 : W₁.re / W₁.im ≤ max (W₁.re / W₁.im) (max (t₁.re / t₁.im) (-q.re / q.im)) :=
        le_max_left _ _
      linarith [hx_def]
    exact (div_lt_iff₀' hI₁).mp hx_gt
  have hx_t1 : t₁.re < t₁.im * x := by
    have hx_gt : t₁.re / t₁.im < x := by
      have h1 : t₁.re / t₁.im ≤ max (t₁.re / t₁.im) (-q.re / q.im) := le_max_left _ _
      have h2 := h1.trans (le_max_right (W₁.re / W₁.im) _)
      linarith [hx_def]
    exact (div_lt_iff₀' ht₁_im).mp hx_gt
  have hx_q : 0 < q.im * x + q.re := by
    have hx_gt : -q.re / q.im < x := by
      have h1 : -q.re / q.im ≤ max (t₁.re / t₁.im) (-q.re / q.im) := le_max_right _ _
      have h2 := h1.trans (le_max_right (W₁.re / W₁.im) _)
      linarith [hx_def]
    have h_lt := (div_lt_iff₀' hq_im).mp hx_gt
    linarith
  let ζ₁ : ℂ := -W₁ / ω
  let ζ₂ : ℂ := -ω
  let ξ₁ : ℂ := -t₁ / ω
  let ξ₂ : ℂ := -q * ω
  have h_den : 0 < ω.normSq := by
    rw [Complex.normSq_apply, hω_re, hω_im]
    nlinarith
  refine ⟨ζ₁, ζ₂, ξ₁, ξ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_eq : -ζ₁.im = (W₁ / ω).im := by
      dsimp [ζ₁]; rw [neg_div, Complex.neg_im, neg_neg]
    rw [h_eq, Complex.div_im, ← sub_div, hω_re, hω_im]
    exact div_pos (by linarith [hx_w1]) h_den
  · simp [ζ₂, hω_im]
  · have h_eq : -ξ₁.im = (t₁ / ω).im := by
      dsimp [ξ₁]; rw [neg_div, Complex.neg_im, neg_neg]
    rw [h_eq, Complex.div_im, ← sub_div, hω_re, hω_im]
    exact div_pos (by linarith [hx_t1]) h_den
  · have h_eq : -ξ₂.im = (q * ω).im := by
      dsimp [ξ₂]; rw [neg_mul, Complex.neg_im, neg_neg]
    rw [h_eq, Complex.mul_im, hω_re, hω_im]
    linarith [hx_q]
  · dsimp [ζ₁, ζ₂]
    calc (-W₁ / ω) * (-ω) = W₁ * (ω / ω) := by ring
      _ = W₁ := by rw [div_self hω_ne, mul_one]
  · dsimp [ξ₁, ξ₂]
    calc (-t₁ / ω) * (-q * ω) = (q * t₁) * (ω / ω) := by ring
      _ = W₂ * 1 := by rw [hqt₁, div_self hω_ne]
      _ = W₂ := mul_one W₂
  · dsimp [ζ₁, ζ₂, ξ₁, ξ₂]
    have h_lhs : (-W₁ / ω) * (-q * ω) + (-ω) * (-t₁ / ω) = q * W₁ + t₁ := by
      field_simp [hω_ne]
    rw [h_lhs, hqW₁, ht₁_def, ht₂_def, hS_def]
    ring
  · dsimp [ζ₁, ζ₂, ξ₁, ξ₂]
    have h_lhs : (-W₁ / ω) * (-q * ω) - (-ω) * (-t₁ / ω) = q * W₁ - t₁ := by
      field_simp [hω_ne]
    rw [h_lhs, hqW₁]
    have h_sub : t₂ - t₁ = -δ := by rw [ht₁_def, ht₂_def]; ring
    rw [h_sub]
    intro h0
    have hδ0 := neg_eq_zero.mp h0
    rw [hδ0, Complex.zero_im] at h_dim_pos
    exact lt_irrefl 0 h_dim_pos

theorem mem_extended_tube_three_of_kw_pos {z : Fin 3 → Fin 4 → ℂ}
    (hI₁ : 0 < (complexMinkowskiSq (z 0 - z 1)).im)
    (hI₂ : 0 < (complexMinkowskiSq (z 1 - z 2)).im)
    (hPim : (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im < 0)
    (hQ :
      let W₁ := complexMinkowskiSq (z 0 - z 1)
      let W₂ := complexMinkowskiSq (z 1 - z 2)
      let W₃ := complexMinkowskiSq (z 0 - z 2)
      let S := W₁ + W₂ - W₃
      let P := W₁ * W₂
      0 < P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2) :
    z ∈ extended_tube_n 3 := by
  obtain ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW₁, hW₂, hS, hdet⟩ :=
    exists_null_witness_of_kw_pos (complexMinkowskiSq (z 0 - z 1))
      (complexMinkowskiSq (z 1 - z 2)) (complexMinkowskiSq (z 0 - z 2)) hI₁ hI₂ hPim hQ
  exact mem_extended_tube_three_of_null_witness hζ₁ hζ₂ hξ₁ hξ₂ hW₁ hW₂ hS hdet

def kwPositiveSet3 (π : Equiv.Perm (Fin 3)) : Set (Fin 3 → Fin 4 → ℂ) :=
  { z |
    let w := z ∘ π
    let W₁ := complexMinkowskiSq (w 0 - w 1)
    let W₂ := complexMinkowskiSq (w 1 - w 2)
    let W₃ := complexMinkowskiSq (w 0 - w 2)
    let S := W₁ + W₂ - W₃
    let P := W₁ * W₂
    0 < W₁.im ∧ 0 < W₂.im ∧ P.im < 0 ∧
      0 < P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 }

lemma isOpen_kwPositiveSet3 (π : Equiv.Perm (Fin 3)) : IsOpen (kwPositiveSet3 π) := by
  let W₁f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => complexMinkowskiSq (z (π 0) - z (π 1))
  let W₂f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => complexMinkowskiSq (z (π 1) - z (π 2))
  let W₃f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => complexMinkowskiSq (z (π 0) - z (π 2))
  let Sf : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => W₁f z + W₂f z - W₃f z
  let Pf : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => W₁f z * W₂f z
  have hW₁ : Continuous W₁f :=
    continuous_complexMinkowskiSq.comp ((continuous_apply (π 0)).sub (continuous_apply (π 1)))
  have hW₂ : Continuous W₂f :=
    continuous_complexMinkowskiSq.comp ((continuous_apply (π 1)).sub (continuous_apply (π 2)))
  have hW₃ : Continuous W₃f :=
    continuous_complexMinkowskiSq.comp ((continuous_apply (π 0)).sub (continuous_apply (π 2)))
  have hS : Continuous Sf := (hW₁.add hW₂).sub hW₃
  have hP : Continuous Pf := hW₁.mul hW₂
  have h1 : IsOpen { z : Fin 3 → Fin 4 → ℂ | 0 < (W₁f z).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW₁)
  have h2 : IsOpen { z : Fin 3 → Fin 4 → ℂ | 0 < (W₂f z).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW₂)
  have h3 : IsOpen { z : Fin 3 → Fin 4 → ℂ | (Pf z).im < 0 } :=
    isOpen_lt (Complex.continuous_im.comp hP) continuous_const
  have h4 : IsOpen { z : Fin 3 → Fin 4 → ℂ |
      0 < (Pf z).im ^ 2 - (Sf z).re * (Sf z).im * (Pf z).im + (Pf z).re * (Sf z).im ^ 2 } := by
    refine isOpen_lt continuous_const ?_
    have hc1 : Continuous (fun z => (Pf z).im ^ 2) :=
      (Complex.continuous_im.comp hP).pow 2
    have hc2 : Continuous (fun z => (Sf z).re * (Sf z).im * (Pf z).im) :=
      ((Complex.continuous_re.comp hS).mul (Complex.continuous_im.comp hS)).mul
        (Complex.continuous_im.comp hP)
    have hc3 : Continuous (fun z => (Pf z).re * (Sf z).im ^ 2) :=
      (Complex.continuous_re.comp hP).mul ((Complex.continuous_im.comp hS).pow 2)
    exact (hc1.sub hc2).add hc3
  have h_eq : kwPositiveSet3 π =
      { z | 0 < (W₁f z).im } ∩ ({ z | 0 < (W₂f z).im } ∩ ({ z | (Pf z).im < 0 } ∩
        { z | 0 < (Pf z).im ^ 2 - (Sf z).re * (Sf z).im * (Pf z).im +
          (Pf z).re * (Sf z).im ^ 2 })) := by
    ext z
    simp only [kwPositiveSet3, Set.mem_ofPred_eq, Set.mem_inter_iff, W₁f, W₂f, W₃f, Sf, Pf,
      Function.comp_apply]
  rw [h_eq]
  exact h1.inter (h2.inter (h3.inter h4))

lemma mem_extendedTube_of_mem_kwPositiveSet3 {π : Equiv.Perm (Fin 3)}
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ kwPositiveSet3 π) :
    (z ∘ π) ∈ extended_tube_n 3 := by
  rcases hz with ⟨hI₁, hI₂, hPim, hQ⟩
  exact mem_extended_tube_three_of_kw_pos hI₁ hI₂ hPim hQ

def vHartogs3 : Fin 3 → Fin 4 → ℂ :=
  ![![-2, -1 - Complex.I / 2, -2, (1 : ℂ) / 2 - Complex.I],
    ![0, 0, 0, 0],
    ![(1 : ℂ) / 2 - 2 * Complex.I, -1 + Complex.I / 2,
      (1 : ℂ) / 2 - 2 * Complex.I, -(1 : ℂ) / 2 - Complex.I]]

def hartogsDiscMap3 (z : Fin 3 → Fin 4 → ℂ) (u : ℂ) : Fin 3 → Fin 4 → ℂ :=
  z + u • vHartogs3

lemma contDiff_uncurry_hartogsDiscMap3 :
    ContDiff ℂ 1 (Function.uncurry hartogsDiscMap3) := by
  let L : (Fin 3 → Fin 4 → ℂ) × ℂ →L[ℂ] (Fin 3 → Fin 4 → ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin 3 → Fin 4 → ℂ) ℂ) +
      (ContinuousLinearMap.snd ℂ (Fin 3 → Fin 4 → ℂ) ℂ).smulRight vHartogs3
  have h_eq : Function.uncurry hartogsDiscMap3 = L := by
    ext ⟨z, u⟩ i k
    rfl
  rw [h_eq]
  exact L.contDiff

lemma hartogsDiscMap3_zero (z : Fin 3 → Fin 4 → ℂ) : hartogsDiscMap3 z 0 = z := by
  ext i k
  simp [hartogsDiscMap3]

lemma hartogsDiscMap3_zStar3_sq01 (s : ℝ) (u : ℂ) :
    complexMinkowskiSq
        (hartogsDiscMap3 (particleMixMap s zStar3) u 0 -
          hartogsDiscMap3 (particleMixMap s zStar3) u 1) =
      ((-32 + 48 * s - 24 * s ^ 2 + (-7 + 13 * s) * u.re - (11 - 18 * s) * u.im : ℝ) : ℂ) +
        ((60 - 90 * s + 45 * s ^ 2 + (11 - 18 * s) * u.re + (-7 + 13 * s) * u.im : ℝ) : ℂ) *
          Complex.I := by
  let d : Fin 4 → ℂ :=
    hartogsDiscMap3 (particleMixMap s zStar3) u 0 -
      hartogsDiscMap3 (particleMixMap s zStar3) u 1
  have hd0 : d 0 = -2 * u := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd1 : d 1 =
      5 - 3 * Complex.I - u - (1 / 2 : ℂ) * u * Complex.I -
        (5 / 2 : ℂ) * (s : ℂ) + (3 / 2 : ℂ) * (s : ℂ) * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd2 : d 2 =
      -5 + 3 * Complex.I - 2 * u + 5 * (s : ℂ) - 3 * (s : ℂ) * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd3 : d 3 =
      (1 / 2 : ℂ) * u - u * Complex.I - (5 / 2 : ℂ) * (s : ℂ) +
        (3 / 2 : ℂ) * (s : ℂ) * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    push_cast
    ring
  have h1 : complexMinkowskiSq d =
      -32 + 60 * Complex.I - 7 * u + 11 * u * Complex.I + 48 * (s : ℂ) -
        90 * (s : ℂ) * Complex.I + 13 * (s : ℂ) * u - 18 * (s : ℂ) * u * Complex.I -
        24 * (s : ℂ) ^ 2 + 45 * (s : ℂ) ^ 2 * Complex.I := by
    rw [complexMinkowskiSq_explicit, hd0, hd1, hd2, hd3]
    linear_combination
      (-18 - 3 * u - (5 / 4 : ℂ) * u ^ 2 + 27 * (s : ℂ) + (9 / 2 : ℂ) * (s : ℂ) * u -
        (27 / 2 : ℂ) * (s : ℂ) ^ 2) * Complex.I_sq
  have hu : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := (Complex.re_add_im u).symm
  rw [hu] at h1
  change complexMinkowskiSq d = _
  rw [h1]
  push_cast
  linear_combination (11 * (u.im : ℂ) - 18 * (s : ℂ) * (u.im : ℂ)) * Complex.I_sq

lemma hartogsDiscMap3_zStar3_sq12 (s : ℝ) (u : ℂ) :
    complexMinkowskiSq
        (hartogsDiscMap3 (particleMixMap s zStar3) u 1 -
          hartogsDiscMap3 (particleMixMap s zStar3) u 2) =
      ((-32 + 48 * s - 24 * s ^ 2 + (4 - 2 * s) * u.re - (-16 + 25 * s) * u.im : ℝ) : ℂ) +
        ((60 - 90 * s + 45 * s ^ 2 + (-16 + 25 * s) * u.re + (4 - 2 * s) * u.im : ℝ) : ℂ) *
          Complex.I := by
  let d : Fin 4 → ℂ :=
    hartogsDiscMap3 (particleMixMap s zStar3) u 1 -
      hartogsDiscMap3 (particleMixMap s zStar3) u 2
  have hd0 : d 0 = -(1 / 2 : ℂ) * u + 2 * u * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd1 : d 1 =
      u - (1 / 2 : ℂ) * u * Complex.I + (5 / 2 : ℂ) * (s : ℂ) -
        (3 / 2 : ℂ) * (s : ℂ) * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd2 : d 2 =
      5 - 3 * Complex.I - (1 / 2 : ℂ) * u + 2 * u * Complex.I -
        5 * (s : ℂ) + 3 * (s : ℂ) * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd3 : d 3 =
      -5 + 3 * Complex.I + (1 / 2 : ℂ) * u + u * Complex.I +
        (5 / 2 : ℂ) * (s : ℂ) - (3 / 2 : ℂ) * (s : ℂ) * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have h1 : complexMinkowskiSq d =
      -32 + 60 * Complex.I + 4 * u - 16 * u * Complex.I + 48 * (s : ℂ) -
        90 * (s : ℂ) * Complex.I - 2 * (s : ℂ) * u + 25 * (s : ℂ) * u * Complex.I -
        24 * (s : ℂ) ^ 2 + 45 * (s : ℂ) ^ 2 * Complex.I := by
    rw [complexMinkowskiSq_explicit, hd0, hd1, hd2, hd3]
    linear_combination
      (-18 + 6 * u - (5 / 4 : ℂ) * u ^ 2 + 27 * (s : ℂ) - (21 / 2 : ℂ) * (s : ℂ) * u -
        (27 / 2 : ℂ) * (s : ℂ) ^ 2) * Complex.I_sq
  have hu : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := (Complex.re_add_im u).symm
  rw [hu] at h1
  change complexMinkowskiSq d = _
  rw [h1]
  push_cast
  linear_combination (-16 * (u.im : ℂ) + 25 * (s : ℂ) * (u.im : ℂ)) * Complex.I_sq

lemma hartogsDiscMap3_zStar3_sq02 (s : ℝ) (u : ℂ) :
    complexMinkowskiSq
        (hartogsDiscMap3 (particleMixMap s zStar3) u 0 -
          hartogsDiscMap3 (particleMixMap s zStar3) u 2) =
      ((-32 + 16 * u.re - 4 * u.im : ℝ) : ℂ) +
        ((60 + 4 * u.re + 16 * u.im : ℝ) : ℂ) * Complex.I := by
  let d : Fin 4 → ℂ :=
    hartogsDiscMap3 (particleMixMap s zStar3) u 0 -
      hartogsDiscMap3 (particleMixMap s zStar3) u 2
  have hd0 : d 0 = -(5 / 2 : ℂ) * u + 2 * u * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val,
      ite_eq_right (by decide : (0 : Fin 3) ≠ 1), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd1 : d 1 = 5 - 3 * Complex.I - u * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      ite_eq_right (by decide : (0 : Fin 3) ≠ 1), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd2 : d 2 = -(5 / 2 : ℂ) * u + 2 * u * Complex.I := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val,
      ite_eq_right (by decide : (0 : Fin 3) ≠ 1), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have hd3 : d 3 = -5 + 3 * Complex.I + u := by
    simp only [d, hartogsDiscMap3, particleMixMap, zStar3, xEq3, vHartogs3,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val,
      ite_eq_right (by decide : (0 : Fin 3) ≠ 1), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  have h1 : complexMinkowskiSq d =
      -32 + 60 * Complex.I + 16 * u + 4 * u * Complex.I := by
    rw [complexMinkowskiSq_explicit, hd0, hd1, hd2, hd3]
    linear_combination (-18 - 6 * u - u ^ 2) * Complex.I_sq
  have hu : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := (Complex.re_add_im u).symm
  rw [hu] at h1
  change complexMinkowskiSq d = _
  rw [h1]
  push_cast
  linear_combination (4 * (u.im : ℂ)) * Complex.I_sq

lemma hartogs_W01_bounds {s x y : ℝ} (hs1 : s ≤ 1 / 2)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    -32 + 48 * s - 24 * s ^ 2 + (-7 + 13 * s) * x - (11 - 18 * s) * y < 0 ∧
      0 < 60 - 90 * s + 45 * s ^ 2 + (11 - 18 * s) * x + (-7 + 13 * s) * y := by
  rcases abs_le.mp hx with ⟨hx0, hx1⟩
  rcases abs_le.mp hy with ⟨hy0, hy1⟩
  have ha_nonneg : 0 ≤ 11 - 18 * s := by linarith
  have hb_nonpos : -7 + 13 * s ≤ 0 := by linarith
  have h_ax_hi : (11 - 18 * s) * x ≤ 11 - 18 * s := by nlinarith
  have h_ax_lo : -(11 - 18 * s) ≤ (11 - 18 * s) * x := by nlinarith
  have h_ay_hi : (11 - 18 * s) * y ≤ 11 - 18 * s := by nlinarith
  have h_ay_lo : -(11 - 18 * s) ≤ (11 - 18 * s) * y := by nlinarith
  have h_bx_hi : (-7 + 13 * s) * x ≤ -(-7 + 13 * s) := by nlinarith
  have h_bx_lo : -7 + 13 * s ≤ (-7 + 13 * s) * x := by nlinarith
  have h_by_lo : -7 + 13 * s ≤ (-7 + 13 * s) * y := by nlinarith
  have h_quad : -24 * s ^ 2 + 17 * s - 14 = -24 * (s - 17 / 48) ^ 2 - 1055 / 96 := by ring
  have h_quad2 : 45 * s ^ 2 - 59 * s + 42 = 45 * (s - 59 / 90) ^ 2 + 4079 / 180 := by ring
  constructor <;> nlinarith

lemma hartogs_W12_bounds {s x y : ℝ} (hs1 : s ≤ 1 / 2)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    -32 + 48 * s - 24 * s ^ 2 + (4 - 2 * s) * x - (-16 + 25 * s) * y < 0 ∧
      0 < 60 - 90 * s + 45 * s ^ 2 + (-16 + 25 * s) * x + (4 - 2 * s) * y := by
  rcases abs_le.mp hx with ⟨hx0, hx1⟩
  rcases abs_le.mp hy with ⟨hy0, hy1⟩
  have ha_nonneg : 0 ≤ 4 - 2 * s := by linarith
  have hb_nonpos : -16 + 25 * s ≤ 0 := by linarith
  have h_ax_hi : (4 - 2 * s) * x ≤ 4 - 2 * s := by nlinarith
  have h_ax_lo : -(4 - 2 * s) ≤ (4 - 2 * s) * x := by nlinarith
  have h_ay_lo : -(4 - 2 * s) ≤ (4 - 2 * s) * y := by nlinarith
  have h_bx_lo : -16 + 25 * s ≤ (-16 + 25 * s) * x := by nlinarith
  have h_by_lo : -16 + 25 * s ≤ (-16 + 25 * s) * y := by nlinarith
  have h_by_hi : (-16 + 25 * s) * y ≤ -(-16 + 25 * s) := by nlinarith
  have h_quad : -24 * s ^ 2 + 21 * s - 12 = -24 * (s - 7 / 16) ^ 2 - 237 / 32 := by ring
  have h_quad2 : 45 * s ^ 2 - 63 * s + 40 = 45 * (s - 7 / 10) ^ 2 + 359 / 20 := by ring
  constructor <;> nlinarith

lemma hartogs_W02_bounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    -32 + 16 * x - 4 * y < 0 ∧ 0 < 60 + 4 * x + 16 * y := by
  rcases abs_le.mp hx with ⟨hx0, hx1⟩
  rcases abs_le.mp hy with ⟨hy0, hy1⟩
  constructor <;> linarith

lemma circle_partition_complement {s x y : ℝ} (hcirc : x ^ 2 + y ^ 2 = 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5)
    (h_not2 : ¬ (0 ≤ 2 * y + x ∧ 1 ≤ 4 * y + 11 * s))
    (h_not3 : ¬ (2 * y + x ≤ 0 ∧ 0 ≤ 5 * y - 9 * x)) :
    5 * y - 9 * x ≤ 0 ∧ 4 * y + 11 * s ≤ 1 := by
  by_cases h2yx : 0 ≤ 2 * y + x
  · have h4ys_lt : 4 * y + 11 * s < 1 := by
      by_contra h_ge
      push Not at h_ge
      exact h_not2 ⟨h2yx, h_ge⟩
    refine ⟨?_, le_of_lt h4ys_lt⟩
    have hy_lt : y < 1 / 4 := by linarith
    by_contra h5y_gt
    push Not at h5y_gt
    have hx_lt : x < 5 / 36 := by linarith
    have hx_gt : -1 / 2 < x := by linarith
    have hx2 : x ^ 2 < 1 / 4 := by nlinarith
    have hy2 : y ^ 2 < 1 / 4 := by
      have hy_gt : -1 / 2 < y := by linarith
      nlinarith
    linarith [hcirc, hx2, hy2]
  · push Not at h2yx
    have h5y_lt : 5 * y - 9 * x < 0 := by
      by_contra h_ge
      push Not at h_ge
      exact h_not3 ⟨le_of_lt h2yx, h_ge⟩
    refine ⟨le_of_lt h5y_lt, ?_⟩
    have hy_neg : y < 0 := by linarith
    by_contra h4ys_gt
    push Not at h4ys_gt
    have hy_gt : -3 / 10 < y := by linarith
    have hx_lt : x < 3 / 5 := by linarith
    have hx_gt : -1 / 6 < x := by linarith
    have hx2 : x ^ 2 < 9 / 25 := by nlinarith
    have hy2 : y ^ 2 < 9 / 100 := by nlinarith
    linarith [hcirc, hx2, hy2]

private lemma abs_monomial_le {t x y r : ℝ} (ht : |t| ≤ r) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (a b d : ℕ) : |t ^ a * x ^ b * y ^ d| ≤ r ^ a := by
  have hr : 0 ≤ r := (abs_nonneg t).trans ht
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have hxy : |x| ^ b * |y| ^ d ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg x) hx)).trans
      (pow_le_one₀ (abs_nonneg y) hy)
  calc |t| ^ a * |x| ^ b * |y| ^ d = |t| ^ a * (|x| ^ b * |y| ^ d) := by ring
    _ ≤ r ^ a * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht a) hxy
        (by positivity) (pow_nonneg hr a)
    _ = r ^ a := mul_one _

lemma monomial_add_nonneg {t x y r : ℝ} (ht : |t| ≤ r) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (a b d : ℕ) : 0 ≤ r ^ a + t ^ a * x ^ b * y ^ d := by
  linarith [neg_abs_le (t ^ a * x ^ b * y ^ d), abs_monomial_le ht hx hy a b d]

lemma monomial_sub_nonneg {t x y r : ℝ} (ht : |t| ≤ r) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (a b d : ℕ) : 0 ≤ r ^ a - t ^ a * x ^ b * y ^ d := by
  linarith [le_abs_self (t ^ a * x ^ b * y ^ d), abs_monomial_le ht hx hy a b d]

lemma le_of_eq_add_nonneg {a b s : ℝ} (h : a = s + b) (hs : 0 ≤ s) : b ≤ a := by
  linarith


end

end QFT
