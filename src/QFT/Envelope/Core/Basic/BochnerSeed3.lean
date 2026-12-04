import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.CutArgAndPhase

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

theorem phase4_3_kallen_wightman_domain_summary :
    IsOpen kwSafeOpenSet3 ∧
    IsOpen kallenWightmanDomain3 ∧
    IsConnected kallenWightmanDomain3 ∧
    IsOpen kallenWightmanLift3 ∧
    IsConnected kallenWightmanLift3 ∧
    (∀ (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ},
      W ∈ kallenWightmanDomain3 → permInv3 π W ∈ kallenWightmanDomain3) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {W : Fin 3 → ℂ},
      W ∈ kallenWightmanDomain3 → ((c : ℂ) • W) ∈ kallenWightmanDomain3) ∧
    (∀ {W : Fin 3 → ℂ}, W ∈ kallenWightmanDomain3 → conjInv3 W ∈ kallenWightmanDomain3) ∧
    jostNegOctant3 ⊆ invariantPermutedTube3 ∧
    negReCone3 ⊆ kallenWightmanDomain3 ∧
    acuteEqualPhaseSlice3 ⊆ kallenWightmanDomain3 ∧
    (∀ w : ℂ,
      ((fun _ : Fin 3 => w) ∈ invariantPermutedTube3 ↔
        w ∉ nonnegRealRay ∧ |cutArg w| < Real.pi / 3)) ∧
    (∀ w : ℂ, ((fun _ : Fin 3 => w) ∈ kallenWightmanDomain3 ↔ w ∉ nonnegRealRay)) ∧
    invariantMap3 zStar3 ∈ kallenWightmanDomain3 \ closure invariantPermutedTube3 ∧
    zStar3 ∈ kallenWightmanLift3 \ closure (permutedExtendedTube 3) ∧
    (invariantExtendedTube3 ⊂ invariantPermutedTube3 ∧
      invariantPermutedTube3 ⊂ kallenWightmanDomain3 ∧
      kallenWightmanDomain3 ⊂ invariantCutDomain3) ∧
    (extended_tube_n 3 ⊂ permutedExtendedTube 3 ∧
      permutedExtendedTube 3 ⊂ kallenWightmanLift3 ∧
      kallenWightmanLift3 ⊂ pairwiseCutDomain 3) ∧
    (∀ (W : WightmanFamily Unit) {η : ℂ}, (η = 1 ∨ η = -1) →
      ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
        TubeTranslationInvariant E →
        ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E) →
        ((∃ G : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G kallenWightmanDomain3 ∧
            Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3) ↔
         (∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F kallenWightmanLift3 ∧
            IsComplexPoincareInvariantOn 3 kallenWightmanLift3 F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 3 default)
              (permutedExtendedTube 3)))) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      AnalyticOnNhd ℂ (freeKGTriangle3 m hm) kallenWightmanLift3 ∧
      IsComplexPoincareInvariantOn 3 kallenWightmanLift3 (freeKGTriangle3 m hm) ∧
      (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0)) :=
  ⟨isOpen_kwSafeOpenSet3,
   isOpen_kallenWightmanDomain3,
   isConnected_kallenWightmanDomain3,
   isOpen_kallenWightmanLift3,
   isConnected_kallenWightmanLift3,
   fun π {_} hW => kallenWightmanDomain3_perm_invariant π hW,
   fun {_} hc {_} hW => kallenWightmanDomain3_scale_invariant hc hW,
   fun {_} hW => kallenWightmanDomain3_conj_invariant hW,
   jostNegOctant3_subset_invariantPermutedTube3,
   negReCone3_subset_kallenWightmanDomain3,
   acuteEqualPhaseSlice3_subset_kallenWightmanDomain3,
   mem_invariantPermutedTube3_equilateral_iff,
   mem_kallenWightmanDomain3_equilateral_iff,
   invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure,
   zStar3_mem_kallenWightmanLift3_diff_closure,
   invariant_threePoint_strict_hierarchy,
   config_threePoint_strict_hierarchy,
   fun W {_} hη E hcov htr hperm =>
     (wightman_kallenWightmanDomain3_extension_iff W hη E hcov htr hperm).1,
   fun {_} hm =>
     ⟨(freeKGTriangle3_kallenWightman_witness hm).1,
      (freeKGTriangle3_kallenWightman_witness hm).2.1,
      (freeKGTriangle3_kallenWightman_witness hm).2.2.2.2⟩⟩

def lamArc (α β r : ℝ) (ζ : ℂ) : ℂ :=
  Complex.I * (((β - α) / (2 * Real.pi) : ℝ) : ℂ) -
    ((1 / Real.pi : ℝ) : ℂ) *
      (Complex.log (1 - (r : ℂ) * ζ * Complex.exp (-((α : ℂ) * Complex.I))) -
        Complex.log (1 - (r : ℂ) * ζ * Complex.exp (-((β : ℂ) * Complex.I))))

lemma lamArc_zero (α β r : ℝ) :
    lamArc α β r 0 = Complex.I * (((β - α) / (2 * Real.pi) : ℝ) : ℂ) := by
  simp [lamArc]

private lemma norm_mul_exp_neg_ofReal_mul_I (r θ : ℝ) (ζ : ℂ) :
    ‖(r : ℂ) * ζ * Complex.exp (-((θ : ℂ) * Complex.I))‖ = |r| * ‖ζ‖ := by
  have h_eq : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, norm_mul, h_eq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma one_sub_mem_slitPlane_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma differentiableOn_lamArc (α β : ℝ) {r : ℝ} (hr0 : 0 < r) :
    DifferentiableOn ℂ (lamArc α β r) (Metric.ball (0 : ℂ) r⁻¹) := by
  intro ζ hζ
  have hζ_lt : ‖ζ‖ < r⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hr_zeta : ∀ θ : ℝ, ‖(r : ℂ) * ζ * Complex.exp (-((θ : ℂ) * Complex.I))‖ < 1 := by
    intro θ
    rw [norm_mul_exp_neg_ofReal_mul_I, abs_of_pos hr0]
    exact (mul_lt_mul_of_pos_left hζ_lt hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  have hdiff_sub : ∀ θ : ℝ, DifferentiableAt ℂ
      (fun u : ℂ => 1 - (r : ℂ) * u * Complex.exp (-((θ : ℂ) * Complex.I))) ζ := fun θ =>
    (differentiableAt_const 1).sub
      (((differentiableAt_const (r : ℂ)).mul differentiableAt_id).mul (differentiableAt_const _))
  have hlog : ∀ θ : ℝ, DifferentiableAt ℂ
      (fun u : ℂ => Complex.log (1 - (r : ℂ) * u * Complex.exp (-((θ : ℂ) * Complex.I)))) ζ :=
    fun θ => (hdiff_sub θ).clog (one_sub_mem_slitPlane_of_norm_lt (hr_zeta θ))
  have h_all : DifferentiableAt ℂ (lamArc α β r) ζ :=
    (differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((hlog α).sub (hlog β)))
  exact h_all.differentiableWithinAt

private lemma one_sub_mul_exp_I_factor (r θ : ℝ) :
    1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) *
        ((((1 + r) * Real.sin (θ / 2) : ℝ) : ℂ) +
          (((1 - r) * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.I) := by
  have hexp_half : Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) =
      -Complex.I * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    have hpi2 : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      have h1 : -((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two]
      simp
    have hsplit : (((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, hpi2]
  have hexp_full : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_half, hexp_full, Complex.exp_ofReal_mul_I]
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    norm_cast
    exact Real.cos_sq_add_sin_sq (θ / 2)
  have h_lhs : 1 - (r : ℂ) * (c + s * Complex.I) ^ 2 =
      (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
    calc 1 - (r : ℂ) * (c + s * Complex.I) ^ 2
        = (c ^ 2 + s ^ 2) - (r : ℂ) * (c ^ 2 + 2 * c * s * Complex.I + s ^ 2 * Complex.I ^ 2) := by
            rw [hcs]; ring
      _ = (c ^ 2 + s ^ 2) - (r : ℂ) * (c ^ 2 + 2 * c * s * Complex.I - s ^ 2) := by
            rw [Complex.I_sq]; ring
      _ = (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
            ring
  have h_rot : -Complex.I * (c + s * Complex.I) = s - c * Complex.I := by
    calc -Complex.I * (c + s * Complex.I)
        = -c * Complex.I - s * Complex.I ^ 2 := by ring
      _ = s - c * Complex.I := by rw [Complex.I_sq]; ring
  have h_rhs : -Complex.I * (c + s * Complex.I) *
        ((((1 + r) * Real.sin (θ / 2) : ℝ) : ℂ) +
          (((1 - r) * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.I) =
      (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
    change -Complex.I * (c + s * Complex.I) *
      ((1 + (r : ℂ)) * s + (1 - (r : ℂ)) * c * Complex.I) = _
    rw [h_rot]
    calc (s - c * Complex.I) * ((1 + (r : ℂ)) * s + (1 - (r : ℂ)) * c * Complex.I)
        = (1 + (r : ℂ)) * s ^ 2 - (1 - (r : ℂ)) * c ^ 2 * Complex.I ^ 2 -
            2 * (r : ℂ) * c * s * Complex.I := by ring
      _ = (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
            rw [Complex.I_sq]; ring
  exact h_lhs.trans h_rhs.symm

private lemma arg_one_sub_mul_exp_I {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (θ - Real.pi) / 2 +
        Real.arctan (((1 - r) / (1 + r)) * (Real.cos (θ / 2) / Real.sin (θ / 2))) := by
  have hθ2 : θ / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
  let a : ℝ := (1 + r) * Real.sin (θ / 2)
  let b : ℝ := (1 - r) * Real.cos (θ / 2)
  have ha : 0 < a := mul_pos (by linarith) hsin
  let y : ℝ := ((1 - r) / (1 + r)) * (Real.cos (θ / 2) / Real.sin (θ / 2))
  let v : ℝ := Real.arctan y
  have hy : b = a * y := by
    dsimp [a, b, y]
    field_simp [hsin.ne', (by linarith : (1 + r) ≠ 0)]
  let R : ℝ := a * Real.sqrt (1 + y ^ 2)
  have hR_pos : 0 < R := mul_pos ha (Real.sqrt_pos.mpr (by positivity))
  have hcos_v : R * Real.cos v = a := by
    dsimp [R, v]
    rw [Real.cos_arctan]
    field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
  have hsin_v : R * Real.sin v = b := by
    dsimp [R, v]
    rw [Real.sin_arctan, hy]
    field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
  have hw_eq : (a : ℂ) + (b : ℂ) * Complex.I =
      (R : ℂ) * Complex.exp ((v : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I]
    have hc := congrArg Complex.ofReal hcos_v
    have hs := congrArg Complex.ofReal hsin_v
    push_cast at hc hs ⊢
    rw [← hc, ← hs]
    ring
  let φ : ℝ := (θ - Real.pi) / 2 + v
  have hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hu1 : -(Real.pi / 2) < (θ - Real.pi) / 2 := by linarith [hθ.1]
    have hu2 : (θ - Real.pi) / 2 < Real.pi / 2 := by linarith [hθ.2]
    have hv1 : -(Real.pi / 2) < v := Real.neg_pi_div_two_lt_arctan y
    have hv2 : v < Real.pi / 2 := Real.arctan_lt_pi_div_two y
    dsimp [φ]
    exact ⟨by linarith, by linarith⟩
  have h_prod : 1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [one_sub_mul_exp_I_factor r θ]
    change Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) = _
    rw [hw_eq, ← mul_assoc, mul_comm (Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I)) (R : ℂ),
      mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [φ]
    push_cast
    ring
  rw [h_prod]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hcexp_arg : (Complex.exp ((φ : ℂ) * Complex.I)).arg = φ := by
    rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hφ.1, hφ.2.le⟩
  have hmul_mem : ((R : ℂ).arg + (Complex.exp ((φ : ℂ) * Complex.I)).arg) ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hR_pos.le, zero_add, hcexp_arg]
    exact ⟨hφ.1, hφ.2.le⟩
  rw [Complex.arg_mul hR_ne (Complex.exp_ne_zero _) hmul_mem,
    Complex.arg_ofReal_of_nonneg hR_pos.le, zero_add, hcexp_arg]

private def lamPsi (r x : ℝ) : ℝ :=
  Real.arctan (((1 - r) / (1 + r)) * (Real.cos (x / 2) / Real.sin (x / 2)))

private lemma cot_half_strictAntiOn {a b : ℝ} (ha : 0 < a) (hb : b < 2 * Real.pi) (hab : a < b) :
    Real.cos (b / 2) / Real.sin (b / 2) < Real.cos (a / 2) / Real.sin (a / 2) := by
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hdiff : Real.cos (a / 2) / Real.sin (a / 2) - Real.cos (b / 2) / Real.sin (b / 2) =
      Real.sin ((b - a) / 2) / (Real.sin (a / 2) * Real.sin (b / 2)) := by
    have hsub : (b - a) / 2 = b / 2 - a / 2 := by ring
    rw [hsub, Real.sin_sub]
    field_simp [hsa.ne', hsb.ne']
  have hsin_diff : 0 < Real.sin ((b - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < Real.cos (a / 2) / Real.sin (a / 2) - Real.cos (b / 2) / Real.sin (b / 2) := by
    rw [hdiff]
    exact div_pos hsin_diff (mul_pos hsa hsb)
  linarith

private lemma lamPsi_lt_lamPsi {r a b : ℝ} (hr1 : r < 1) (hr0 : -1 < r)
    (ha : 0 < a) (hb : b < 2 * Real.pi) (hab : a < b) :
    lamPsi r b < lamPsi r a := by
  dsimp [lamPsi]
  rw [Real.arctan_lt_arctan_iff]
  exact mul_lt_mul_of_pos_left (cot_half_strictAntiOn ha hb hab)
    (div_pos (by linarith) (by linarith))

private lemma exp_sub_two_pi_int_mul (x : ℝ) (k : ℤ) :
    Complex.exp (((x - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  have heq : ((x - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (x : ℂ) * Complex.I - (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma arg_one_sub_mul_exp_I_zero (r : ℝ) (hr1 : r < 1) :
    Complex.arg (1 - (r : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) = 0 := by
  have heq : 1 - (r : ℂ) * Complex.exp ((0 : ℝ) * Complex.I) = ((1 - r : ℝ) : ℂ) := by
    simp
  rw [heq]
  exact Complex.arg_ofReal_of_nonneg (by linarith)

private lemma lamArc_im_circleMap (α β r φ : ℝ) :
    (lamArc α β r (circleMap 0 1 φ)).im =
      (β - α) / (2 * Real.pi) - (1 / Real.pi) *
        (Complex.arg (1 - (r : ℂ) * Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I)) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (((φ - β : ℝ) : ℂ) * Complex.I))) := by
  have hc : circleMap (0 : ℂ) 1 φ = Complex.exp ((φ : ℂ) * Complex.I) := by
    simp [circleMap]
  have h1 : (r : ℂ) * circleMap 0 1 φ * Complex.exp (-((α : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I) := by
    rw [hc, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 : (r : ℂ) * circleMap 0 1 φ * Complex.exp (-((β : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((φ - β : ℝ) : ℂ) * Complex.I) := by
    rw [hc, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  dsimp [lamArc]
  rw [h1, h2]
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.log_im]
  ring

lemma lamArc_im_mem_Ioo {α β r : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 2 * Real.pi)
    (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    (lamArc α β r (circleMap 0 1 φ)).im ∈ Set.Ioo 0 1 := by
  rw [lamArc_im_circleMap]
  let k : ℤ := ⌊(φ - α) / (2 * Real.pi)⌋
  let u : ℝ := (φ - α) - (k : ℝ) * (2 * Real.pi)
  have hu_ge : 0 ≤ u := by
    have hk : (k : ℝ) ≤ (φ - α) / (2 * Real.pi) := Int.floor_le _
    have hk' : (k : ℝ) * (2 * Real.pi) ≤ φ - α :=
      (le_div_iff₀ Real.two_pi_pos).mp hk
    dsimp [u]
    linarith
  have hu_lt : u < 2 * Real.pi := by
    have hk : (φ - α) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hk' : φ - α < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp hk
    dsimp [u]
    linarith
  have he1 : Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((u : ℂ) * Complex.I) := by
    dsimp [u]
    exact (exp_sub_two_pi_int_mul (φ - α) k).symm
  let δ : ℝ := β - α
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ2pi : δ < 2 * Real.pi := by dsimp [δ]; linarith
  have he2 : Complex.exp (((φ - β : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((u - δ : ℝ) : ℂ) * Complex.I) := by
    have heq : (φ - β : ℝ) - (k : ℝ) * (2 * Real.pi) = u - δ := by
      dsimp [u, δ]; ring
    rw [← exp_sub_two_pi_int_mul (φ - β) k, heq]
  rw [he1, he2]
  have hδ_eq : β - α = δ := rfl
  rw [hδ_eq]
  rcases eq_or_lt_of_le hu_ge with hu0 | hu_pos
  · rw [← hu0]
    have h0_arg : Complex.arg (1 - (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = 0 := by
      simpa using arg_one_sub_mul_exp_I_zero r hr1
    let v : ℝ := 2 * Real.pi - δ
    have hv_mem : v ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hv_exp : Complex.exp (((0 - δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((v : ℂ) * Complex.I) := by
      have heq : (v : ℝ) - ((1 : ℤ) : ℝ) * (2 * Real.pi) = 0 - δ := by dsimp [v]; ring
      rw [← exp_sub_two_pi_int_mul v 1, heq]
    rw [hv_exp, h0_arg, arg_one_sub_mul_exp_I hr0 hr1 hv_mem]
    change δ / (2 * Real.pi) - 1 / Real.pi * (0 - ((v - Real.pi) / 2 + lamPsi r v)) ∈ Set.Ioo 0 1
    have hval : δ / (2 * Real.pi) - 1 / Real.pi * (0 - ((v - Real.pi) / 2 + lamPsi r v)) =
        1 / 2 + lamPsi r v / Real.pi := by
      dsimp [v]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hval]
    have h1 : -(Real.pi / 2) < lamPsi r v := Real.neg_pi_div_two_lt_arctan _
    have h2 : lamPsi r v < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨by rw [← sub_neg_eq_add]; nlinarith [div_mul_cancel₀ (lamPsi r v) hpi.ne'],
      by nlinarith [div_mul_cancel₀ (lamPsi r v) hpi.ne']⟩
  · rcases lt_trichotomy u δ with hud | hud | hdu
    · let v : ℝ := u + 2 * Real.pi - δ
      have hu_mem : u ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hu_pos, hu_lt⟩
      have hv_mem : v ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
      have huv : u < v := by dsimp [v]; linarith
      have hv_exp : Complex.exp (((u - δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((v : ℂ) * Complex.I) := by
        have heq : (v : ℝ) - ((1 : ℤ) : ℝ) * (2 * Real.pi) = u - δ := by dsimp [v]; ring
        rw [← exp_sub_two_pi_int_mul v 1, heq]
      rw [hv_exp, arg_one_sub_mul_exp_I hr0 hr1 hu_mem, arg_one_sub_mul_exp_I hr0 hr1 hv_mem]
      change δ / (2 * Real.pi) - 1 / Real.pi *
          (((u - Real.pi) / 2 + lamPsi r u) - ((v - Real.pi) / 2 + lamPsi r v)) ∈ Set.Ioo 0 1
      have hval : δ / (2 * Real.pi) - 1 / Real.pi *
          (((u - Real.pi) / 2 + lamPsi r u) - ((v - Real.pi) / 2 + lamPsi r v)) =
          1 - (lamPsi r u - lamPsi r v) / Real.pi := by
        dsimp [v]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hval]
      have hlt : lamPsi r v < lamPsi r u := lamPsi_lt_lamPsi hr1 (by linarith) hu_pos hv_mem.2 huv
      have hu_lo : -(Real.pi / 2) < lamPsi r u := Real.neg_pi_div_two_lt_arctan _
      have hu_hi : lamPsi r u < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hv_lo : -(Real.pi / 2) < lamPsi r v := Real.neg_pi_div_two_lt_arctan _
      have hv_hi : lamPsi r v < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hpi : 0 < Real.pi := Real.pi_pos
      have hq_pos : 0 < (lamPsi r u - lamPsi r v) / Real.pi := div_pos (by linarith) hpi
      have hq_lt1 : (lamPsi r u - lamPsi r v) / Real.pi < 1 := (div_lt_one hpi).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rw [hud, sub_self]
      have h0_arg : Complex.arg (1 - (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = 0 := by
        simpa using arg_one_sub_mul_exp_I_zero r hr1
      have hδ_mem : δ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hδ0, hδ2pi⟩
      rw [h0_arg, arg_one_sub_mul_exp_I hr0 hr1 hδ_mem]
      change δ / (2 * Real.pi) - 1 / Real.pi * (((δ - Real.pi) / 2 + lamPsi r δ) - 0) ∈ Set.Ioo 0 1
      have hval : δ / (2 * Real.pi) - 1 / Real.pi * (((δ - Real.pi) / 2 + lamPsi r δ) - 0) =
          1 / 2 - lamPsi r δ / Real.pi := by
        field_simp [Real.pi_ne_zero]
        ring
      rw [hval]
      have h1 : -(Real.pi / 2) < lamPsi r δ := Real.neg_pi_div_two_lt_arctan _
      have h2 : lamPsi r δ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hpi : 0 < Real.pi := Real.pi_pos
      have h_abs : |lamPsi r δ| / Real.pi < 1 / 2 := by
        rw [div_lt_div_iff₀ hpi two_pos]
        linarith [abs_lt.mpr ⟨h1, h2⟩]
      have hq := abs_lt.mp
        (by simpa [abs_div, abs_of_pos hpi] using h_abs : |lamPsi r δ / Real.pi| < 1 / 2)
      exact ⟨by linarith, by linarith⟩
    · let v : ℝ := u - δ
      have hu_mem : u ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hu_pos, hu_lt⟩
      have hv_mem : v ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
      have hvu : v < u := by dsimp [v]; linarith
      rw [arg_one_sub_mul_exp_I hr0 hr1 hu_mem, arg_one_sub_mul_exp_I hr0 hr1 hv_mem]
      change δ / (2 * Real.pi) - 1 / Real.pi *
          (((u - Real.pi) / 2 + lamPsi r u) - ((v - Real.pi) / 2 + lamPsi r v)) ∈ Set.Ioo 0 1
      have hval : δ / (2 * Real.pi) - 1 / Real.pi *
          (((u - Real.pi) / 2 + lamPsi r u) - ((v - Real.pi) / 2 + lamPsi r v)) =
          (lamPsi r v - lamPsi r u) / Real.pi := by
        dsimp [v]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hval]
      have hlt : lamPsi r u < lamPsi r v := lamPsi_lt_lamPsi hr1 (by linarith) hv_mem.1 hu_lt hvu
      have hu_lo : -(Real.pi / 2) < lamPsi r u := Real.neg_pi_div_two_lt_arctan _
      have hv_hi : lamPsi r v < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hpi : 0 < Real.pi := Real.pi_pos
      exact ⟨div_pos (by linarith) hpi, (div_lt_one hpi).mpr (by linarith)⟩

private lemma abs_arctan_le_abs (y : ℝ) : |Real.arctan y| ≤ |y| := by
  rcases le_total 0 y with hy | hy
  · have ha : 0 ≤ Real.arctan y := Real.arctan_nonneg.mpr hy
    rw [abs_of_nonneg ha, abs_of_nonneg hy]
    calc Real.arctan y ≤ Real.tan (Real.arctan y) := Real.le_tan ha (Real.arctan_lt_pi_div_two y)
      _ = y := Real.tan_arctan y
  · have ha : Real.arctan y ≤ 0 := Real.arctan_le_zero.mpr hy
    rw [abs_of_nonpos ha, abs_of_nonpos hy, ← Real.arctan_neg]
    have ha' : 0 ≤ Real.arctan (-y) := Real.arctan_nonneg.mpr (by linarith)
    calc Real.arctan (-y) ≤ Real.tan (Real.arctan (-y)) :=
          Real.le_tan ha' (Real.arctan_lt_pi_div_two (-y))
      _ = -y := Real.tan_arctan (-y)

private lemma sin_half_ge_of_mem_Icc {γ x : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hx1 : γ ≤ x) (hx2 : x ≤ 2 * Real.pi - γ) :
    Real.sin (γ / 2) ≤ Real.sin (x / 2) := by
  rcases le_total (x / 2) (Real.pi / 2) with h_left | h_right
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h_left (by linarith)
  · rw [← Real.sin_pi_sub (x / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma lamArc_im_le_outside {α β r γ φ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 2 * Real.pi)
    (hr0 : 0 < r) (hr1 : r < 1) (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hφ1 : β + γ ≤ φ) (hφ2 : φ ≤ α + 2 * Real.pi - γ) :
    (lamArc α β r (circleMap 0 1 φ)).im ≤
      (2 / Real.pi) * ((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2)) := by
  rw [lamArc_im_circleMap]
  let u : ℝ := φ - α
  let v : ℝ := φ - β
  have hu_mem : u ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hv_mem : v ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  change (β - α) / (2 * Real.pi) - 1 / Real.pi *
      (Complex.arg (1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
        Complex.arg (1 - (r : ℂ) * Complex.exp ((v : ℂ) * Complex.I))) ≤ _
  rw [arg_one_sub_mul_exp_I hr0 hr1 hu_mem, arg_one_sub_mul_exp_I hr0 hr1 hv_mem]
  change (β - α) / (2 * Real.pi) - 1 / Real.pi *
      (((u - Real.pi) / 2 + lamPsi r u) - ((v - Real.pi) / 2 + lamPsi r v)) ≤ _
  have hval : (β - α) / (2 * Real.pi) - 1 / Real.pi *
      (((u - Real.pi) / 2 + lamPsi r u) - ((v - Real.pi) / 2 + lamPsi r v)) =
      (lamPsi r v - lamPsi r u) / Real.pi := by
    dsimp [u, v]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hval]
  have hsin_γ : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h_bound : ∀ x : ℝ, γ ≤ x → x ≤ 2 * Real.pi - γ →
      |lamPsi r x| ≤ ((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2)) := by
    intro x hx1 hx2
    have hsx : Real.sin (γ / 2) ≤ Real.sin (x / 2) := sin_half_ge_of_mem_Icc hγ0 hγpi hx1 hx2
    have hsx_pos : 0 < Real.sin (x / 2) := hsin_γ.trans_le hsx
    have hcoeff_nn : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith) (by linarith)
    calc |lamPsi r x|
        ≤ |(1 - r) / (1 + r) * (Real.cos (x / 2) / Real.sin (x / 2))| := abs_arctan_le_abs _
      _ = (1 - r) / (1 + r) * (|Real.cos (x / 2)| / Real.sin (x / 2)) := by
          rw [abs_mul, abs_of_nonneg hcoeff_nn, abs_div, abs_of_pos hsx_pos]
      _ ≤ (1 - r) / (1 + r) * (1 / Real.sin (γ / 2)) := by
          gcongr
          exact Real.abs_cos_le_one (x / 2)
  have hbu := h_bound u (by dsimp [u]; linarith) (by dsimp [u]; linarith)
  have hbv := h_bound v (by dsimp [v]; linarith) (by dsimp [v]; linarith)
  have hsub_le : lamPsi r v - lamPsi r u ≤ 2 * (((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2))) := by
    have h1 := abs_le.mp hbv
    have h2 := abs_le.mp hbu
    linarith
  calc (lamPsi r v - lamPsi r u) / Real.pi
      ≤ (2 * (((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2)))) / Real.pi :=
        div_le_div_of_nonneg_right hsub_le Real.pi_pos.le
    _ = (2 / Real.pi) * ((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2)) := by ring

private lemma continuousOn_fderiv_of_differentiableOnC {m : ℕ} {D : Set (Fin m → ℂ)}
    (hD : IsOpen D) {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D) :
    ContinuousOn (fderiv ℂ f) D :=
  Distribution.continuousOn_fderiv_of_differentiableOn hD hf

private def snocC {m : ℕ} (w : Fin m → ℂ) (τ : ℂ) : Fin (m + 1) → ℂ :=
  Fin.snoc w τ

private def initC {m : ℕ} (z : Fin (m + 1) → ℂ) : Fin m → ℂ :=
  fun j => z (Fin.castSucc j)

private def lastC {m : ℕ} (z : Fin (m + 1) → ℂ) : ℂ :=
  z (Fin.last m)

private lemma snocC_initC_lastC {m : ℕ} (z : Fin (m + 1) → ℂ) :
    snocC (initC z) (lastC z) = z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · dsimp [snocC, lastC]; rw [Fin.snoc_last]
  · intro j; dsimp [snocC, initC]; rw [Fin.snoc_castSucc]; rfl

private lemma initC_snocC {m : ℕ} (w : Fin m → ℂ) (τ : ℂ) : initC (snocC w τ) = w := by
  ext j; dsimp [initC, snocC]; rw [Fin.snoc_castSucc]

private lemma lastC_snocC {m : ℕ} (w : Fin m → ℂ) (τ : ℂ) : lastC (snocC w τ) = τ := by
  dsimp [lastC, snocC]; rw [Fin.snoc_last]

private lemma differentiable_initLastC {m : ℕ} :
    Differentiable ℂ (fun z : Fin (m + 1) → ℂ => (initC z, lastC z)) :=
  (differentiable_pi.mpr fun j => differentiable_apply (Fin.castSucc j)).prodMk
    (differentiable_apply (Fin.last m))

private lemma differentiableOn_prod_eqOn_zero_of_convex {m : ℕ}
    {S W : Set ((Fin m → ℂ) × ℂ)} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    {g : (Fin m → ℂ) × ℂ → ℂ} (hg : DifferentiableOn ℂ g S)
    (hW_open : IsOpen W) (hWS : W ⊆ S) (hW_ne : W.Nonempty)
    (hgW : Set.EqOn g 0 W) : Set.EqOn g 0 S := by
  let emb : (Fin m → ℂ) × ℂ → Fin (m + 1) → ℂ := fun p => snocC p.1 p.2
  let proj : (Fin (m + 1) → ℂ) → (Fin m → ℂ) × ℂ := fun z => (initC z, lastC z)
  let S' : Set (Fin (m + 1) → ℂ) := proj ⁻¹' S
  let W' : Set (Fin (m + 1) → ℂ) := proj ⁻¹' W
  have hpe : ∀ p, proj (emb p) = p := fun p =>
    Prod.ext (initC_snocC p.1 p.2) (lastC_snocC p.1 p.2)
  have hS'_open : IsOpen S' := hS_open.preimage differentiable_initLastC.continuous
  have hW'_open : IsOpen W' := hW_open.preimage differentiable_initLastC.continuous
  have hS'_conv : Convex ℝ S' := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change (initC (a • z₁ + b • z₂), lastC (a • z₁ + b • z₂)) ∈ S
    have h_eq : (initC (a • z₁ + b • z₂), lastC (a • z₁ + b • z₂)) =
        a • proj z₁ + b • proj z₂ := by
      refine Prod.ext ?_ ?_
      · ext j; rfl
      · rfl
    rw [h_eq]
    exact hS_conv hz₁ hz₂ ha hb hab
  have hg' : DifferentiableOn ℂ (g ∘ proj) S' :=
    hg.comp differentiable_initLastC.differentiableOn fun _ hz => hz
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hW'_ne : W'.Nonempty := ⟨emb w₀, by change proj (emb w₀) ∈ W; rw [hpe]; exact hw₀⟩
  have h_res := differentiableOnC_eqOn_zero_of_isPreconnected hS'_open hS'_conv.isPreconnected
    hg' hW'_open (fun _ hz => hWS hz) hW'_ne (fun _ hz => hgW hz)
  intro p hp
  have hp' : emb p ∈ S' := by change proj (emb p) ∈ S; rw [hpe]; exact hp
  simpa [proj, emb, hpe] using h_res hp'

private def arcGamma (c₁ c₂ : ℝ) : ℝ := Real.pi * (1 - c₁ - c₂) / 2
private def arcAlpha1 (c₁ c₂ : ℝ) : ℝ := arcGamma c₁ c₂
private def arcBeta1 (c₁ c₂ : ℝ) : ℝ := arcGamma c₁ c₂ + 2 * Real.pi * c₁
private def arcAlpha2 (c₁ c₂ : ℝ) : ℝ := 3 * arcGamma c₁ c₂ + 2 * Real.pi * c₁
private def arcBeta2 (c₁ c₂ : ℝ) : ℝ := 2 * Real.pi - arcGamma c₁ c₂

private def arcPairVec {m : ℕ} (a b : Fin m → ℝ) (c₁ c₂ r : ℝ) (ζ : ℂ) : Fin m → ℂ :=
  fun j =>
    lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r ζ * (a j : ℂ) +
      lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r ζ * (b j : ℂ)

private lemma arcPairVec_zero {m : ℕ} (a b : Fin m → ℝ) (c₁ c₂ r : ℝ) :
    arcPairVec a b c₁ c₂ r 0 =
      fun j => Complex.I * (((c₁ * a j + c₂ * b j : ℝ) : ℂ)) := by
  ext j
  dsimp [arcPairVec]
  rw [lamArc_zero, lamArc_zero]
  have h1 : (arcBeta1 c₁ c₂ - arcAlpha1 c₁ c₂) / (2 * Real.pi) = c₁ := by
    dsimp [arcBeta1, arcAlpha1, arcGamma]
    field_simp [Real.pi_ne_zero]
    ring
  have h2 : (arcBeta2 c₁ c₂ - arcAlpha2 c₁ c₂) / (2 * Real.pi) = c₂ := by
    dsimp [arcBeta2, arcAlpha2, arcGamma]
    field_simp [Real.pi_ne_zero]
    ring
  rw [h1, h2]
  push_cast
  ring

private lemma differentiableOn_arcPairVec {m : ℕ} (a b : Fin m → ℝ) (c₁ c₂ : ℝ) {r : ℝ}
    (hr0 : 0 < r) :
    DifferentiableOn ℂ (arcPairVec a b c₁ c₂ r) (Metric.ball (0 : ℂ) r⁻¹) := by
  refine differentiableOn_pi.mpr fun j => ?_
  exact ((differentiableOn_lamArc _ _ hr0).mul (differentiableOn_const _)).add
    ((differentiableOn_lamArc _ _ hr0).mul (differentiableOn_const _))

private lemma exists_arc_radius {c₁ c₂ ε : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc12 : c₁ + c₂ < 1) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ φ : ℝ,
      (lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r (circleMap 0 1 φ)).im ∈ Set.Ioo 0 1 ∧
      (lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r (circleMap 0 1 φ)).im ∈ Set.Ioo 0 1 ∧
      ((lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r (circleMap 0 1 φ)).im ≤ ε ∨
        (lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r (circleMap 0 1 φ)).im ≤ ε) := by
  let γ := arcGamma c₁ c₂
  have hγ_pos : 0 < γ := by
    dsimp [γ, arcGamma]
    exact div_pos (mul_pos Real.pi_pos (by linarith)) two_pos
  have hγ_pi2 : γ < Real.pi / 2 := by
    dsimp [γ, arcGamma]
    nlinarith [Real.pi_pos]
  have hγ_pi : γ ≤ Real.pi := by linarith
  have hsin_γ : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let Mb : ℝ := (2 / Real.pi) * (1 / Real.sin (γ / 2))
  have hMb_pos : 0 < Mb := mul_pos (div_pos two_pos Real.pi_pos) (one_div_pos.mpr hsin_γ)
  let t : ℝ := min (1 / 2) (ε / (2 * (Mb + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  let r : ℝ := 1 - t
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hα₁ : 0 < arcAlpha1 c₁ c₂ := hγ_pos
  have hαβ₁ : arcAlpha1 c₁ c₂ < arcBeta1 c₁ c₂ := by
    dsimp [arcAlpha1, arcBeta1, γ]
    nlinarith [Real.pi_pos]
  have hβ₁ : arcBeta1 c₁ c₂ < 2 * Real.pi := by
    dsimp [arcBeta1, arcGamma]
    nlinarith [Real.pi_pos]
  have hα₂ : 0 < arcAlpha2 c₁ c₂ := by
    dsimp [arcAlpha2, arcGamma]
    nlinarith [Real.pi_pos]
  have hαβ₂ : arcAlpha2 c₁ c₂ < arcBeta2 c₁ c₂ := by
    dsimp [arcAlpha2, arcBeta2, arcGamma]
    nlinarith [Real.pi_pos]
  have hβ₂ : arcBeta2 c₁ c₂ < 2 * Real.pi := by
    dsimp [arcBeta2]
    change 2 * Real.pi - γ < 2 * Real.pi
    linarith [hγ_pos]
  have h_bound_lt : Mb * ((1 - r) / (1 + r)) ≤ ε := by
    have h1r : 1 - r = t := by dsimp [r]; ring
    have h1pr : 1 ≤ 1 + r := by linarith
    have hdiv_le : (1 - r) / (1 + r) ≤ t := by
      rw [h1r]
      exact div_le_self ht_pos.le h1pr
    have ht_le_eps : t ≤ ε / (2 * (Mb + 1)) := min_le_right _ _
    have h_m : Mb * t ≤ Mb * (ε / (2 * (Mb + 1))) := mul_le_mul_of_nonneg_left ht_le_eps hMb_pos.le
    have h_m2 : Mb * (ε / (2 * (Mb + 1))) ≤ ε := by
      have hden : 0 < 2 * (Mb + 1) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hdiv_le hMb_pos.le).trans (h_m.trans h_m2)
  refine ⟨r, hr0, hr1, fun φ => ?_⟩
  refine ⟨lamArc_im_mem_Ioo hα₁ hαβ₁ hβ₁ hr0 hr1 φ,
    lamArc_im_mem_Ioo hα₂ hαβ₂ hβ₂ hr0 hr1 φ, ?_⟩
  let k : ℤ := ⌊φ / (2 * Real.pi)⌋
  let φ' : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have hφ'_ge : 0 ≤ φ' := by
    have hk : (k : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
    have hk' : (k : ℝ) * (2 * Real.pi) ≤ φ := (le_div_iff₀ Real.two_pi_pos).mp hk
    dsimp [φ']; linarith
  have hφ'_lt : φ' < 2 * Real.pi := by
    have hk : φ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hk' : φ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hk
    dsimp [φ']; linarith
  have hc_eq : circleMap (0 : ℂ) 1 φ' = circleMap 0 1 φ := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    exact exp_sub_two_pi_int_mul φ k
  rcases le_or_gt (arcBeta1 c₁ c₂ + γ) φ' with h_right | h_left
  · left
    rw [← hc_eq]
    have hφ2 : φ' ≤ arcAlpha1 c₁ c₂ + 2 * Real.pi - γ := by
      dsimp [arcAlpha1, γ]
      linarith
    have hle := lamArc_im_le_outside hα₁ hαβ₁ hβ₁ hr0 hr1 hγ_pos hγ_pi h_right hφ2
    calc (lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r (circleMap 0 1 φ')).im
        ≤ (2 / Real.pi) * ((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2)) := hle
      _ = Mb * ((1 - r) / (1 + r)) := by dsimp [Mb]; ring
      _ ≤ ε := h_bound_lt
  · right
    have hc_eq2 : circleMap (0 : ℂ) 1 (φ' + 2 * Real.pi) = circleMap 0 1 φ := by
      rw [← hc_eq]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
      have heq : ((φ' : ℂ) + (2 * Real.pi : ℝ)) * Complex.I =
          (φ' : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [← hc_eq2]
    have hφ1 : arcBeta2 c₁ c₂ + γ ≤ φ' + 2 * Real.pi := by
      dsimp [arcBeta2, γ]
      linarith
    have hφ2 : φ' + 2 * Real.pi ≤ arcAlpha2 c₁ c₂ + 2 * Real.pi - γ := by
      dsimp [arcAlpha2, arcBeta1, γ] at h_left ⊢
      linarith
    have hle := lamArc_im_le_outside hα₂ hαβ₂ hβ₂ hr0 hr1 hγ_pos hγ_pi hφ1 hφ2
    calc (lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r (circleMap 0 1 (φ' + 2 * Real.pi))).im
        ≤ (2 / Real.pi) * ((1 - r) / (1 + r)) * (1 / Real.sin (γ / 2)) := hle
      _ = Mb * ((1 - r) / (1 + r)) := by dsimp [Mb]; ring
      _ ≤ ε := h_bound_lt

private noncomputable def bochnerArcIntegral {m : ℕ} (f : (Fin m → ℂ) → ℂ)
    (ψ : ℂ → Fin m → ℂ) (w : Fin m → ℂ) (τ : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (w + τ • ψ (circleMap 0 1 φ))

private lemma bochnerArcIntegral_eq_self {m : ℕ} {D : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {ψ : ℂ → Fin m → ℂ} (hψ_diff : DifferentiableOn ℂ ψ (Metric.closedBall (0 : ℂ) 1))
    {w : Fin m → ℂ} {τ : ℂ}
    (h_maps : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, w + τ • ψ u ∈ D) :
    bochnerArcIntegral f ψ w τ = f (w + τ • ψ 0) := by
  let g : ℂ → Fin m → ℂ := fun u => w + τ • ψ u
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    (differentiableOn_const w).add ((differentiableOn_const τ).smul hψ_diff)
  have h_comp : DifferentiableOn ℂ (fun u => f (g u)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.comp hg_diff fun u hu => h_maps u hu
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_comp
    (Metric.mem_ball_self zero_lt_one)
  have h_integrand : ∀ φ : ℝ,
      deriv (circleMap (0 : ℂ) 1) φ • ((circleMap 0 1 φ - 0)⁻¹ • f (g (circleMap 0 1 φ))) =
        Complex.I * f (g (circleMap 0 1 φ)) := by
    intro φ
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    have hne : circleMap (0 : ℂ) 1 φ ≠ 0 := by
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
      exact Complex.exp_ne_zero _
    calc (circleMap (0 : ℂ) 1 φ * Complex.I) *
          ((circleMap (0 : ℂ) 1 φ)⁻¹ * f (g (circleMap 0 1 φ)))
        = (circleMap (0 : ℂ) 1 φ * (circleMap (0 : ℂ) 1 φ)⁻¹) *
            (Complex.I * f (g (circleMap 0 1 φ))) := by ring
      _ = Complex.I * f (g (circleMap 0 1 φ)) := by rw [mul_inv_cancel₀ hne, one_mul]
  have h_int_eq : (∮ u in C(0, 1), (u - 0)⁻¹ • f (g u)) =
      Complex.I * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (g (circleMap 0 1 φ)) := by
    change ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap (0 : ℂ) 1) φ • ((circleMap 0 1 φ - 0)⁻¹ • f (g (circleMap 0 1 φ))) = _
    simp_rw [h_integrand]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have h_mul : (2 * Real.pi : ℂ)⁻¹ *
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (g (circleMap 0 1 φ)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ u in C(0, 1), (u - 0)⁻¹ • f (g u)) := by
    rw [h_int_eq, smul_eq_mul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    field_simp [hpi, Complex.I_ne_zero]
  have h_lhs : bochnerArcIntegral f ψ w τ = (2 * Real.pi : ℂ)⁻¹ *
      ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (g (circleMap 0 1 φ)) := rfl
  rw [h_lhs, h_mul, h_cauchy]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  simp only [g, smul_eq_mul]
  field_simp [hpi, Complex.I_ne_zero]

private lemma differentiableOn_bochnerArcIntegral {m : ℕ} {D : Set (Fin m → ℂ)}
    {W : Set (Fin m → ℂ)} {S : Set ℂ}
    (hD_open : IsOpen D) (hW_open : IsOpen W) (hS_open : IsOpen S)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {ψ : ℂ → Fin m → ℂ} (hψ_cont : ContinuousOn ψ (Metric.sphere (0 : ℂ) 1))
    (h_mem : ∀ w ∈ W, ∀ τ ∈ S, ∀ φ : ℝ, w + τ • ψ (circleMap 0 1 φ) ∈ D) :
    DifferentiableOn ℂ (fun p : (Fin m → ℂ) × ℂ => bochnerArcIntegral f ψ p.1 p.2) (W ×ˢ S) := by
  let K_int : (Fin m → ℂ) × ℂ → ℂ := fun p =>
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (p.1 + p.2 • ψ (circleMap 0 1 φ))
  have hK_diff : DifferentiableOn ℂ K_int (W ×ˢ S) := by
    have hdf_cont : ContinuousOn (fderiv ℂ f) D :=
      continuousOn_fderiv_of_differentiableOnC hD_open hf
    have hψ_φ_cont : Continuous (fun φ : ℝ => ψ (circleMap 0 1 φ)) :=
      hψ_cont.comp_continuous (continuous_circleMap 0 1) fun φ => by
        rw [Metric.mem_sphere, circleMap, dist_zero_right, zero_add, Complex.ofReal_one, one_mul,
          Complex.norm_exp_ofReal_mul_I]
    intro p₀ ⟨hp₀W, hp₀S⟩
    rcases Metric.nhds_basis_closedBall.mem_iff.mp ((hW_open.prod hS_open).mem_nhds ⟨hp₀W, hp₀S⟩)
      with ⟨δ, hδ, hδ_sub⟩
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let F : (Fin m → ℂ) × ℂ → ℝ → ℂ := fun p φ => f (p.1 + p.2 • ψ (circleMap 0 1 φ))
    let lin : ℝ → ((Fin m → ℂ) × ℂ →L[ℂ] (Fin m → ℂ)) := fun φ =>
      ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ +
        (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).smulRight (ψ (circleMap 0 1 φ))
    let F' : (Fin m → ℂ) × ℂ → ℝ → (((Fin m → ℂ) × ℂ) →L[ℂ] ℂ) := fun p φ =>
      (fderiv ℂ f (p.1 + p.2 • ψ (circleMap 0 1 φ))).comp (lin φ)
    have hlin_cont : Continuous lin := by
      have hsr : Continuous (fun v : Fin m → ℂ =>
          (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).smulRight v) :=
        ((ContinuousLinearMap.smulRightL ℂ ((Fin m → ℂ) × ℂ) (Fin m → ℂ))
          (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ)).continuous
      exact continuous_const.add (hsr.comp hψ_φ_cont)
    have hmap_cont : Continuous (fun q : ((Fin m → ℂ) × ℂ) × ℝ =>
        q.1.1 + q.1.2 • ψ (circleMap 0 1 q.2)) :=
      (continuous_fst.comp continuous_fst).add
        ((continuous_snd.comp continuous_fst).smul (hψ_φ_cont.comp continuous_snd))
    let K : Set (((Fin m → ℂ) × ℂ) × ℝ) :=
      Metric.closedBall p₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := (isCompact_closedBall p₀ δ).prod isCompact_Icc
    have h_mem_K : ∀ q ∈ K, q.1.1 + q.1.2 • ψ (circleMap 0 1 q.2) ∈ D := fun q hq =>
      h_mem q.1.1 (hδ_sub hq.1).1 q.1.2 (hδ_sub hq.1).2 q.2
    have hF'_cont : ContinuousOn (fun q : ((Fin m → ℂ) × ℂ) × ℝ => F' q.1 q.2) K := by
      have h1 : ContinuousOn (fun q : ((Fin m → ℂ) × ℂ) × ℝ =>
          fderiv ℂ f (q.1.1 + q.1.2 • ψ (circleMap 0 1 q.2))) K :=
        hdf_cont.comp hmap_cont.continuousOn h_mem_K
      have h2 : Continuous (fun q : ((Fin m → ℂ) × ℂ) × ℝ => lin q.2) :=
        hlin_cont.comp continuous_snd
      have h_op : Continuous (fun P : ((Fin m → ℂ) →L[ℂ] ℂ) ×
          (((Fin m → ℂ) × ℂ) →L[ℂ] (Fin m → ℂ)) => P.1.comp P.2) :=
        (ContinuousLinearMap.compL ℂ ((Fin m → ℂ) × ℂ) (Fin m → ℂ) ℂ).continuous₂
      exact h_op.comp_continuousOn (h1.prodMk h2.continuousOn)
    rcases hK_comp.exists_bound_of_continuousOn hF'_cont with ⟨M₀, hM₀⟩
    let M : ℝ := max M₀ 0
    have h_fin_ioc : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ => M) μ :=
      MeasureTheory.integrableOn_const (hs := h_fin_ioc.ne)
    have hF_meas : ∀ p ∈ Metric.ball p₀ δ, MeasureTheory.AEStronglyMeasurable (F p) μ := by
      intro p hp
      have h_cont : Continuous (F p) :=
        hf.continuousOn.comp_continuous
          (continuous_const.add (hψ_φ_cont.const_smul p.2))
          fun φ => h_mem p.1 (hδ_sub (Metric.ball_subset_closedBall hp)).1 p.2
            (hδ_sub (Metric.ball_subset_closedBall hp)).2 φ
      exact h_cont.aestronglyMeasurable
    have hF_int : MeasureTheory.Integrable (F p₀) μ := by
      have h_cont : Continuous (F p₀) :=
        hf.continuousOn.comp_continuous
          (continuous_const.add (hψ_φ_cont.const_smul p₀.2))
          fun φ => h_mem p₀.1 hp₀W p₀.2 hp₀S φ
      exact h_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' p₀) μ := by
      have h_cont : Continuous (F' p₀) := by
        have h_df : Continuous (fun φ : ℝ => fderiv ℂ f (p₀.1 + p₀.2 • ψ (circleMap 0 1 φ))) :=
          hdf_cont.comp_continuous (continuous_const.add (hψ_φ_cont.const_smul p₀.2))
            fun φ => h_mem p₀.1 hp₀W p₀.2 hp₀S φ
        have h_op : Continuous (fun P : ((Fin m → ℂ) →L[ℂ] ℂ) ×
            (((Fin m → ℂ) × ℂ) →L[ℂ] (Fin m → ℂ)) => P.1.comp P.2) :=
          (ContinuousLinearMap.compL ℂ ((Fin m → ℂ) × ℂ) (Fin m → ℂ) ℂ).continuous₂
        exact h_op.comp (h_df.prodMk hlin_cont)
      exact h_cont.aestronglyMeasurable
    have h_bound : ∀ᵐ φ ∂μ, ∀ p ∈ Metric.ball p₀ δ, ‖F' p φ‖ ≤ M := by
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun φ hφ p hp => ?_
      exact (hM₀ (p, φ) ⟨Metric.ball_subset_closedBall hp, Set.Ioc_subset_Icc_self hφ⟩).trans
        (le_max_left M₀ 0)
    have h_diff : ∀ᵐ φ ∂μ, ∀ p ∈ Metric.ball p₀ δ, HasFDerivAt (fun q => F q φ) (F' p φ) p := by
      refine Filter.Eventually.of_forall fun φ p hp => ?_
      have hp_WS : p ∈ W ×ˢ S := hδ_sub (Metric.ball_subset_closedBall hp)
      have hzD : p.1 + p.2 • ψ (circleMap 0 1 φ) ∈ D := h_mem p.1 hp_WS.1 p.2 hp_WS.2 φ
      have hdf_at : HasFDerivAt f (fderiv ℂ f (p.1 + p.2 • ψ (circleMap 0 1 φ)))
          (p.1 + p.2 • ψ (circleMap 0 1 φ)) :=
        ((hf _ hzD).differentiableAt (hD_open.mem_nhds hzD)).hasFDerivAt
      have h_inner : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ => q.1 + q.2 • ψ (circleMap 0 1 φ))
          (lin φ) p :=
        hasFDerivAt_fst.add (hasFDerivAt_snd.smul_const _)
      exact hdf_at.comp p h_inner
    have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p₀ hδ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hδ) hF_meas) hF_int hF'_meas
      h_bound h_bound_int h_diff
    exact h_res.differentiableAt.differentiableWithinAt
  change DifferentiableOn ℂ (fun p : (Fin m → ℂ) × ℂ => (2 * Real.pi : ℂ)⁻¹ * K_int p) (W ×ˢ S)
  exact hK_diff.const_mul _

private lemma norm_reVec_le {m : ℕ} (v : Fin m → ℂ) :
    ‖fun j => (v j).re‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro j
  exact (Complex.abs_re_le_norm (v j)).trans (norm_le_pi_norm v j)

private lemma abs_sub_clamp_le {x σ : ℝ} (hσ : 0 < σ) (hx1 : -σ < x) (hx2 : x < 1 + σ) :
    |x - min 1 (max 0 x)| ≤ σ := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have hmax : max (0 : ℝ) x = 0 := max_eq_left hx0
    have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
    rw [hmax, hmin, sub_zero, abs_of_nonpos hx0]
    linarith
  · have hmax : max (0 : ℝ) x = x := max_eq_right hx0.le
    rw [hmax]
    rcases le_or_gt x 1 with hx1' | hx1'
    · rw [min_eq_right hx1', sub_self, abs_zero]
      exact hσ.le
    · rw [min_eq_left hx1'.le, abs_of_pos (by linarith)]
      linarith

private lemma bochner_arc_mem_half {m : ℕ} {U : Set (Fin m → ℝ)}
    {p₀ u_base v₁ v₂ re_vec : Fin m → ℝ} {δ σ₀ ε τ_re τ_im l₁ l₂ : ℝ}
    (h_seg : ∀ u ∈ Metric.ball (0 : Fin m → ℝ) δ, ∀ s ∈ Set.Icc (0 : ℝ) 1, p₀ + u + s • v₂ ∈ U)
    (hσ₀_pos : 0 < σ₀) (hre1 : -σ₀ < τ_re) (hre2 : τ_re < 1 + σ₀) (hre_abs : |τ_re| < 2)
    (hl₁ : l₁ ∈ Set.Ioo (0 : ℝ) 1) (hl₁_le : l₁ ≤ ε) (hl₂ : l₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hw_norm : ‖u_base - p₀‖ < δ / 4)
    (hε_v1 : 2 * ε * ‖v₁‖ < δ / 8) (hσ_v2 : σ₀ * ‖v₂‖ < δ / 8)
    (hσ_im : |τ_im| * ‖re_vec‖ < δ / 8) :
    u_base + (τ_re * l₁) • v₁ + (τ_re * l₂) • v₂ + τ_im • re_vec ∈ U := by
  let s : ℝ := min 1 (max 0 (τ_re * l₂))
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hx_lo : -σ₀ < τ_re * l₂ := by
    rcases le_or_gt 0 τ_re with hr | hr
    · linarith [mul_nonneg hr hl₂.1.le, hσ₀_pos]
    · have h1 : τ_re < τ_re * l₂ := by nlinarith [hl₂.2]
      linarith
  have hx_hi : τ_re * l₂ < 1 + σ₀ := by
    rcases le_or_gt 0 τ_re with hr | hr
    · have h1 : τ_re * l₂ ≤ τ_re := by nlinarith [hl₂.2]
      linarith
    · have h1 : τ_re * l₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr.le hl₂.1.le
      linarith [hσ₀_pos]
  let u : Fin m → ℝ := (u_base - p₀) + (τ_re * l₁) • v₁ + (τ_re * l₂ - s) • v₂ + τ_im • re_vec
  have hn1 : ‖(τ_re * l₁) • v₁‖ < δ / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hle : |τ_re * l₁| ≤ 2 * ε := by
      rw [abs_mul, abs_of_pos hl₁.1]
      exact mul_le_mul hre_abs.le hl₁_le hl₁.1.le (by norm_num)
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt hε_v1
  have hn2 : ‖(τ_re * l₂ - s) • v₂‖ < δ / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hle : |τ_re * l₂ - s| ≤ σ₀ := abs_sub_clamp_le hσ₀_pos hx_lo hx_hi
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt hσ_v2
  have hn3 : ‖τ_im • re_vec‖ < δ / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact hσ_im
  have hu_lt : ‖u‖ < δ := by
    have h1 : ‖u‖ ≤ ‖(u_base - p₀) + (τ_re * l₁) • v₁ + (τ_re * l₂ - s) • v₂‖ +
        ‖τ_im • re_vec‖ := norm_add_le _ _
    have h2 : ‖(u_base - p₀) + (τ_re * l₁) • v₁ + (τ_re * l₂ - s) • v₂‖ ≤
        ‖(u_base - p₀) + (τ_re * l₁) • v₁‖ + ‖(τ_re * l₂ - s) • v₂‖ := norm_add_le _ _
    have h3 : ‖(u_base - p₀) + (τ_re * l₁) • v₁‖ ≤ ‖u_base - p₀‖ + ‖(τ_re * l₁) • v₁‖ :=
      norm_add_le _ _
    linarith [norm_nonneg (u_base - p₀)]
  have hu_ball : u ∈ Metric.ball (0 : Fin m → ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu_lt
  have him_eq : u_base + (τ_re * l₁) • v₁ + (τ_re * l₂) • v₂ + τ_im • re_vec = p₀ + u + s • v₂ := by
    ext j
    dsimp only [u]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [him_eq]
  exact h_seg u hu_ball s hs_mem

private lemma bochner_arc_mem_tube {m : ℕ} {U_A U_B : Set (Fin m → ℝ)} {p₀ a b : Fin m → ℝ}
    {δ c₁ c₂ r Mψ σ₀ : ℝ}
    (hδ_pos : 0 < δ) (hMψ_nn : 0 ≤ Mψ)
    (h_seg_A : ∀ u ∈ Metric.ball (0 : Fin m → ℝ) δ, ∀ s ∈ Set.Icc (0 : ℝ) 1, p₀ + u + s • a ∈ U_A)
    (h_seg_B : ∀ u ∈ Metric.ball (0 : Fin m → ℝ) δ, ∀ s ∈ Set.Icc (0 : ℝ) 1, p₀ + u + s • b ∈ U_B)
    (hMψ_cb : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ‖arcPairVec a b c₁ c₂ r ζ‖ ≤ Mψ)
    (hr_arc : ∀ φ : ℝ,
      (lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r (circleMap 0 1 φ)).im ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r (circleMap 0 1 φ)).im ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r (circleMap 0 1 φ)).im ≤
          δ / (16 * (‖a‖ + ‖b‖ + 1)) ∨
       (lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r (circleMap 0 1 φ)).im ≤
          δ / (16 * (‖a‖ + ‖b‖ + 1))))
    (hσ₀_pos : 0 < σ₀) (hσ₀_half : σ₀ ≤ 1 / 2)
    (hσ₀_le : σ₀ ≤ δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) :
    ∀ w ∈ TubeDomain (Metric.ball p₀ (δ / 4)),
      ∀ τ ∈ { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ }, ∀ φ : ℝ,
        w + τ • arcPairVec a b c₁ c₂ r (circleMap 0 1 φ) ∈ TubeDomain (U_A ∪ U_B) := by
  intro w hw τ hτ φ
  let ψ := arcPairVec a b c₁ c₂ r
  let ε : ℝ := δ / (16 * (‖a‖ + ‖b‖ + 1))
  obtain ⟨hl₁, hl₂, hl_or⟩ := hr_arc φ
  let l₁ : ℝ := (lamArc (arcAlpha1 c₁ c₂) (arcBeta1 c₁ c₂) r (circleMap 0 1 φ)).im
  let l₂ : ℝ := (lamArc (arcAlpha2 c₁ c₂) (arcBeta2 c₁ c₂) r (circleMap 0 1 φ)).im
  have hψ_im : (fun j => (ψ (circleMap 0 1 φ) j).im) = l₁ • a + l₂ • b := by
    ext j
    simp only [ψ, arcPairVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rfl
  have hτψ_im : (fun j => (w j + (τ • ψ (circleMap 0 1 φ)) j).im) =
      (fun j => (w j).im) + (τ.re * l₁) • a + (τ.re * l₂) • b +
        τ.im • (fun j => (ψ (circleMap 0 1 φ) j).re) := by
    ext j
    have h0 : (ψ (circleMap 0 1 φ) j).im = l₁ * a j + l₂ * b j := by
      have := congrFun hψ_im j
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im, h0]
    ring
  have hw_norm : ‖(fun j => (w j).im) - p₀‖ < δ / 4 := by
    simpa [TubeDomain, Metric.mem_ball, dist_eq_norm] using hw
  have hre_abs : |τ.re| < 2 := by
    have hre1 : -σ₀ < τ.re := hτ.1.1
    have hre2 : τ.re < 1 + σ₀ := hτ.1.2
    rw [abs_lt]
    constructor <;> linarith [hσ₀_half, hre1, hre2]
  have hψ_circ_cb : circleMap (0 : ℂ) 1 φ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, circleMap, zero_add, Complex.ofReal_one,
      one_mul, Complex.norm_exp_ofReal_mul_I]
  have hre_norm : ‖fun j => (ψ (circleMap 0 1 φ) j).re‖ ≤ Mψ :=
    (norm_reVec_le _).trans (hMψ_cb _ hψ_circ_cb)
  have hden8 : 0 < 8 * (‖a‖ + ‖b‖ + Mψ + 1) := by positivity
  have hden16 : 0 < 16 * (‖a‖ + ‖b‖ + 1) := by positivity
  have hσ_im_le : |τ.im| * ‖fun j => (ψ (circleMap 0 1 φ) j).re‖ < δ / 8 := by
    have h1 : |τ.im| * ‖fun j => (ψ (circleMap 0 1 φ) j).re‖ ≤ σ₀ * Mψ :=
      mul_le_mul hτ.2.le hre_norm (norm_nonneg _) hσ₀_pos.le
    have h_mul : σ₀ * Mψ ≤ (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) * Mψ :=
      mul_le_mul_of_nonneg_right hσ₀_le hMψ_nn
    have h_lt : (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) * Mψ < δ / 8 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden8 (by norm_num)]
      nlinarith [hδ_pos, norm_nonneg a, norm_nonneg b]
    linarith
  have hε_a : 2 * ε * ‖a‖ < δ / 8 := by
    have heq : 2 * ε * ‖a‖ = (δ * (2 * ‖a‖)) / (16 * (‖a‖ + ‖b‖ + 1)) := by dsimp [ε]; ring
    rw [heq, div_lt_div_iff₀ hden16 (by norm_num)]
    nlinarith [hδ_pos, norm_nonneg a, norm_nonneg b]
  have hε_b : 2 * ε * ‖b‖ < δ / 8 := by
    have heq : 2 * ε * ‖b‖ = (δ * (2 * ‖b‖)) / (16 * (‖a‖ + ‖b‖ + 1)) := by dsimp [ε]; ring
    rw [heq, div_lt_div_iff₀ hden16 (by norm_num)]
    nlinarith [hδ_pos, norm_nonneg a, norm_nonneg b]
  have hσ_a : σ₀ * ‖a‖ < δ / 8 := by
    have h_mul : σ₀ * ‖a‖ ≤ (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) * ‖a‖ :=
      mul_le_mul_of_nonneg_right hσ₀_le (norm_nonneg _)
    have h_lt : (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) * ‖a‖ < δ / 8 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden8 (by norm_num)]
      nlinarith [hδ_pos, norm_nonneg b, hMψ_nn]
    linarith
  have hσ_b : σ₀ * ‖b‖ < δ / 8 := by
    have h_mul : σ₀ * ‖b‖ ≤ (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) * ‖b‖ :=
      mul_le_mul_of_nonneg_right hσ₀_le (norm_nonneg _)
    have h_lt : (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1))) * ‖b‖ < δ / 8 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden8 (by norm_num)]
      nlinarith [hδ_pos, norm_nonneg a, hMψ_nn]
    linarith
  change (fun j => (w j + (τ • ψ (circleMap 0 1 φ)) j).im) ∈ U_A ∪ U_B
  rw [hτψ_im]
  rcases hl_or with hl1_le | hl2_le
  · exact Or.inr (bochner_arc_mem_half h_seg_B hσ₀_pos hτ.1.1 hτ.1.2 hre_abs hl₁ hl1_le hl₂
      hw_norm hε_a hσ_b hσ_im_le)
  · have h_comm : (fun j => (w j).im) + (τ.re * l₁) • a + (τ.re * l₂) • b +
        τ.im • (fun j => (ψ (circleMap 0 1 φ) j).re) =
        (fun j => (w j).im) + (τ.re * l₂) • b + (τ.re * l₁) • a +
        τ.im • (fun j => (ψ (circleMap 0 1 φ) j).re) := by abel
    rw [h_comm]
    exact Or.inl (bochner_arc_mem_half h_seg_A hσ₀_pos hτ.1.1 hτ.1.2 hre_abs hl₂ hl2_le hl₁
      hw_norm hε_b hσ_a hσ_im_le)

private lemma bochner_kernel_real_shift {m : ℕ} {p₀ v : Fin m → ℝ} {δ σ₀ ε₀ : ℝ}
    {K : (Fin m → ℂ) → ℂ → ℂ} {f : (Fin m → ℂ) → ℂ}
    (hε₀_pos : 0 < ε₀)
    (hSσ_open : IsOpen { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ })
    (hSσ_conv : Convex ℝ { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ })
    (hε₀_ball_sub : Metric.ball (0 : ℂ) ε₀ ⊆
      { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ })
    (hK_diff : DifferentiableOn ℂ (fun p : (Fin m → ℂ) × ℂ => K p.1 p.2)
      (TubeDomain (Metric.ball p₀ (δ / 4)) ×ˢ
        { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ }))
    (hδ_pos : 0 < δ)
    (hK_small : ∀ w ∈ TubeDomain (Metric.ball p₀ (δ / 4)), ∀ τ ∈ Metric.ball (0 : ℂ) ε₀,
      K w τ = f (w + (Complex.I * τ) • (fun j => (v j : ℂ)))) :
    ∀ (h : ℝ), |h| < ε₀ / 2 →
      ∀ w ∈ TubeDomain (Metric.ball p₀ (δ / 4)),
        ∀ τ ∈ { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ },
          τ - Complex.I * (h : ℂ) ∈
            { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ } →
          K (w - (h : ℂ) • (fun j => (v j : ℂ))) (τ - Complex.I * (h : ℂ)) = K w τ := by
  let S_σ : Set ℂ := { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ }
  let vC : Fin m → ℂ := fun j => (v j : ℂ)
  intro h hh w hw τ hτ hτ'
  change τ ∈ S_σ at hτ
  change τ - Complex.I * (h : ℂ) ∈ S_σ at hτ'
  let S_h : Set ℂ := S_σ ∩ { u : ℂ | u - Complex.I * (h : ℂ) ∈ S_σ }
  have hSh_open : IsOpen S_h := hSσ_open.inter
    (hSσ_open.preimage (continuous_id.sub continuous_const))
  have hSh_conv : Convex ℝ S_h := by
    refine hSσ_conv.inter fun u₁ hu₁ u₂ hu₂ p q hp hq hpq => ?_
    have heq : (p • u₁ + q • u₂) - Complex.I * (h : ℂ) =
        p • (u₁ - Complex.I * (h : ℂ)) + q • (u₂ - Complex.I * (h : ℂ)) := by
      have hpqC : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
      simp only [Complex.real_smul]
      linear_combination (Complex.I * (h : ℂ)) * hpqC
    change (p • u₁ + q • u₂) - Complex.I * (h : ℂ) ∈ S_σ
    rw [heq]
    exact hSσ_conv hu₁ hu₂ hp hq hpq
  let P_prod : Set ((Fin m → ℂ) × ℂ) := TubeDomain (Metric.ball p₀ (δ / 4)) ×ˢ S_h
  let W_prod : Set ((Fin m → ℂ) × ℂ) :=
    TubeDomain (Metric.ball p₀ (δ / 4)) ×ˢ Metric.ball (0 : ℂ) (ε₀ / 2)
  have hP_open : IsOpen P_prod := (isOpen_TubeDomain Metric.isOpen_ball).prod hSh_open
  have hP_conv : Convex ℝ P_prod := (convex_TubeDomain (convex_ball p₀ (δ / 4))).prod hSh_conv
  have hW_open : IsOpen W_prod := (isOpen_TubeDomain Metric.isOpen_ball).prod Metric.isOpen_ball
  have hW_sub : W_prod ⊆ P_prod := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    have hu_lt : ‖u‖ < ε₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hu_ball : u ∈ Metric.ball (0 : ℂ) ε₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hu_lt.trans (half_lt_self hε₀_pos)
    refine ⟨hz, hε₀_ball_sub hu_ball, ?_⟩
    apply hε₀_ball_sub
    rw [Metric.mem_ball, dist_zero_right]
    have h_nh : ‖Complex.I * (h : ℂ)‖ = |h| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖u - Complex.I * (h : ℂ)‖ ≤ ‖u‖ + ‖Complex.I * (h : ℂ)‖ := norm_sub_le _ _
      _ < ε₀ / 2 + ε₀ / 2 := by rw [h_nh]; linarith
      _ = ε₀ := add_halves ε₀
  let wp₀ : Fin m → ℂ := Complex.I • fun j => (p₀ j : ℂ)
  have hwp₀ : wp₀ ∈ TubeDomain (Metric.ball p₀ (δ / 4)) := by
    change (fun j => (wp₀ j).im) ∈ Metric.ball p₀ (δ / 4)
    have heq : (fun j => (wp₀ j).im) = p₀ := by ext j; simp [wp₀]
    rw [heq]
    exact Metric.mem_ball_self (by positivity)
  have hW_ne : W_prod.Nonempty := ⟨(wp₀, 0), hwp₀, Metric.mem_ball_self (half_pos hε₀_pos)⟩
  let Φ : (Fin m → ℂ) × ℂ → ℂ :=
    fun q => K (q.1 - (h : ℂ) • vC) (q.2 - Complex.I * (h : ℂ)) - K q.1 q.2
  have hΦ_diff : DifferentiableOn ℂ Φ P_prod := by
    have hshift_diff : Differentiable ℂ
        (fun q : (Fin m → ℂ) × ℂ => (q.1 - (h : ℂ) • vC, q.2 - Complex.I * (h : ℂ))) :=
      (differentiable_fst.sub (differentiable_const _)).prodMk
        (differentiable_snd.sub (differentiable_const _))
    have h1 : DifferentiableOn ℂ
        (fun q : (Fin m → ℂ) × ℂ => K (q.1 - (h : ℂ) • vC) (q.2 - Complex.I * (h : ℂ))) P_prod :=
      hK_diff.comp hshift_diff.differentiableOn fun q hq => by
        refine ⟨?_, hq.2.2⟩
        change (fun j => ((q.1 - (h : ℂ) • vC) j).im) ∈ Metric.ball p₀ (δ / 4)
        have him : (fun j => ((q.1 - (h : ℂ) • vC) j).im) = fun j => (q.1 j).im := by
          ext j; simp [vC]
        rw [him]
        exact hq.1
    have h2 : DifferentiableOn ℂ (fun q : (Fin m → ℂ) × ℂ => K q.1 q.2) P_prod :=
      hK_diff.mono fun _ hq => ⟨hq.1, hq.2.1⟩
    exact h1.sub h2
  have hΦ_zero : Set.EqOn Φ 0 W_prod := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    have hu_lt : ‖u‖ < ε₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hu_ball : u ∈ Metric.ball (0 : ℂ) ε₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hu_lt.trans (half_lt_self hε₀_pos)
    have hu'_ball : u - Complex.I * (h : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have h_nh : ‖Complex.I * (h : ℂ)‖ = |h| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖u - Complex.I * (h : ℂ)‖ ≤ ‖u‖ + ‖Complex.I * (h : ℂ)‖ := norm_sub_le _ _
        _ < ε₀ / 2 + ε₀ / 2 := by rw [h_nh]; linarith
        _ = ε₀ := add_halves ε₀
    have hz'_tube : z - (h : ℂ) • vC ∈ TubeDomain (Metric.ball p₀ (δ / 4)) := by
      change (fun j => ((z - (h : ℂ) • vC) j).im) ∈ Metric.ball p₀ (δ / 4)
      have him : (fun j => ((z - (h : ℂ) • vC) j).im) = fun j => (z j).im := by
        ext j; simp [vC]
      rw [him]
      exact hz
    change K (z - (h : ℂ) • vC) (u - Complex.I * (h : ℂ)) - K z u = 0
    rw [hK_small _ hz'_tube _ hu'_ball, hK_small _ hz _ hu_ball]
    have h_arg_eq : (z - (h : ℂ) • vC) + (Complex.I * (u - Complex.I * (h : ℂ))) • vC =
        z + (Complex.I * u) • vC := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc z j - (h : ℂ) * vC j + Complex.I * (u - Complex.I * (h : ℂ)) * vC j
          = z j + Complex.I * u * vC j - (Complex.I ^ 2 + 1) * (h : ℂ) * vC j := by ring
        _ = z j + Complex.I * u * vC j := by rw [Complex.I_sq]; ring
    rw [h_arg_eq, sub_self]
  let q₀ : (Fin m → ℂ) × ℂ := (w, τ)
  have hq₀ : q₀ ∈ P_prod := ⟨hw, hτ, hτ'⟩
  have h_res := differentiableOn_prod_eqOn_zero_of_convex hP_open hP_conv hΦ_diff
    hW_open hW_sub hW_ne hΦ_zero hq₀
  change K (w - (h : ℂ) • vC) (τ - Complex.I * (h : ℂ)) - K w τ = 0 at h_res
  exact sub_eq_zero.mp h_res

private lemma bochner_kernel_imag_shift {m : ℕ} {p₀ v : Fin m → ℝ} {δ σ₀ ε₀ : ℝ}
    {K : (Fin m → ℂ) → ℂ → ℂ}
    (hσ₀_pos : 0 < σ₀) (hε₀_pos : 0 < ε₀)
    (hK_diff : DifferentiableOn ℂ (fun p : (Fin m → ℂ) × ℂ => K p.1 p.2)
      (TubeDomain (Metric.ball p₀ (δ / 4)) ×ˢ
        { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ }))
    (hK_real_shift : ∀ (h : ℝ), |h| < ε₀ / 2 →
      ∀ w ∈ TubeDomain (Metric.ball p₀ (δ / 4)),
        ∀ τ ∈ { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ },
          τ - Complex.I * (h : ℂ) ∈
            { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ } →
          K (w - (h : ℂ) • (fun j => (v j : ℂ))) (τ - Complex.I * (h : ℂ)) = K w τ) :
    ∀ (z : Fin m → ℂ), z ∈ TubeDomain (Metric.ball p₀ (δ / 4)) →
      ∀ s₁ ∈ Set.Ioo (-σ₀) (1 + σ₀), ∀ s₂ ∈ Set.Ioo (-σ₀) (1 + σ₀),
        (fun j => (z j).im) - (s₂ - s₁) • v ∈ Metric.ball p₀ (δ / 4) →
          K (z - (Complex.I * ((s₂ - s₁ : ℝ) : ℂ)) • (fun j => (v j : ℂ))) (s₂ : ℂ) =
            K z (s₁ : ℂ) := by
  let S_σ : Set ℂ := { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ }
  let vC : Fin m → ℂ := fun j => (v j : ℂ)
  intro z hz s₁ hs₁ s₂ hs₂ hz'
  let R : Set ℂ := { ζ : ℂ | |ζ.re| < σ₀ ∧
    (fun j => (z j).im - ζ.im * v j) ∈ Metric.ball p₀ (δ / 4) ∧
    s₁ + ζ.im ∈ Set.Ioo (-σ₀) (1 + σ₀) }
  have hR_open : IsOpen R := by
    have h1 : IsOpen { ζ : ℂ | |ζ.re| < σ₀ } :=
      isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_re)
    have h2 : IsOpen { ζ : ℂ | (fun j => (z j).im - ζ.im * v j) ∈ Metric.ball p₀ (δ / 4) } :=
      Metric.isOpen_ball.preimage
        (continuous_pi fun j => continuous_const.sub (Complex.continuous_im.mul continuous_const))
    have h3 : IsOpen { ζ : ℂ | s₁ + ζ.im ∈ Set.Ioo (-σ₀) (1 + σ₀) } :=
      isOpen_Ioo.preimage (continuous_const.add Complex.continuous_im)
    exact h1.inter (h2.inter h3)
  have hR_conv : Convex ℝ R := by
    intro ζ₁ h₁ ζ₂ h₂ p q hp hq hpq
    have hre : (p • ζ₁ + q • ζ₂).re = p * ζ₁.re + q * ζ₂.re := by simp
    have him : (p • ζ₁ + q • ζ₂).im = p * ζ₁.im + q * ζ₂.im := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]
      have htri : |p * ζ₁.re + q * ζ₂.re| ≤ p * |ζ₁.re| + q * |ζ₂.re| := by
        calc |p * ζ₁.re + q * ζ₂.re| ≤ |p * ζ₁.re| + |q * ζ₂.re| := abs_add_le _ _
          _ = p * |ζ₁.re| + q * |ζ₂.re| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      have hlt : p * |ζ₁.re| + q * |ζ₂.re| < p * σ₀ + q * σ₀ := by
        by_cases hp0 : p = 0
        · subst hp0
          have hq1 : q = 1 := by linarith
          subst hq1
          simpa using h₂.1
        · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁.1 hp_pos)
            (mul_le_mul_of_nonneg_left h₂.1.le hq)
      have hsum : p * σ₀ + q * σ₀ = σ₀ := by
        calc p * σ₀ + q * σ₀ = (p + q) * σ₀ := by ring
          _ = σ₀ := by rw [hpq, one_mul]
      linarith
    · rw [him]
      have heq : (fun j => (z j).im - (p * ζ₁.im + q * ζ₂.im) * v j) =
          p • (fun j => (z j).im - ζ₁.im * v j) + q • (fun j => (z j).im - ζ₂.im * v j) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc (z j).im - (p * ζ₁.im + q * ζ₂.im) * v j
            = (p + q) * (z j).im - (p * ζ₁.im + q * ζ₂.im) * v j := by rw [hpq, one_mul]
          _ = p * ((z j).im - ζ₁.im * v j) + q * ((z j).im - ζ₂.im * v j) := by ring
      rw [heq]
      exact (convex_ball p₀ (δ / 4)) h₁.2.1 h₂.2.1 hp hq hpq
    · rw [him]
      have heq : s₁ + (p * ζ₁.im + q * ζ₂.im) = p * (s₁ + ζ₁.im) + q * (s₁ + ζ₂.im) := by
        calc s₁ + (p * ζ₁.im + q * ζ₂.im)
            = (p + q) * s₁ + (p * ζ₁.im + q * ζ₂.im) := by rw [hpq, one_mul]
          _ = p * (s₁ + ζ₁.im) + q * (s₁ + ζ₂.im) := by ring
      rw [heq]
      exact convex_Ioo (-σ₀) (1 + σ₀) h₁.2.2 h₂.2.2 hp hq hpq
  let Φ : ℂ → ℂ := fun ζ => K (z - ζ • vC) ((s₁ : ℂ) - Complex.I * ζ)
  have hΦ_diff : DifferentiableOn ℂ Φ R := by
    have h_pair : Differentiable ℂ
        (fun ζ : ℂ => (z - ζ • vC, (s₁ : ℂ) - Complex.I * ζ)) :=
      ((differentiable_const z).sub (differentiable_id.smul_const vC)).prodMk
        ((differentiable_const _).sub ((differentiable_const Complex.I).mul differentiable_id))
    refine hK_diff.comp h_pair.differentiableOn fun ζ hζ => ⟨?_, ?_⟩
    · change (fun j => ((z - ζ • vC) j).im) ∈ Metric.ball p₀ (δ / 4)
      have him : (fun j => ((z - ζ • vC) j).im) = fun j => (z j).im - ζ.im * v j := by
        ext j; simp [vC]
      rw [him]
      exact hζ.2.1
    · refine ⟨?_, ?_⟩
      · simpa using hζ.2.2
      · have him : ((s₁ : ℂ) - Complex.I * ζ).im = -ζ.re := by simp
        rw [him, abs_neg]
        exact hζ.1
  have h0_R : (0 : ℂ) ∈ R := by
    refine ⟨by simpa using hσ₀_pos, ?_, ?_⟩
    · simpa [TubeDomain] using hz
    · simpa using hs₁
  let ρ : ℝ := min (ε₀ / 2) (min (σ₀ / 2) ((1 + σ₀ - s₁) / 2))
  let ρ₀ : ℝ := min ρ ((s₁ - (-σ₀)) / 2)
  have hρ₀_pos : 0 < ρ₀ := lt_min
    (lt_min (half_pos hε₀_pos) (lt_min (half_pos hσ₀_pos) (half_pos (sub_pos.mpr hs₁.2))))
    (half_pos (sub_pos.mpr hs₁.1))
  have h_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), Φ ζ = K z (s₁ : ℂ) := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hV_open, h0V, hV_sub⟩
    rcases Metric.isOpen_iff.mp hV_open 0 h0V with ⟨η₁, hη₁, h_ball⟩
    let h : ℝ := min (ρ₀ / 2) (η₁ / 2)
    have hh_pos : 0 < h := lt_min (half_pos hρ₀_pos) (half_pos hη₁)
    have hh_lt_ρ₀ : h < ρ₀ := (min_le_left _ _).trans_lt (half_lt_self hρ₀_pos)
    have hh_lt_ε : |h| < ε₀ / 2 := by
      rw [abs_of_pos hh_pos]
      exact hh_lt_ρ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_lt_σ : h < σ₀ := hh_lt_ρ₀.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) |>.trans
        (by linarith [hσ₀_pos]))
    have hs1_S : ((s₁ : ℂ) ∈ S_σ) := ⟨by simpa using hs₁, by simpa using hσ₀_pos⟩
    have hs1'_S : (s₁ : ℂ) - Complex.I * (h : ℂ) ∈ S_σ := ⟨by simpa using hs₁, by
      have him : ((s₁ : ℂ) - Complex.I * (h : ℂ)).im = -h := by simp
      rw [him, abs_neg, abs_of_pos hh_pos]
      exact hh_lt_σ⟩
    have hc_V : (h : ℂ) ∈ V := h_ball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hη₁))
    have hc_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
    refine ⟨(h : ℂ), hV_sub ⟨hc_V, hc_ne⟩, ?_⟩
    exact hK_real_shift h hh_lt_ε z hz (s₁ : ℂ) hs1_S hs1'_S
  have hΦ_an : AnalyticOnNhd ℂ Φ R :=
    (Complex.analyticOnNhd_iff_differentiableOn hR_open).mpr hΦ_diff
  have h_eqOn := hΦ_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    hR_conv.isPreconnected h0_R h_freq
  have hζ_R : Complex.I * ((s₂ - s₁ : ℝ) : ℂ) ∈ R := by
    refine ⟨by simpa using hσ₀_pos, ?_, ?_⟩
    · have him : (Complex.I * ((s₂ - s₁ : ℝ) : ℂ)).im = s₂ - s₁ := by simp
      rw [him]
      exact hz'
    · have him : (Complex.I * ((s₂ - s₁ : ℝ) : ℂ)).im = s₂ - s₁ := by simp
      rw [him, add_sub_cancel]
      exact hs₂
  have h_at := h_eqOn hζ_R
  have h_arg2 : (s₁ : ℂ) - Complex.I * (Complex.I * ((s₂ - s₁ : ℝ) : ℂ)) = (s₂ : ℂ) := by
    rw [← mul_assoc, ← sq, Complex.I_sq, Complex.ofReal_sub]
    ring
  dsimp [Φ] at h_at
  rw [h_arg2] at h_at
  exact h_at

private lemma exists_bochner_convex_chart {m : ℕ} {U_A U_B : Set (Fin m → ℝ)}
    (hA_open : IsOpen U_A) (hB_open : IsOpen U_B)
    (hA_conv : Convex ℝ U_A) (hB_conv : Convex ℝ U_B)
    {p₀ : Fin m → ℝ} (hp₀ : p₀ ∈ U_A ∩ U_B)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (TubeDomain (U_A ∪ U_B)))
    {yA yB : Fin m → ℝ} (hyA : yA ∈ U_A) (hyB : yB ∈ U_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (T : Set (Fin m → ℝ)) (G : (Fin m → ℂ) → ℂ) (δ : ℝ),
      IsOpen T ∧ Convex ℝ T ∧ p₀ ∈ T ∧
      ((1 - t₀) • yA + t₀ • yB ∈ T) ∧
      0 < δ ∧ Metric.ball p₀ δ ⊆ T ∩ (U_A ∩ U_B) ∧
      DifferentiableOn ℂ G (TubeDomain T) ∧
      Set.EqOn G f (TubeDomain (Metric.ball p₀ δ)) := by
  have hηA : ∃ ηA > (0 : ℝ), p₀ + (1 + ηA) • (yA - p₀) ∈ U_A := by
    have h_cont : Continuous (fun t : ℝ => p₀ + t • (yA - p₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : (1 : ℝ) ∈ (fun t : ℝ => p₀ + t • (yA - p₀)) ⁻¹' U_A := by simpa using hyA
    rcases Metric.isOpen_iff.mp (hA_open.preimage h_cont) 1 h1 with ⟨ε, hε, hsub⟩
    refine ⟨ε / 2, half_pos hε, hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < 1 + ε / 2 - 1)]
    linarith
  have hηB : ∃ ηB > (0 : ℝ), p₀ + (1 + ηB) • (yB - p₀) ∈ U_B := by
    have h_cont : Continuous (fun t : ℝ => p₀ + t • (yB - p₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : (1 : ℝ) ∈ (fun t : ℝ => p₀ + t • (yB - p₀)) ⁻¹' U_B := by simpa using hyB
    rcases Metric.isOpen_iff.mp (hB_open.preimage h_cont) 1 h1 with ⟨ε, hε, hsub⟩
    refine ⟨ε / 2, half_pos hε, hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < 1 + ε / 2 - 1)]
    linarith
  rcases hηA with ⟨ηA, hηA_pos, hηA_mem⟩
  rcases hηB with ⟨ηB, hηB_pos, hηB_mem⟩
  let η : ℝ := min ηA ηB
  have hη_pos : 0 < η := lt_min hηA_pos hηB_pos
  let a : Fin m → ℝ := (1 + η) • (yA - p₀)
  let b : Fin m → ℝ := (1 + η) • (yB - p₀)
  have ha_mem : p₀ + a ∈ U_A := by
    have h_comb : p₀ + a = (1 - (1 + η) / (1 + ηA)) • p₀ +
        ((1 + η) / (1 + ηA)) • (p₀ + (1 + ηA) • (yA - p₀)) := by
      have h1 : (1 + ηA : ℝ) ≠ 0 := by linarith
      dsimp [a]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1]
      ring
    rw [h_comb]
    refine hA_conv hp₀.1 hηA_mem ?_ (div_nonneg (by linarith) (by linarith)) (by ring)
    have hle : η ≤ ηA := min_le_left _ _
    have hdiv : (1 + η) / (1 + ηA) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hb_mem : p₀ + b ∈ U_B := by
    have h_comb : p₀ + b = (1 - (1 + η) / (1 + ηB)) • p₀ +
        ((1 + η) / (1 + ηB)) • (p₀ + (1 + ηB) • (yB - p₀)) := by
      have h1 : (1 + ηB : ℝ) ≠ 0 := by linarith
      dsimp [b]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1]
      ring
    rw [h_comb]
    refine hB_conv hp₀.2 hηB_mem ?_ (div_nonneg (by linarith) (by linarith)) (by ring)
    have hle : η ≤ ηB := min_le_right _ _
    have hdiv : (1 + η) / (1 + ηB) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  rcases Metric.isOpen_iff.mp (hA_open.inter hB_open) p₀ hp₀ with ⟨δ₀, hδ₀, hsub₀⟩
  rcases Metric.isOpen_iff.mp hA_open (p₀ + a) ha_mem with ⟨δ₁, hδ₁, hsub₁⟩
  rcases Metric.isOpen_iff.mp hB_open (p₀ + b) hb_mem with ⟨δ₂, hδ₂, hsub₂⟩
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have h_seg_A : ∀ u ∈ Metric.ball (0 : Fin m → ℝ) δ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      p₀ + u + s • a ∈ U_A := by
    intro u hu s hs
    have hu_norm : ‖u‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have h0 : p₀ + u ∈ U_A := (hsub₀ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hu_norm.trans_le (min_le_left _ _))).1
    have h1 : p₀ + u + a ∈ U_A := hsub₁ (by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : (p₀ + u + a) - (p₀ + a) = u := by abel
      rw [heq]
      exact hu_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h_eq : p₀ + u + s • a = (1 - s) • (p₀ + u) + s • (p₀ + u + a) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq]
    exact hA_conv h0 h1 (by linarith [hs.2]) hs.1 (by ring)
  have h_seg_B : ∀ u ∈ Metric.ball (0 : Fin m → ℝ) δ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      p₀ + u + s • b ∈ U_B := by
    intro u hu s hs
    have hu_norm : ‖u‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have h0 : p₀ + u ∈ U_B := (hsub₀ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hu_norm.trans_le (min_le_left _ _))).2
    have h1 : p₀ + u + b ∈ U_B := hsub₂ (by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : (p₀ + u + b) - (p₀ + b) = u := by abel
      rw [heq]
      exact hu_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h_eq : p₀ + u + s • b = (1 - s) • (p₀ + u) + s • (p₀ + u + b) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq]
    exact hB_conv h0 h1 (by linarith [hs.2]) hs.1 (by ring)
  let c₁ : ℝ := (1 - t₀) / (1 + η)
  let c₂ : ℝ := t₀ / (1 + η)
  have hc₁ : 0 < c₁ := div_pos (by linarith [ht₀.2]) (by linarith)
  have hc₂ : 0 < c₂ := div_pos ht₀.1 (by linarith)
  have hc12 : c₁ + c₂ < 1 := by
    dsimp [c₁, c₂]
    have heq : (1 - t₀) / (1 + η) + t₀ / (1 + η) = 1 / (1 + η) := by ring
    rw [heq, div_lt_one (by linarith)]
    linarith
  let v : Fin m → ℝ := c₁ • a + c₂ • b
  have hv_target : p₀ + v = (1 - t₀) • yA + t₀ • yB := by
    have h1 : (1 + η : ℝ) ≠ 0 := by linarith
    ext j
    simp only [v, a, b, c₁, c₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1]
    ring
  let ε : ℝ := δ / (16 * (‖a‖ + ‖b‖ + 1))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  obtain ⟨r, hr0, hr1, hr_arc⟩ := exists_arc_radius hc₁ hc₂ hc12 hε_pos
  let ψ : ℂ → Fin m → ℂ := arcPairVec a b c₁ c₂ r
  have hψ_diff_ball : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r⁻¹) :=
    differentiableOn_arcPairVec a b c₁ c₂ hr0
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) r⁻¹ := by
    intro ζ hζ
    have h1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hlt : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
    simpa [Metric.mem_ball, dist_zero_right] using h1.trans_lt hlt
  have hψ_diff_cb : DifferentiableOn ℂ ψ (Metric.closedBall (0 : ℂ) 1) :=
    hψ_diff_ball.mono hcb_sub
  have hψ_cont_cb : ContinuousOn ψ (Metric.closedBall (0 : ℂ) 1) := hψ_diff_cb.continuousOn
  have hψ_cont_sph : ContinuousOn ψ (Metric.sphere (0 : ℂ) 1) :=
    hψ_cont_cb.mono Metric.sphere_subset_closedBall
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hψ_cont_cb
  let Mψ : ℝ := max M₀ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hMψ_cb : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ‖ψ ζ‖ ≤ Mψ := fun ζ hζ =>
    (hM₀ ζ hζ).trans (le_max_left M₀ 0)
  let σ₀ : ℝ := min (1 / 2) (δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1)))
  have hσ₀_pos : 0 < σ₀ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hσ₀_half : σ₀ ≤ 1 / 2 := min_le_left _ _
  have hσ₀_le : σ₀ ≤ δ / (8 * (‖a‖ + ‖b‖ + Mψ + 1)) := min_le_right _ _
  let S_σ : Set ℂ := { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) ∧ |τ.im| < σ₀ }
  have hSσ_open : IsOpen S_σ := by
    have h1 : IsOpen { τ : ℂ | τ.re ∈ Set.Ioo (-σ₀) (1 + σ₀) } :=
      isOpen_Ioo.preimage Complex.continuous_re
    have h2 : IsOpen { τ : ℂ | |τ.im| < σ₀ } :=
      isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im)
    exact h1.inter h2
  have hSσ_conv : Convex ℝ S_σ := by
    intro τ₁ h₁ τ₂ h₂ p q hp hq hpq
    have hre : (p • τ₁ + q • τ₂).re = p * τ₁.re + q * τ₂.re := by simp
    have him : (p • τ₁ + q • τ₂).im = p * τ₁.im + q * τ₂.im := by simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact convex_Ioo (-σ₀) (1 + σ₀) h₁.1 h₂.1 hp hq hpq
    · rw [him]
      have htri : |p * τ₁.im + q * τ₂.im| ≤ p * |τ₁.im| + q * |τ₂.im| := by
        calc |p * τ₁.im + q * τ₂.im| ≤ |p * τ₁.im| + |q * τ₂.im| := abs_add_le _ _
          _ = p * |τ₁.im| + q * |τ₂.im| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      have h12 : p * |τ₁.im| + q * |τ₂.im| < p * σ₀ + q * σ₀ := by
        by_cases hp0 : p = 0
        · subst hp0
          have hq1 : q = 1 := by linarith
          subst hq1
          simpa using h₂.2
        · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁.2 hp_pos)
            (mul_le_mul_of_nonneg_left h₂.2.le hq)
      have hsum : p * σ₀ + q * σ₀ = σ₀ := by
        calc p * σ₀ + q * σ₀ = (p + q) * σ₀ := by ring
          _ = σ₀ := by rw [hpq, one_mul]
      linarith
  have h_mem_tube : ∀ w ∈ TubeDomain (Metric.ball p₀ (δ / 4)), ∀ τ ∈ S_σ, ∀ φ : ℝ,
      w + τ • ψ (circleMap 0 1 φ) ∈ TubeDomain (U_A ∪ U_B) :=
    bochner_arc_mem_tube hδ_pos hMψ_nn h_seg_A h_seg_B hMψ_cb hr_arc hσ₀_pos hσ₀_half hσ₀_le
  let K : (Fin m → ℂ) → ℂ → ℂ := bochnerArcIntegral f ψ
  have hK_diff : DifferentiableOn ℂ (fun p : (Fin m → ℂ) × ℂ => K p.1 p.2)
      (TubeDomain (Metric.ball p₀ (δ / 4)) ×ˢ S_σ) :=
    differentiableOn_bochnerArcIntegral (isOpen_TubeDomain (hA_open.union hB_open))
      (isOpen_TubeDomain Metric.isOpen_ball) hSσ_open hf hψ_cont_sph h_mem_tube
  let vC : Fin m → ℂ := fun j => (v j : ℂ)
  have hψ0_eq : ψ 0 = Complex.I • vC := by
    ext j
    simp [ψ, arcPairVec_zero, vC, v]
  let ε₀ : ℝ := min (σ₀ / 2) (δ / (8 * (Mψ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hσ₀_pos) (div_pos hδ_pos (by positivity))
  have hε₀_ball_sub : Metric.ball (0 : ℂ) ε₀ ⊆ S_σ := by
    intro τ hτ
    have hτ_lt : ‖τ‖ < ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hτ
    have hlt_half : ‖τ‖ < σ₀ / 2 := hτ_lt.trans_le (min_le_left _ _)
    have hre : |τ.re| < σ₀ / 2 := (Complex.abs_re_le_norm τ).trans_lt hlt_half
    have him : |τ.im| < σ₀ / 2 := (Complex.abs_im_le_norm τ).trans_lt hlt_half
    have hre_abs := abs_lt.mp hre
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hK_small : ∀ w ∈ TubeDomain (Metric.ball p₀ (δ / 4)), ∀ τ ∈ Metric.ball (0 : ℂ) ε₀,
      K w τ = f (w + (Complex.I * τ) • vC) := by
    intro w hw τ hτ
    have hτ_lt : ‖τ‖ < ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hτ
    have h_maps : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, w + τ • ψ u ∈ TubeDomain (U_A ∪ U_B) := by
      intro u hu
      have hw_norm : ‖(fun j => (w j).im) - p₀‖ < δ / 4 := by
        simpa [TubeDomain, Metric.mem_ball, dist_eq_norm] using hw
      have h_sh : ‖fun j => (τ * ψ u j).im‖ < δ / 4 := by
        have h1 : ‖fun j => (τ * ψ u j).im‖ ≤ ‖τ • ψ u‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro j
          exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm (τ • ψ u) j)
        have h2 : ‖τ • ψ u‖ = ‖τ‖ * ‖ψ u‖ := norm_smul τ (ψ u)
        have h3 : ‖τ‖ < δ / (8 * (Mψ + 1)) := hτ_lt.trans_le (min_le_right _ _)
        have h4 : ‖ψ u‖ ≤ Mψ := hMψ_cb u hu
        have hden : 0 < 8 * (Mψ + 1) := by positivity
        have h6 : (δ / (8 * (Mψ + 1))) * Mψ < δ / 4 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num)]
          nlinarith [hδ_pos, hMψ_nn]
        calc ‖fun j => (τ * ψ u j).im‖
            ≤ ‖τ • ψ u‖ := h1
          _ = ‖τ‖ * ‖ψ u‖ := h2
          _ ≤ ‖τ‖ * Mψ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
          _ ≤ (δ / (8 * (Mψ + 1))) * Mψ := mul_le_mul_of_nonneg_right h3.le hMψ_nn
          _ < δ / 4 := h6
      have h_in_ball : (fun j => ((w + τ • ψ u) j).im) ∈ Metric.ball p₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : (fun j => ((w + τ • ψ u) j).im) - p₀ =
            ((fun j => (w j).im) - p₀) + fun j => (τ * ψ u j).im := by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im]
          ring
        rw [heq]
        exact (norm_add_le _ _).trans_lt (by linarith)
      exact Or.inl (hsub₀ (Metric.ball_subset_ball (min_le_left _ _) h_in_ball)).1
    have h_res := bochnerArcIntegral_eq_self hf hψ_diff_cb h_maps
    have h_pt : w + τ • ψ 0 = w + (Complex.I * τ) • vC := by
      rw [hψ0_eq, smul_smul, mul_comm τ Complex.I]
    rwa [h_pt] at h_res
  have hK_real_shift := bochner_kernel_real_shift hε₀_pos hSσ_open hSσ_conv hε₀_ball_sub
    hK_diff hδ_pos hK_small
  have hK_imag_shift := bochner_kernel_imag_shift hσ₀_pos hε₀_pos hK_diff hK_real_shift
  let T : Set (Fin m → ℝ) :=
    { y : Fin m → ℝ | ∃ s ∈ Set.Ioo (-σ₀) (1 + σ₀), y - s • v ∈ Metric.ball p₀ (δ / 4) }
  have hT_open : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨s, hs, hys⟩
    refine ⟨{ y' | y' - s • v ∈ Metric.ball p₀ (δ / 4) }, fun y' hy' => ⟨s, hs, hy'⟩,
      Metric.isOpen_ball.preimage (continuous_id.sub continuous_const), hys⟩
  have hT_conv : Convex ℝ T := by
    rintro y₁ ⟨s₁, hs₁, hy₁⟩ y₂ ⟨s₂, hs₂, hy₂⟩ p q hp hq hpq
    refine ⟨p * s₁ + q * s₂, convex_Ioo (-σ₀) (1 + σ₀) hs₁ hs₂ hp hq hpq, ?_⟩
    have h_eq : (p • y₁ + q • y₂) - (p * s₁ + q * s₂) • v =
        p • (y₁ - s₁ • v) + q • (y₂ - s₂ • v) := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq]
    exact (convex_ball p₀ (δ / 4)) hy₁ hy₂ hp hq hpq
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-σ₀) (1 + σ₀) := ⟨by linarith, by linarith⟩
  have h1_Ioo : (1 : ℝ) ∈ Set.Ioo (-σ₀) (1 + σ₀) := ⟨by linarith, by linarith⟩
  have hδ4_pos : 0 < δ / 4 := div_pos hδ_pos (by norm_num)
  have hp₀_T : p₀ ∈ T :=
    ⟨0, h0_Ioo, by rw [zero_smul, sub_zero]; exact Metric.mem_ball_self hδ4_pos⟩
  have h_target_T : (1 - t₀) • yA + t₀ • yB ∈ T := by
    rw [← hv_target]
    exact ⟨1, h1_Ioo, by rw [one_smul, add_sub_cancel_right]; exact Metric.mem_ball_self hδ4_pos⟩
  have hball_sub : Metric.ball p₀ (δ / 4) ⊆ T ∩ (U_A ∩ U_B) := by
    intro y hy
    refine ⟨⟨0, h0_Ioo, by rw [zero_smul, sub_zero]; exact hy⟩, ?_⟩
    exact hsub₀ (Metric.ball_subset_ball ((div_le_self hδ_pos.le (by norm_num : (1 : ℝ) ≤ 4)).trans
      (min_le_left _ _)) hy)
  classical
  let G : (Fin m → ℂ) → ℂ := fun w =>
    if h : ∃ s ∈ Set.Ioo (-σ₀) (1 + σ₀), (fun j => (w j).im) - s • v ∈ Metric.ball p₀ (δ / 4) then
      let s := Classical.choose h
      K (w - (Complex.I * (s : ℂ)) • vC) (s : ℂ)
    else 0
  have hG_eval : ∀ w : Fin m → ℂ, ∀ s ∈ Set.Ioo (-σ₀) (1 + σ₀),
      (fun j => (w j).im) - s • v ∈ Metric.ball p₀ (δ / 4) →
      G w = K (w - (Complex.I * (s : ℂ)) • vC) (s : ℂ) := by
    intro w s hs hws
    have hex : ∃ t ∈ Set.Ioo (-σ₀) (1 + σ₀), (fun j => (w j).im) - t • v ∈ Metric.ball p₀ (δ / 4) :=
      ⟨s, hs, hws⟩
    dsimp only [G]
    rw [dite_eq_left hex]
    set s₀ := Classical.choose hex
    have hs₀ : s₀ ∈ Set.Ioo (-σ₀) (1 + σ₀) := (Classical.choose_spec hex).1
    have hws₀ : (fun j => (w j).im) - s₀ • v ∈ Metric.ball p₀ (δ / 4) :=
      (Classical.choose_spec hex).2
    let z₁ : Fin m → ℂ := w - (Complex.I * (s : ℂ)) • vC
    have hz₁_in : z₁ ∈ TubeDomain (Metric.ball p₀ (δ / 4)) := by
      change (fun j => (z₁ j).im) ∈ Metric.ball p₀ (δ / 4)
      have him : (fun j => (z₁ j).im) = (fun j => (w j).im) - s • v := by
        ext j; simp [z₁, vC]
      rw [him]; exact hws
    have hz₂_eq : z₁ - (Complex.I * ((s₀ - s : ℝ) : ℂ)) • vC = w - (Complex.I * (s₀ : ℂ)) • vC := by
      ext j
      simp only [z₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
      ring
    have hz₂_im : (fun j => (z₁ j).im) - (s₀ - s) • v ∈ Metric.ball p₀ (δ / 4) := by
      have heq : (fun j => (z₁ j).im) - (s₀ - s) • v = (fun j => (w j).im) - s₀ • v := by
        ext j; simp [z₁, vC]; ring
      rw [heq]; exact hws₀
    have h_inv := hK_imag_shift z₁ hz₁_in s hs s₀ hs₀ hz₂_im
    rw [hz₂_eq] at h_inv
    exact h_inv
  have hG_diff : DifferentiableOn ℂ G (TubeDomain T) := by
    intro w₀ hw₀
    rcases hw₀ with ⟨s, hs, hws⟩
    let V : Set (Fin m → ℂ) :=
      { w : Fin m → ℂ | (fun j => (w j).im) - s • v ∈ Metric.ball p₀ (δ / 4) }
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage
      ((continuous_pi fun j =>
        Complex.continuous_im.comp (continuous_apply j)).sub continuous_const)
    let φ : (Fin m → ℂ) → (Fin m → ℂ) × ℂ := fun w => (w - (Complex.I * (s : ℂ)) • vC, (s : ℂ))
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_id.sub (differentiable_const _)).prodMk (differentiable_const _)
    have h_comp : DifferentiableOn ℂ (fun w => K (φ w).1 (φ w).2) V :=
      hK_diff.comp hφ_diff.differentiableOn fun w hw => by
        refine ⟨?_, ?_⟩
        · change (fun j => ((w - (Complex.I * (s : ℂ)) • vC) j).im) ∈ Metric.ball p₀ (δ / 4)
          have him : (fun j => ((w - (Complex.I * (s : ℂ)) • vC) j).im) =
              (fun j => (w j).im) - s • v := by ext j; simp [vC]
          rw [him]; exact hw
        · refine ⟨?_, ?_⟩
          · exact hs
          · simpa [φ] using hσ₀_pos
    have h_da : DifferentiableAt ℂ (fun w => K (φ w).1 (φ w).2) w₀ :=
      (h_comp w₀ hws).differentiableAt (hV_open.mem_nhds hws)
    have h_ev : G =ᶠ[𝓝 w₀] fun w => K (φ w).1 (φ w).2 :=
      Filter.eventually_of_mem (hV_open.mem_nhds hws) fun w hw => hG_eval w s hs hw
    exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
  have hG_eq : Set.EqOn G f (TubeDomain (Metric.ball p₀ (δ / 4))) := by
    intro w hw
    rw [hG_eval w 0 h0_Ioo (by simpa [TubeDomain] using hw)]
    have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := Metric.mem_ball_self hε₀_pos
    have hw0 : w - (Complex.I * ((0 : ℝ) : ℂ)) • vC = w := by simp
    rw [hw0, Complex.ofReal_zero, hK_small w hw 0 h0_ball]
    simp
  exact ⟨T, G, δ / 4, hT_open, hT_conv, hp₀_T, h_target_T, hδ4_pos, hball_sub, hG_diff, hG_eq⟩

theorem isHolomorphicExtensionDomainC_tubeDomain_convexHull_union {m : ℕ}
    {U_A U_B : Set (Fin m → ℝ)}
    (hA_open : IsOpen U_A) (hB_open : IsOpen U_B)
    (hA_conv : Convex ℝ U_A) (hB_conv : Convex ℝ U_B)
    (hAB_ne : (U_A ∩ U_B).Nonempty) :
    IsHolomorphicExtensionDomainC (TubeDomain (U_A ∪ U_B))
      (TubeDomain (convexHull ℝ (U_A ∪ U_B))) := by
  obtain ⟨p₀, hp₀⟩ := hAB_ne
  let C := convexHull ℝ (U_A ∪ U_B)
  have hC_open : IsOpen C := (hA_open.union hB_open).convexHull
  have hC_conv : Convex ℝ C := convex_convexHull ℝ (U_A ∪ U_B)
  have hp₀_C : p₀ ∈ C := subset_convexHull ℝ (U_A ∪ U_B) (Or.inl hp₀.1)
  have hTC_conn : IsConnected (TubeDomain C) :=
    ⟨⟨Complex.I • fun j => (p₀ j : ℂ), by
      change (fun j => (Complex.I * (p₀ j : ℂ)).im) ∈ C
      simpa using hp₀_C⟩,
     (convex_TubeDomain hC_conv).isPreconnected⟩
  refine ⟨isOpen_TubeDomain hC_open, hTC_conn, ?_, fun f hf => ?_⟩
  · intro z hz
    exact subset_convexHull ℝ (U_A ∪ U_B) hz
  · rcases Metric.isOpen_iff.mp (hA_open.inter hB_open) p₀ hp₀ with ⟨δ₀, hδ₀, hδ₀_sub⟩
    have h_charts : ∀ y ∈ C,
        ∃ (T : Set (Fin m → ℝ)) (G : (Fin m → ℂ) → ℂ) (δ : ℝ),
          IsOpen T ∧ Convex ℝ T ∧ p₀ ∈ T ∧ y ∈ T ∧
          0 < δ ∧ Metric.ball p₀ δ ⊆ T ∩ (U_A ∩ U_B) ∧
          DifferentiableOn ℂ G (TubeDomain T) ∧
          Set.EqOn G f (TubeDomain (Metric.ball p₀ δ)) := by
      intro y hy
      have hC_join : C = convexJoin ℝ U_A U_B :=
        hA_conv.convexHull_union hB_conv ⟨p₀, hp₀.1⟩ ⟨p₀, hp₀.2⟩
      rw [hC_join] at hy
      rcases mem_convexJoin.mp hy with ⟨yA, hyA, yB, hyB, a, b, ha, hb, hab, rfl⟩
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        refine ⟨U_B, f, δ₀, hB_open, hB_conv, hp₀.2, by simpa using hyB, hδ₀,
          fun u hu => ⟨(hδ₀_sub hu).2, hδ₀_sub hu⟩, hf.mono fun _ hz => Or.inr hz,
          fun _ _ => rfl⟩
      · by_cases hb0 : b = 0
        · subst hb0
          have ha1 : a = 1 := by linarith
          subst ha1
          refine ⟨U_A, f, δ₀, hA_open, hA_conv, hp₀.1, by simpa using hyA, hδ₀,
            fun u hu => ⟨(hδ₀_sub hu).1, hδ₀_sub hu⟩, hf.mono fun _ hz => Or.inl hz,
            fun _ _ => rfl⟩
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_lt1 : b < 1 := by linarith
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]
          exact exists_bochner_convex_chart hA_open hB_open hA_conv hB_conv hp₀ hf hyA hyB
            ⟨hb_pos, hb_lt1⟩
    classical
    let chartT : ∀ y : Fin m → ℝ, y ∈ C → Set (Fin m → ℝ) :=
      fun y hy => Classical.choose (h_charts y hy)
    let chartG : ∀ y : Fin m → ℝ, y ∈ C → (Fin m → ℂ) → ℂ :=
      fun y hy => Classical.choose (Classical.choose_spec (h_charts y hy))
    let chartδ : ∀ y : Fin m → ℝ, y ∈ C → ℝ :=
      fun y hy => Classical.choose (Classical.choose_spec (Classical.choose_spec (h_charts y hy)))
    have hchart_spec : ∀ y (hy : y ∈ C),
        IsOpen (chartT y hy) ∧ Convex ℝ (chartT y hy) ∧ p₀ ∈ chartT y hy ∧ y ∈ chartT y hy ∧
        0 < chartδ y hy ∧ Metric.ball p₀ (chartδ y hy) ⊆ chartT y hy ∩ (U_A ∩ U_B) ∧
        DifferentiableOn ℂ (chartG y hy) (TubeDomain (chartT y hy)) ∧
        Set.EqOn (chartG y hy) f (TubeDomain (Metric.ball p₀ (chartδ y hy))) :=
      fun y hy =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_charts y hy)))
    have h_agree : ∀ y₁ (hy₁ : y₁ ∈ C) y₂ (hy₂ : y₂ ∈ C),
        ∀ w ∈ TubeDomain (chartT y₁ hy₁ ∩ chartT y₂ hy₂),
          chartG y₁ hy₁ w = chartG y₂ hy₂ w := by
      intro y₁ hy₁ y₂ hy₂ w hw
      obtain ⟨hT1_o, hT1_c, _, _, hδ1, hsub1, hG1_d, hG1_eq⟩ := hchart_spec y₁ hy₁
      obtain ⟨hT2_o, hT2_c, _, _, hδ2, hsub2, hG2_d, hG2_eq⟩ := hchart_spec y₂ hy₂
      let δm := min (chartδ y₁ hy₁) (chartδ y₂ hy₂)
      have hδm : 0 < δm := lt_min hδ1 hδ2
      let H : (Fin m → ℂ) → ℂ := fun z => chartG y₁ hy₁ z - chartG y₂ hy₂ z
      have hG1_sub : DifferentiableOn ℂ (chartG y₁ hy₁)
          (TubeDomain (chartT y₁ hy₁ ∩ chartT y₂ hy₂)) :=
        hG1_d.mono fun _ hz => hz.1
      have hG2_sub : DifferentiableOn ℂ (chartG y₂ hy₂)
          (TubeDomain (chartT y₁ hy₁ ∩ chartT y₂ hy₂)) :=
        hG2_d.mono fun _ hz => hz.2
      have hH_diff : DifferentiableOn ℂ H (TubeDomain (chartT y₁ hy₁ ∩ chartT y₂ hy₂)) :=
        hG1_sub.sub hG2_sub
      have hBm_sub : TubeDomain (Metric.ball p₀ δm) ⊆ TubeDomain (chartT y₁ hy₁ ∩ chartT y₂ hy₂) :=
        fun _ hz => ⟨(hsub1 (Metric.ball_subset_ball (min_le_left _ _) hz)).1,
          (hsub2 (Metric.ball_subset_ball (min_le_right _ _) hz)).1⟩
      have hBm_ne : (TubeDomain (Metric.ball p₀ δm)).Nonempty :=
        ⟨Complex.I • fun j => (p₀ j : ℂ), by
          have heq : (fun j => (Complex.I * (p₀ j : ℂ)).im) = p₀ := by ext j; simp
          change (fun j => (Complex.I * (p₀ j : ℂ)).im) ∈ Metric.ball p₀ δm
          rw [heq]
          exact Metric.mem_ball_self hδm⟩
      have hH_zero : Set.EqOn H 0 (TubeDomain (Metric.ball p₀ δm)) := by
        intro z hz
        dsimp [H, Pi.zero_apply]
        have hz1 : z ∈ TubeDomain (Metric.ball p₀ (chartδ y₁ hy₁)) := by
          change (fun j => (z j).im) ∈ Metric.ball p₀ (chartδ y₁ hy₁)
          exact Metric.ball_subset_ball (min_le_left _ _) hz
        have hz2 : z ∈ TubeDomain (Metric.ball p₀ (chartδ y₂ hy₂)) := by
          change (fun j => (z j).im) ∈ Metric.ball p₀ (chartδ y₂ hy₂)
          exact Metric.ball_subset_ball (min_le_right _ _) hz
        rw [hG1_eq hz1, hG2_eq hz2, sub_self]
      have hH_all := differentiableOnC_eqOn_zero_of_isPreconnected
        (isOpen_TubeDomain (hT1_o.inter hT2_o))
        (convex_TubeDomain (hT1_c.inter hT2_c)).isPreconnected
        hH_diff (isOpen_TubeDomain Metric.isOpen_ball) hBm_sub hBm_ne hH_zero hw
      exact sub_eq_zero.mp hH_all
    let F : (Fin m → ℂ) → ℂ := fun w =>
      if h : ∃ y : Fin m → ℝ, ∃ hy : y ∈ C, w ∈ TubeDomain (chartT y hy) then
        let y := Classical.choose h
        let hy := Classical.choose (Classical.choose_spec h)
        chartG y hy w
      else 0
    have hF_eval : ∀ y (hy : y ∈ C), ∀ w ∈ TubeDomain (chartT y hy), F w = chartG y hy w := by
      intro y hy w hw
      have hex : ∃ y' : Fin m → ℝ, ∃ hy' : y' ∈ C, w ∈ TubeDomain (chartT y' hy') := ⟨y, hy, hw⟩
      dsimp only [F]
      rw [dite_eq_left hex]
      set y' := Classical.choose hex
      set hy' := Classical.choose (Classical.choose_spec hex)
      have hwy' : w ∈ TubeDomain (chartT y' hy') :=
        Classical.choose_spec (Classical.choose_spec hex)
      exact h_agree y' hy' y hy w ⟨hwy', hw⟩
    have hF_diff : DifferentiableOn ℂ F (TubeDomain C) := by
      intro w₀ hw₀
      have hmem_T : w₀ ∈ TubeDomain (chartT _ hw₀) := by
        change (fun j => (w₀ j).im) ∈ chartT _ hw₀
        exact (hchart_spec _ hw₀).2.2.2.1
      have hTo : IsOpen (TubeDomain (chartT _ hw₀)) :=
        isOpen_TubeDomain (hchart_spec _ hw₀).1
      have h_da : DifferentiableAt ℂ (chartG _ hw₀) w₀ :=
        ((hchart_spec _ hw₀).2.2.2.2.2.2.1 w₀ hmem_T).differentiableAt (hTo.mem_nhds hmem_T)
      have h_ev : F =ᶠ[𝓝 w₀] chartG _ hw₀ :=
        Filter.eventually_of_mem (hTo.mem_nhds hmem_T) fun w hw => hF_eval _ hw₀ w hw
      exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
    have hF_ball : Set.EqOn F f (TubeDomain (Metric.ball p₀ (min δ₀ (chartδ p₀ hp₀_C)))) := by
      intro w hw
      have hwT : w ∈ TubeDomain (chartT p₀ hp₀_C) :=
        ((hchart_spec p₀ hp₀_C).2.2.2.2.2.1 (Metric.ball_subset_ball (min_le_right _ _) hw)).1
      rw [hF_eval p₀ hp₀_C w hwT]
      have hwB : w ∈ TubeDomain (Metric.ball p₀ (chartδ p₀ hp₀_C)) := by
        change (fun j => (w j).im) ∈ Metric.ball p₀ (chartδ p₀ hp₀_C)
        exact Metric.ball_subset_ball (min_le_right _ _) hw
      exact (hchart_spec p₀ hp₀_C).2.2.2.2.2.2.2 hwB
    let δf := min δ₀ (chartδ p₀ hp₀_C)
    have hδf_pos : 0 < δf := lt_min hδ₀ (hchart_spec p₀ hp₀_C).2.2.2.2.1
    have h_eq_side : ∀ {U : Set (Fin m → ℝ)}, IsOpen U → Convex ℝ U →
        Metric.ball p₀ δf ⊆ U → U ⊆ U_A ∪ U_B →
        Set.EqOn F f (TubeDomain U) := by
      intro U hU_o hU_c hU_ball hU_sub
      have hU_C : TubeDomain U ⊆ TubeDomain C := fun _ hz =>
        subset_convexHull ℝ (U_A ∪ U_B) (hU_sub hz)
      have h_zero : Set.EqOn (fun w => F w - f w) 0 (TubeDomain U) :=
        differentiableOnC_eqOn_zero_of_isPreconnected (isOpen_TubeDomain hU_o)
          (convex_TubeDomain hU_c).isPreconnected
          ((hF_diff.mono hU_C).sub (hf.mono fun _ hz => hU_sub hz))
          (isOpen_TubeDomain Metric.isOpen_ball) (fun _ hz => hU_ball hz)
          ⟨Complex.I • fun j => (p₀ j : ℂ), by
            have heq : (fun j => (Complex.I * (p₀ j : ℂ)).im) = p₀ := by ext j; simp
            change (fun j => (Complex.I * (p₀ j : ℂ)).im) ∈ Metric.ball p₀ δf
            rw [heq]
            exact Metric.mem_ball_self hδf_pos⟩
          (fun w hw => by simp [hF_ball hw])
      intro w hw
      exact sub_eq_zero.mp (h_zero hw)
    refine ⟨F, hF_diff, fun w hw => ?_⟩
    rcases hw with hwA | hwB
    · exact h_eq_side hA_open hA_conv
        (fun u hu => (hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu)).1)
        Set.subset_union_left hwA
    · exact h_eq_side hB_open hB_conv
        (fun u hu => (hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu)).2)
        Set.subset_union_right hwB

theorem isHolomorphicExtensionDomainC_tubeDomain_convexHull_fin_chain {m : ℕ} :
    ∀ {k : ℕ} (S : Fin (k + 1) → Set (Fin m → ℝ)),
      (∀ i, IsOpen (S i)) → (∀ i, Convex ℝ (S i)) →
      (∀ i : Fin k, (S i.castSucc ∩ S i.succ).Nonempty) →
      (S 0).Nonempty →
      IsHolomorphicExtensionDomainC (TubeDomain (⋃ i, S i))
        (TubeDomain (convexHull ℝ (⋃ i, S i))) := by
  intro k
  induction k with
  | zero =>
    intro S h_open h_conv _ hS0_ne
    have h_eq : (⋃ i : Fin 1, S i) = S 0 := by
      ext y
      simp
    rw [h_eq, (h_conv 0).convexHull_eq]
    refine isHolomorphicExtensionDomainC_self (isOpen_TubeDomain (h_open 0))
      ⟨?_, (convex_TubeDomain (h_conv 0)).isPreconnected⟩
    obtain ⟨y₀, hy₀⟩ := hS0_ne
    exact ⟨Complex.I • fun j => (y₀ j : ℂ), by
      change (fun j => (Complex.I * (y₀ j : ℂ)).im) ∈ S 0
      simpa using hy₀⟩
  | succ k ih =>
    intro S h_open h_conv h_adj hS0_ne
    let S' : Fin (k + 1) → Set (Fin m → ℝ) := fun i => S i.castSucc
    have h_ih := ih S' (fun i => h_open i.castSucc) (fun i => h_conv i.castSucc)
      (fun i => h_adj i.castSucc) hS0_ne
    let U_pref : Set (Fin m → ℝ) := ⋃ i : Fin (k + 1), S' i
    let U_last : Set (Fin m → ℝ) := S (Fin.last (k + 1))
    let C_pref : Set (Fin m → ℝ) := convexHull ℝ U_pref
    have hU_eq : (⋃ i : Fin (k + 2), S i) = U_pref ∪ U_last := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_union, U_pref, U_last, S']
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.lastCases ?_ ?_ i
        · exact fun hi' => Or.inr hi'
        · intro j hj; exact Or.inl ⟨j, hj⟩
      · rintro (⟨j, hj⟩ | hlast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last (k + 1), hlast⟩
    have hC_eq : convexHull ℝ (⋃ i : Fin (k + 2), S i) = convexHull ℝ (C_pref ∪ U_last) := by
      rw [hU_eq]
      exact (convexHull_convexHull_union_left U_pref U_last).symm
    have hCpref_open : IsOpen C_pref :=
      (isOpen_iUnion fun i : Fin (k + 1) => h_open i.castSucc).convexHull
    have hCpref_conv : Convex ℝ C_pref := convex_convexHull ℝ U_pref
    have h_adj_last : (S' (Fin.last k) ∩ U_last).Nonempty := h_adj (Fin.last k)
    obtain ⟨p₀, hp₀⟩ := h_adj_last
    have hC_inter_ne : (C_pref ∩ U_last).Nonempty :=
      ⟨p₀, subset_convexHull ℝ U_pref (Set.mem_iUnion.mpr ⟨Fin.last k, hp₀.1⟩), hp₀.2⟩
    have h_step := isHolomorphicExtensionDomainC_tubeDomain_convexHull_union
      hCpref_open (h_open (Fin.last (k + 1))) hCpref_conv (h_conv (Fin.last (k + 1))) hC_inter_ne
    rw [hC_eq]
    refine ⟨h_step.1, h_step.2.1, fun w hw => ?_, fun f hf => ?_⟩
    · rw [hU_eq] at hw
      rcases hw with hw_p | hw_l
      · exact h_step.2.2.1 (Or.inl (subset_convexHull ℝ U_pref hw_p))
      · exact h_step.2.2.1 (Or.inr hw_l)
    · have hf_pref : DifferentiableOn ℂ f (TubeDomain U_pref) :=
        hf.mono fun w hw => by rw [hU_eq]; exact Or.inl hw
      obtain ⟨F_pref, hFp_diff, hFp_eq⟩ := h_ih.2.2.2 f hf_pref
      have h_agree_inter : Set.EqOn F_pref f (TubeDomain (C_pref ∩ U_last)) := by
        have hFp_sub : DifferentiableOn ℂ F_pref (TubeDomain (C_pref ∩ U_last)) :=
          hFp_diff.mono fun _ h => h.1
        have hf_sub : DifferentiableOn ℂ f (TubeDomain (C_pref ∩ U_last)) :=
          hf.mono fun w h => by rw [hU_eq]; exact Or.inr h.2
        have h_zero : Set.EqOn (fun w => F_pref w - f w) 0 (TubeDomain (C_pref ∩ U_last)) :=
          differentiableOnC_eqOn_zero_of_isPreconnected
            (isOpen_TubeDomain (hCpref_open.inter (h_open (Fin.last (k + 1)))))
            (convex_TubeDomain (hCpref_conv.inter (h_conv (Fin.last (k + 1))))).isPreconnected
            (hFp_sub.sub hf_sub)
            (isOpen_TubeDomain ((h_open (Fin.last k).castSucc).inter (h_open (Fin.last (k + 1)))))
            (fun w hw => ⟨subset_convexHull ℝ U_pref (Set.mem_iUnion.mpr ⟨Fin.last k, hw.1⟩), hw.2⟩)
            ⟨Complex.I • fun j => (p₀ j : ℂ), by
              have heq : (fun j => (Complex.I * (p₀ j : ℂ)).im) = p₀ := by ext j; simp
              change (fun j => (Complex.I * (p₀ j : ℂ)).im) ∈ S' (Fin.last k) ∩ U_last
              rw [heq]
              exact hp₀⟩
            (fun w hw => by
              have hw_p : w ∈ TubeDomain U_pref := Set.mem_iUnion.mpr ⟨Fin.last k, hw.1⟩
              simp [hFp_eq hw_p])
        intro w hw
        exact sub_eq_zero.mp (h_zero hw)
      classical
      let G : (Fin m → ℂ) → ℂ := fun w => if w ∈ TubeDomain C_pref then F_pref w else f w
      have hG_diff : DifferentiableOn ℂ G (TubeDomain (C_pref ∪ U_last)) := by
        intro w hw
        rcases hw with hwC | hwL
        · have h_open_C := isOpen_TubeDomain hCpref_open
          have h_da := (hFp_diff w hwC).differentiableAt (h_open_C.mem_nhds hwC)
          have h_ev : G =ᶠ[𝓝 w] F_pref :=
            Filter.eventually_of_mem (h_open_C.mem_nhds hwC) fun z hz => ite_eq_left hz
          exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
        · have h_open_L := isOpen_TubeDomain (h_open (Fin.last (k + 1)))
          have hw_U : w ∈ TubeDomain (⋃ i : Fin (k + 2), S i) := by
            rw [hU_eq]; exact Or.inr hwL
          have h_da := (hf w hw_U).differentiableAt
            ((isOpen_TubeDomain (isOpen_iUnion h_open)).mem_nhds hw_U)
          have h_ev : G =ᶠ[𝓝 w] f := by
            filter_upwards [h_open_L.mem_nhds hwL] with z hz
            dsimp [G]
            split_ifs with hzC
            · exact h_agree_inter ⟨hzC, hz⟩
            · rfl
          exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
      obtain ⟨F, hF_diff, hFG_eq⟩ := h_step.2.2.2 G hG_diff
      refine ⟨F, hF_diff, fun w hw => ?_⟩
      rw [hU_eq] at hw
      rcases hw with hw_p | hw_l
      · have hw_C : w ∈ TubeDomain C_pref := subset_convexHull ℝ U_pref hw_p
        rw [hFG_eq (Or.inl hw_C)]
        dsimp [G]
        rw [ite_eq_left hw_C]
        exact hFp_eq hw_p
      · rw [hFG_eq (Or.inr hw_l)]
        dsimp [G]
        split_ifs with hw_C
        · exact h_agree_inter ⟨hw_C, hw_l⟩
        · rfl

def invExpMap3 (Z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => -Complex.exp (Z k)

def invLogMap3 (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => Complex.log (-W k)

def logStripBase3 : Set (Fin 3 → ℝ) :=
  { θ | ∀ k : Fin 3, |θ k| < Real.pi }

lemma differentiable_invExpMap3 : Differentiable ℂ invExpMap3 :=
  differentiable_pi.mpr fun k => (Complex.differentiable_exp.comp (differentiable_apply k)).neg

lemma continuous_invExpMap3 : Continuous invExpMap3 :=
  differentiable_invExpMap3.continuous

lemma invExpMap3_mem_invariantCutDomain3 {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) :
    invExpMap3 Z ∈ invariantCutDomain3 := by
  intro k hray
  have him0 : (Complex.exp (Z k)).im = 0 := by simpa [invExpMap3] using hray.1
  have hre_np : (Complex.exp (Z k)).re ≤ 0 := by simpa [invExpMap3] using hray.2
  have hsin0 : Real.sin (Z k).im = 0 := by
    have hi := Complex.exp_im (Z k)
    rw [him0] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (Real.exp_pos _).ne'
  have him_abs : |(Z k).im| < Real.pi := hZ k
  have him0' : (Z k).im = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp him_abs).1 (abs_lt.mp him_abs).2).mp hsin0
  have hre_pos : 0 < (Complex.exp (Z k)).re := by
    rw [Complex.exp_re, him0', Real.cos_zero, mul_one]
    exact Real.exp_pos _
  linarith

lemma cutArg_invExpMap3 {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) (k : Fin 3) :
    cutArg (invExpMap3 Z k) = (Z k).im := by
  have him_abs : |(Z k).im| < Real.pi := hZ k
  have hlog : Complex.log (Complex.exp (Z k)) = Z k :=
    Complex.log_exp (abs_lt.mp him_abs).1 (abs_lt.mp him_abs).2.le
  dsimp [cutArg, invExpMap3]
  rw [neg_neg, ← Complex.log_im, hlog]

lemma invLogMap3_invExpMap3 {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) :
    invLogMap3 (invExpMap3 Z) = Z := by
  ext k
  have him_abs : |(Z k).im| < Real.pi := hZ k
  have h_ioc : (Z k).im ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2.le⟩
  change Complex.log (-(-Complex.exp (Z k))) = Z k
  rw [neg_neg]
  exact Complex.log_exp (abs_lt.mp him_abs).1 (abs_lt.mp him_abs).2.le

lemma invExpMap3_invLogMap3 {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    invExpMap3 (invLogMap3 W) = W := by
  ext k
  have hne : -W k ≠ 0 :=
    Complex.slitPlane_ne_zero (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))
  change -Complex.exp (Complex.log (-W k)) = W k
  rw [Complex.exp_log hne, neg_neg]

lemma invLogMap3_mem_tubeDomain_logStripBase3 {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    invLogMap3 W ∈ TubeDomain logStripBase3 := by
  intro k
  have h_arg := cutArg_mem_Ioo (hW k)
  dsimp [invLogMap3, logStripBase3]
  rw [Complex.log_im]
  exact abs_lt.mpr h_arg

lemma differentiableOn_invLogMap3 : DifferentiableOn ℂ invLogMap3 invariantCutDomain3 := by
  intro W hW
  refine differentiableWithinAt_pi.mpr fun k => ?_
  have hslit : -W k ∈ Complex.slitPlane :=
    notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)
  have h_neg : DifferentiableAt ℂ (fun W' : Fin 3 → ℂ => -W' k) W :=
    (differentiable_apply k W).neg
  exact ((Complex.differentiableAt_log hslit).comp W h_neg).differentiableWithinAt

lemma continuousOn_invLogMap3 : ContinuousOn invLogMap3 invariantCutDomain3 :=
  differentiableOn_invLogMap3.continuousOn

def permInvDual (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) where
  toFun i := σ (i + 1) + 2
  invFun j := σ⁻¹ (j + 1) + 2
  left_inv i := by
    have h1 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> decide
    have h2 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by fin_cases x <;> decide
    dsimp only
    simp only [h1, Equiv.Perm.inv_def, σ.symm_apply_apply, h2]
  right_inv j := by
    have h1 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> decide
    have h2 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by fin_cases x <;> decide
    dsimp only
    simp only [h1, Equiv.Perm.inv_def, σ.apply_symm_apply, h2]

lemma permInv3_permInvDual (σ : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 (permInvDual σ) W = W ∘ σ := by
  ext k
  dsimp [permInv3, permInvDual, Function.comp]
  have h1 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> decide
  rw [h1, h1]

lemma permInv3_invExpMap3 (π : Equiv.Perm (Fin 3)) (Z : Fin 3 → ℂ) :
    permInv3 π (invExpMap3 Z) = invExpMap3 (fun k => Z (((π (k + 2) : Fin 3) + 1 : Fin 3))) := rfl

lemma conjInv3_invExpMap3 (Z : Fin 3 → ℂ) :
    conjInv3 (invExpMap3 Z) = invExpMap3 (fun k => starRingEnd ℂ (Z k)) := by
  ext k
  dsimp [conjInv3, invExpMap3]
  rw [map_neg, Complex.exp_conj]

theorem invariantTube11D3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3) :
    conjInv3 W ∈ invariantTube11D3 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  refine ⟨-starRingEnd ℂ ζ₁, -starRingEnd ℂ ζ₂, -starRingEnd ℂ ξ₁, -starRingEnd ℂ ξ₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hζ₁
  · simpa using hζ₂
  · simpa using hξ₁
  · simpa using hξ₂
  · dsimp [conjInv3]; rw [hW0, map_mul]; ring
  · dsimp [conjInv3]; rw [hW1, map_mul]; ring
  · dsimp [conjInv3]; rw [hW2, map_mul, map_add, map_add]; ring

theorem invariantExtendedTube3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ invariantExtendedTube3) :
    conjInv3 W ∈ invariantExtendedTube3 := by
  rw [invariantExtendedTube3_eq_invariantTube11D3] at hW ⊢
  exact invariantTube11D3_conj_invariant hW

theorem invariantPermutedTube3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ invariantPermutedTube3) :
    conjInv3 W ∈ invariantPermutedTube3 := by
  rw [invariantPermutedTube3_eq_union_perm] at hW ⊢
  rcases Set.mem_iUnion.mp hW with ⟨π, hπ⟩
  refine Set.mem_iUnion.mpr ⟨π, ?_⟩
  have heq : permInv3 π (conjInv3 W) = conjInv3 (permInv3 π W) := rfl
  rw [Set.mem_preimage, heq]
  exact invariantExtendedTube3_conj_invariant hπ

lemma invariantTube11D3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantTube11D3) : ((c : ℂ) • W) ∈ invariantTube11D3 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  have hs_sq : (s : ℂ) ^ 2 = (c : ℂ) := by
    have : s ^ 2 = c := Real.sq_sqrt hc.le
    exact_mod_cast this
  refine ⟨(s : ℂ) * ζ₁, (s : ℂ) * ζ₂, (s : ℂ) * ξ₁, (s : ℂ) * ξ₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Complex.mul_im] using mul_pos hs_pos hζ₁
  · simpa [Complex.mul_im] using mul_pos hs_pos hζ₂
  · simpa [Complex.mul_im] using mul_pos hs_pos hξ₁
  · simpa [Complex.mul_im] using mul_pos hs_pos hξ₂
  · simp only [Pi.smul_apply, smul_eq_mul, hW0]
    calc (c : ℂ) * (ζ₁ * ζ₂) = (s : ℂ) ^ 2 * (ζ₁ * ζ₂) := by rw [hs_sq]
      _ = ((s : ℂ) * ζ₁) * ((s : ℂ) * ζ₂) := by ring
  · simp only [Pi.smul_apply, smul_eq_mul, hW1]
    calc (c : ℂ) * (ξ₁ * ξ₂) = (s : ℂ) ^ 2 * (ξ₁ * ξ₂) := by rw [hs_sq]
      _ = ((s : ℂ) * ξ₁) * ((s : ℂ) * ξ₂) := by ring
  · simp only [Pi.smul_apply, smul_eq_mul, hW2]
    calc (c : ℂ) * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂)) = (s : ℂ) ^ 2 * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂)) := by rw [hs_sq]
      _ = ((s : ℂ) * ζ₁ + (s : ℂ) * ξ₁) * ((s : ℂ) * ζ₂ + (s : ℂ) * ξ₂) := by ring

lemma invariantPermutedTube3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantPermutedTube3) : ((c : ℂ) • W) ∈ invariantPermutedTube3 := by
  rw [invariantPermutedTube3_eq_union_perm] at hW ⊢
  rcases Set.mem_iUnion.mp hW with ⟨π, hπ⟩
  refine Set.mem_iUnion.mpr ⟨π, ?_⟩
  have heq : permInv3 π ((c : ℂ) • W) = (c : ℂ) • permInv3 π W := rfl
  rw [Set.mem_preimage, heq, invariantExtendedTube3_eq_invariantTube11D3]
  rw [invariantExtendedTube3_eq_invariantTube11D3] at hπ
  exact invariantTube11D3_scale_invariant hc hπ

private lemma p44_neg_mul_cexp_rot_im (α β r : ℝ) :
    (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
      (-((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)))).im = -r * Real.sin (β - α) := by
  have he : Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
      (-((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) =
      -((r : ℂ) * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I)) := by
    calc Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
          (-((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)))
        = -((r : ℂ) * (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((β : ℂ) * Complex.I))) := by ring
      _ = -((r : ℂ) * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]
          congr 3
          push_cast
          ring
  rw [he, Complex.neg_im, Complex.mul_im, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, sub_zero,
    zero_mul, mul_one]
  ring

private lemma p44_cexp_mul_ofReal_im (α t : ℝ) :
    (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * (t : ℂ)).im = -t * Real.sin α := by
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, Real.sin_neg]
  ring

lemma p44_arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Set.Ioo 0 Real.pi := by
  have hpos : 0 < Complex.arg z := by
    by_contra hnp
    push Not at hnp
    have him : z.im = ‖z‖ * Real.sin z.arg := by
      have hi := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
      simp only [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add,
        mul_one, add_zero] at hi
      exact hi.symm
    have hsp : Real.sin z.arg ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hnp
      (Complex.neg_pi_lt_arg z).le
    have hle : z.im ≤ 0 := by rw [him]; exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsp
    linarith
  have hslit : z ∈ Complex.slitPlane := Or.inr hz.ne'
  exact ⟨hpos, lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hslit)⟩

lemma p44_arg_neg_of_im_neg {z : ℂ} (hz : z.im < 0) : z.arg ∈ Set.Ioo (-Real.pi) 0 := by
  refine ⟨Complex.neg_pi_lt_arg z, ?_⟩
  by_contra hnn
  push Not at hnn
  have him : z.im = ‖z‖ * Real.sin z.arg := by
    have hi := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    simp only [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add,
      mul_one, add_zero] at hi
    exact hi.symm
  have hsn : 0 ≤ Real.sin z.arg := Real.sin_nonneg_of_nonneg_of_le_pi hnn (Complex.arg_le_pi z)
  have hle : 0 ≤ z.im := by rw [him]; exact mul_nonneg (norm_nonneg _) hsn
  linarith

private lemma p44_sin_pos_of_mul_cexp_im_pos {θ φ : ℝ}
    (h_rng : φ - θ ∈ Set.Ioo 0 (2 * Real.pi))
    (him : 0 < (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((φ : ℂ) * Complex.I)).im) :
    φ - θ ∈ Set.Ioo 0 Real.pi := by
  have hmul : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
  refine ⟨h_rng.1, ?_⟩
  by_contra hge
  push Not at hge
  have hsn : Real.sin (φ - θ) ≤ 0 := by
    have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith [h_rng.2])
    have h2 : Real.sin (φ - θ) = -Real.sin (φ - θ - Real.pi) := by
      have h_eq : φ - θ = (φ - θ - Real.pi) + Real.pi := by ring
      conv_lhs => rw [h_eq]
      exact Real.sin_add_pi _
    linarith
  linarith

private lemma p44_sin_neg_of_mul_cexp_im_neg {θ φ : ℝ}
    (h_rng : θ - φ ∈ Set.Ioo 0 (2 * Real.pi))
    (him : (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((φ : ℂ) * Complex.I)).im < 0) :
    θ - φ ∈ Set.Ioo 0 Real.pi := by
  have hmul : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((-(θ - φ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I, Real.sin_neg] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
  refine ⟨h_rng.1, ?_⟩
  by_contra hge
  push Not at hge
  have hsn : Real.sin (θ - φ) ≤ 0 := by
    have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith [h_rng.2])
    have h2 : Real.sin (θ - φ) = -Real.sin (θ - φ - Real.pi) := by
      have h_eq : θ - φ = (θ - φ - Real.pi) + Real.pi := by ring
      conv_lhs => rw [h_eq]
      exact Real.sin_add_pi _
    linarith
  linarith

def bochnerHalfBox12 : Set (Fin 3 → ℝ) :=
  { θ | θ 0 < 0 ∧ 0 < θ 1 ∧ θ 1 - θ 0 < Real.pi ∧ θ 0 < θ 2 ∧ θ 2 ≤ θ 1 }

private lemma invExpMap3_bochnerHalfBox12_subset_invariantAlgSet3 :
    invExpMap3 '' TubeDomain bochnerHalfBox12 ⊆ invariantAlgSet3 := by
  rintro W ⟨Z, hZ, rfl⟩
  obtain ⟨hθ0_neg, hθ1_pos, h10_pi, h02, h21⟩ := hZ
  have hθ0_gt : -Real.pi < (Z 0).im := by linarith
  have hθ1_lt : (Z 1).im < Real.pi := by linarith
  have hθ2_gt : -Real.pi < (Z 2).im := by linarith
  have hθ2_lt : (Z 2).im < Real.pi := by linarith
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => by
    fin_cases k
    · exact abs_lt.mpr ⟨hθ0_gt, hθ0_neg.trans Real.pi_pos⟩
    · exact abs_lt.mpr ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ1_pos, hθ1_lt⟩
    · exact abs_lt.mpr ⟨hθ2_gt, hθ2_lt⟩
  have hcut := invExpMap3_mem_invariantCutDomain3 hZ_strip
  let r₀ : ℝ := Real.exp (Z 0).re
  let r₁ : ℝ := Real.exp (Z 1).re
  let r₂ : ℝ := Real.exp (Z 2).re
  have hr₀ : 0 < r₀ := Real.exp_pos _
  have hr₁ : 0 < r₁ := Real.exp_pos _
  have hr₂ : 0 < r₂ := Real.exp_pos _
  let θ₀ : ℝ := (Z 0).im
  let θ₁ : ℝ := (Z 1).im
  let θ₂ : ℝ := (Z 2).im
  have hW_eq : ∀ k : Fin 3,
      invExpMap3 Z k = -((Real.exp (Z k).re : ℂ) * Complex.exp (((Z k).im : ℂ) * Complex.I)) := by
    intro k
    dsimp [invExpMap3]
    have hre_im := Complex.re_add_im (Z k)
    conv_lhs => rw [← hre_im, Complex.exp_add, ← Complex.ofReal_exp]
  have hW0_eq : invExpMap3 Z 0 = -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := hW_eq 0
  have hW1_eq : invExpMap3 Z 1 = -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) := hW_eq 1
  have hW2_eq : invExpMap3 Z 2 = -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) := hW_eq 2
  have hθ0_val : θ₀ < 0 := hθ0_neg
  have hθ1_val : 0 < θ₁ := hθ1_pos
  have hθ02_val : θ₀ < θ₂ := h02
  have hθ21_val : θ₂ ≤ θ₁ := h21
  refine ⟨hcut 0, hcut 1, fun s hs => ?_, fun r hr hkw0 => ?_⟩
  · let Q : ℂ := (s : ℂ) ^ 2 * invExpMap3 Z 0 +
        (s : ℂ) * (invExpMap3 Z 2 - invExpMap3 Z 0 - invExpMap3 Z 1) + invExpMap3 Z 1
    have hQ_eq : Q = ((s * (s - 1) : ℝ) : ℂ) * invExpMap3 Z 0 +
        ((1 - s : ℝ) : ℂ) * invExpMap3 Z 1 + (s : ℂ) * invExpMap3 Z 2 := by
      dsimp [Q]; push_cast; ring
    rintro ⟨hq_im, hq_re⟩
    let t : ℝ := Q.re
    have ht_nn : 0 ≤ t := hq_re
    have hQt : Q = (t : ℂ) := Complex.ext rfl hq_im
    rcases le_or_gt s 1 with hs1 | hs1
    · let e0 : ℂ := Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)
      have him_t : 0 ≤ (e0 * (t : ℂ)).im := by
        rw [p44_cexp_mul_ofReal_im]
        have hsin_neg : Real.sin θ₀ < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ0_neg) (by linarith)
          rw [Real.sin_neg] at h
          linarith
        nlinarith [ht_nn, hsin_neg]
      have him_Q : (e0 * Q).im < 0 := by
        rw [hQ_eq, mul_add, mul_add, Complex.add_im, Complex.add_im, hW0_eq, hW1_eq, hW2_eq]
        have hm0 : (e0 * (((s * (s - 1) : ℝ) : ℂ) *
            -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))).im = 0 := by
          have hex : e0 * (((s * (s - 1) : ℝ) : ℂ) *
              -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) =
              -(((s * (s - 1) * r₀ : ℝ) : ℂ)) := by
            dsimp [e0]
            have h1 : Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((θ₀ : ℂ) * Complex.I) = 1 := by
              rw [← Complex.exp_add]
              have : ((-θ₀ : ℝ) : ℂ) * Complex.I + (θ₀ : ℂ) * Complex.I = 0 := by push_cast; ring
              rw [this, Complex.exp_zero]
            calc Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                  (((s * (s - 1) : ℝ) : ℂ) * -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))
                = -((s * (s - 1) * r₀ : ℝ) : ℂ) *
                    (Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                      Complex.exp ((θ₀ : ℂ) * Complex.I)) := by push_cast; ring
              _ = -((s * (s - 1) * r₀ : ℝ) : ℂ) := by rw [h1, mul_one]
          rw [hex, Complex.neg_im, Complex.ofReal_im, neg_zero]
        have hm1 : (e0 * (((1 - s : ℝ) : ℂ) *
            -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)))).im =
            -(1 - s) * r₁ * Real.sin (θ₁ - θ₀) := by
          have h_assoc : e0 * (((1 - s : ℝ) : ℂ) *
              -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))) =
              ((1 - s : ℝ) : ℂ) * (e0 * -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))) := by ring
          rw [h_assoc, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
            p44_neg_mul_cexp_rot_im]
          ring
        have hm2 : (e0 * ((s : ℂ) *
            -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)))).im =
            -s * r₂ * Real.sin (θ₂ - θ₀) := by
          have h_assoc : e0 * ((s : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) =
              (s : ℂ) * (e0 * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) := by ring
          rw [h_assoc, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
            p44_neg_mul_cexp_rot_im]
          ring
        have hsin1 : 0 < Real.sin (θ₁ - θ₀) :=
          Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ0_neg.trans hθ1_pos)) h10_pi
        have hsin2 : 0 < Real.sin (θ₂ - θ₀) :=
          Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h02) (by linarith)
        have hterm1 : -(1 - s) * r₁ * Real.sin (θ₁ - θ₀) ≤ 0 := by
          have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hr₁.le) hsin1.le
          linarith
        have hterm2 : -s * r₂ * Real.sin (θ₂ - θ₀) < 0 := by
          have h1 := mul_pos (mul_pos hs hr₂) hsin2
          linarith
        rw [hm0, hm1, hm2]
        linarith
      rw [hQt] at him_Q
      linarith
    · let e1 : ℂ := Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I)
      have him_t : (e1 * (t : ℂ)).im ≤ 0 := by
        rw [p44_cexp_mul_ofReal_im]
        have hsin_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ1_pos hθ1_lt
        nlinarith [ht_nn, hsin_pos]
      have him_Q : 0 < (e1 * Q).im := by
        rw [hQ_eq, mul_add, mul_add, Complex.add_im, Complex.add_im, hW0_eq, hW1_eq, hW2_eq]
        have hm1 : (e1 * (((1 - s : ℝ) : ℂ) *
            -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)))).im = 0 := by
          have hex : e1 * (((1 - s : ℝ) : ℂ) *
              -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))) =
              -((((1 - s) * r₁ : ℝ) : ℂ)) := by
            dsimp [e1]
            have h1 : Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((θ₁ : ℂ) * Complex.I) = 1 := by
              rw [← Complex.exp_add]
              have : ((-θ₁ : ℝ) : ℂ) * Complex.I + (θ₁ : ℂ) * Complex.I = 0 := by push_cast; ring
              rw [this, Complex.exp_zero]
            calc Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                  (((1 - s : ℝ) : ℂ) * -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)))
                = -((((1 - s) * r₁ : ℝ) : ℂ)) *
                    (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                      Complex.exp ((θ₁ : ℂ) * Complex.I)) := by push_cast; ring
              _ = -((((1 - s) * r₁ : ℝ) : ℂ)) := by rw [h1, mul_one]
          rw [hex, Complex.neg_im, Complex.ofReal_im, neg_zero]
        have hm0 : (e1 * (((s * (s - 1) : ℝ) : ℂ) *
            -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))).im =
            s * (s - 1) * r₀ * Real.sin (θ₁ - θ₀) := by
          have h_assoc : e1 * (((s * (s - 1) : ℝ) : ℂ) *
                -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) =
              ((s * (s - 1) : ℝ) : ℂ) *
                (e1 * -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) := by ring
          rw [h_assoc, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
            p44_neg_mul_cexp_rot_im]
          have hsneg : Real.sin (θ₀ - θ₁) = -Real.sin (θ₁ - θ₀) := by
            rw [← neg_sub θ₁ θ₀, Real.sin_neg]
          rw [hsneg]
          ring
        have hm2 : (e1 * ((s : ℂ) *
            -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)))).im =
            s * r₂ * Real.sin (θ₁ - θ₂) := by
          have h_assoc : e1 * ((s : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) =
              (s : ℂ) * (e1 * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) := by ring
          rw [h_assoc, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
            p44_neg_mul_cexp_rot_im]
          have hsneg : Real.sin (θ₂ - θ₁) = -Real.sin (θ₁ - θ₂) := by
            rw [← neg_sub θ₁ θ₂, Real.sin_neg]
          rw [hsneg]
          ring
        have hsin10 : 0 < Real.sin (θ₁ - θ₀) :=
          Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ0_neg.trans hθ1_pos)) h10_pi
        have hsin12 : 0 ≤ Real.sin (θ₁ - θ₂) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h21) (by linarith)
        have hterm0 : 0 < s * (s - 1) * r₀ * Real.sin (θ₁ - θ₀) := by
          have : 0 < s * (s - 1) := mul_pos hs (sub_pos.mpr hs1)
          exact mul_pos (mul_pos this hr₀) hsin10
        have hterm2 : 0 ≤ s * r₂ * Real.sin (θ₁ - θ₂) :=
          mul_nonneg (mul_nonneg hs.le hr₂.le) hsin12
        rw [hm0, hm1, hm2]
        linarith
      rw [hQt] at him_Q
      linarith
  · let z₀ : ℂ := (r : ℂ) + invExpMap3 Z 0
    let z₁ : ℂ := (r : ℂ) + invExpMap3 Z 1
    have hz0_im : 0 < z₀.im := by
      have h0 : z₀.im = -r₀ * Real.sin θ₀ := by
        dsimp [z₀]
        rw [zero_add, hW0_eq, Complex.neg_im,
          Complex.mul_im, Complex.exp_ofReal_mul_I]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          add_zero, mul_one]
        ring
      have hsin0 : 0 < -Real.sin θ₀ := by
        have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ0_neg) (by linarith)
        rw [Real.sin_neg] at this
        exact this
      rw [h0]
      nlinarith [hr₀, hsin0]
    have hz1_im : z₁.im < 0 := by
      have h1 : z₁.im = -r₁ * Real.sin θ₁ := by
        dsimp [z₁]
        rw [zero_add, hW1_eq, Complex.neg_im,
          Complex.mul_im, Complex.exp_ofReal_mul_I]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          add_zero, mul_one]
        ring
      have hsin1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ1_pos hθ1_lt
      rw [h1]
      nlinarith [hr₁, hsin1]
    let φ₀ : ℝ := z₀.arg
    let φ₁ : ℝ := z₁.arg
    have hφ0_rng : φ₀ ∈ Set.Ioo 0 Real.pi := p44_arg_pos_of_im_pos hz0_im
    have hφ1_rng : φ₁ ∈ Set.Ioo (-Real.pi) 0 := p44_arg_neg_of_im_neg hz1_im
    let e0 : ℂ := Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)
    have he0_z0_im : 0 < (e0 * z₀).im := by
      have h_id : e0 * z₀ = e0 * (r : ℂ) - (r₀ : ℂ) := by
        dsimp [z₀, e0]
        rw [mul_add, hW0_eq]
        have h1 : Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((θ₀ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]
          have : ((-θ₀ : ℝ) : ℂ) * Complex.I + (θ₀ : ℂ) * Complex.I = 0 := by push_cast; ring
          rw [this, Complex.exp_zero]
        calc Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * (r : ℂ) +
              Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
            = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * (r : ℂ) -
                (r₀ : ℂ) * (Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((θ₀ : ℂ) * Complex.I)) := by ring
          _ = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * (r : ℂ) - (r₀ : ℂ) := by rw [h1, mul_one]
      rw [h_id, Complex.sub_im, Complex.ofReal_im, sub_zero, p44_cexp_mul_ofReal_im]
      have hsin0 : 0 < -Real.sin θ₀ := by
        have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ0_neg) (by linarith)
        rw [Real.sin_neg] at this
        exact this
      nlinarith [hr, hsin0]
    have hφ0_hi : φ₀ < Real.pi + θ₀ := by
      have hz0_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr fun h => by
        rw [h, Complex.zero_im] at hz0_im; exact lt_irrefl 0 hz0_im
      have hz0_polar : z₀ = (‖z₀‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z₀).symm
      have he0_im2 : 0 < (e0 * Complex.exp ((φ₀ : ℂ) * Complex.I)).im := by
        have h_eq : e0 * z₀ = (‖z₀‖ : ℂ) * (e0 * Complex.exp ((φ₀ : ℂ) * Complex.I)) := by
          conv_lhs => rw [hz0_polar]
          ring
        rw [h_eq, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
          at he0_z0_im
        exact (mul_pos_iff_of_pos_left hz0_norm).mp he0_z0_im
      have hdiff_rng : φ₀ - θ₀ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨by linarith [hφ0_rng.1, hθ0_val], by linarith [hφ0_rng.2, hθ0_gt]⟩
      have hlt := (p44_sin_pos_of_mul_cexp_im_pos hdiff_rng he0_im2).2
      linarith
    let e1 : ℂ := Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I)
    have he1_z1_im : (e1 * z₁).im < 0 := by
      have h_id : e1 * z₁ = e1 * (r : ℂ) - (r₁ : ℂ) := by
        dsimp [z₁, e1]
        rw [mul_add, hW1_eq]
        have h1 : Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((θ₁ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]
          have : ((-θ₁ : ℝ) : ℂ) * Complex.I + (θ₁ : ℂ) * Complex.I = 0 := by push_cast; ring
          rw [this, Complex.exp_zero]
        calc Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * (r : ℂ) +
              Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
            = Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * (r : ℂ) -
                (r₁ : ℂ) * (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((θ₁ : ℂ) * Complex.I)) := by ring
          _ = Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * (r : ℂ) - (r₁ : ℂ) := by rw [h1, mul_one]
      rw [h_id, Complex.sub_im, Complex.ofReal_im, sub_zero, p44_cexp_mul_ofReal_im]
      have hsin1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ1_pos hθ1_lt
      nlinarith [hr, hsin1]
    have hφ1_lo : θ₁ - Real.pi < φ₁ := by
      have hz1_norm : 0 < ‖z₁‖ := norm_pos_iff.mpr fun h => by
        rw [h, Complex.zero_im] at hz1_im; exact lt_irrefl 0 hz1_im
      have hz1_polar : z₁ = (‖z₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z₁).symm
      have he1_im2 : (e1 * Complex.exp ((φ₁ : ℂ) * Complex.I)).im < 0 := by
        have h_eq : e1 * z₁ = (‖z₁‖ : ℂ) * (e1 * Complex.exp ((φ₁ : ℂ) * Complex.I)) := by
          conv_lhs => rw [hz1_polar]
          ring
        rw [h_eq, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
          at he1_z1_im
        exact (mul_neg_iff.mp he1_z1_im).resolve_right (by
          rintro ⟨h1, _⟩; exact absurd hz1_norm (not_lt.mpr h1.le)) |>.2
      have hdiff_rng : θ₁ - φ₁ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨by linarith [hθ1_val, hφ1_rng.2], by linarith [hθ1_lt, hφ1_rng.1]⟩
      have hlt := (p44_sin_neg_of_mul_cexp_im_neg hdiff_rng he1_im2).2
      linarith
    have hprod_eq : z₀ * z₁ = (r : ℂ) * invExpMap3 Z 2 := by
      dsimp [z₀, z₁]
      dsimp [kallenWightmanPoly] at hkw0
      linear_combination hkw0
    let e2 : ℂ := Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I)
    have hz0_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr fun h => by
      rw [h, Complex.zero_im] at hz0_im; exact lt_irrefl 0 hz0_im
    have hz1_norm : 0 < ‖z₁‖ := norm_pos_iff.mpr fun h => by
      rw [h, Complex.zero_im] at hz1_im; exact lt_irrefl 0 hz1_im
    have hlhs_eq : e2 * (z₀ * z₁) =
        ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) * Complex.exp (((φ₀ + φ₁ - θ₂ : ℝ) : ℂ) * Complex.I) := by
      have hp0 : z₀ = (‖z₀‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z₀).symm
      have hp1 : z₁ = (‖z₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z₁).symm
      conv_lhs => rw [hp0, hp1]
      calc e2 * (((‖z₀‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I)) *
            ((‖z₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)))
          = ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) * (e2 * (Complex.exp ((φ₀ : ℂ) * Complex.I) *
              Complex.exp ((φ₁ : ℂ) * Complex.I))) := by push_cast; ring
        _ = ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) *
              Complex.exp (((φ₀ + φ₁ - θ₂ : ℝ) : ℂ) * Complex.I) := by
            congr 1
            dsimp [e2]
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
    have hrhs_eq : e2 * ((r : ℂ) * invExpMap3 Z 2) = -(((r * r₂ : ℝ) : ℂ)) := by
      rw [hW2_eq]
      dsimp [e2]
      have h1 : Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((θ₂ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have : ((-θ₂ : ℝ) : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      calc Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)))
          = -(((r * r₂ : ℝ) : ℂ)) * (Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((θ₂ : ℂ) * Complex.I)) := by push_cast; ring
        _ = -(((r * r₂ : ℝ) : ℂ)) := by rw [h1, mul_one]
    have heq_side : ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) *
        Complex.exp (((φ₀ + φ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = -(((r * r₂ : ℝ) : ℂ)) := by
      rw [← hlhs_eq, hprod_eq, hrhs_eq]
    have him_zero : ‖z₀‖ * ‖z₁‖ * Real.sin (φ₀ + φ₁ - θ₂) = 0 := by
      have hi := congrArg Complex.im heq_side
      rw [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_im, Complex.ofReal_im, neg_zero] at hi
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add] at hi
      exact hi
    have hsin0 : Real.sin (φ₀ + φ₁ - θ₂) = 0 :=
      (mul_eq_zero.mp him_zero).resolve_left (mul_pos hz0_norm hz1_norm).ne'
    have h_diff0 : φ₀ + φ₁ - θ₂ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [hφ0_rng.1, hφ1_lo, hθ21_val])
        (by linarith [hφ0_hi, hφ1_rng.2, hθ02_val])).mp hsin0
    have hre_side := congrArg Complex.re heq_side
    rw [h_diff0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_re, Complex.neg_re, Complex.ofReal_re] at hre_side
    have hlhs_pos : 0 < ‖z₀‖ * ‖z₁‖ := mul_pos hz0_norm hz1_norm
    have hrhs_neg : -(r * r₂) < 0 := neg_lt_zero.mpr (mul_pos hr hr₂)
    linarith

private lemma base_bochnerHalfBox12_witness :
    let W₀ : Fin 3 → ℂ := ![-1 + Complex.I, -1 - Complex.I, -4]
    W₀ ∈ invariantTube11D3 ∧ invLogMap3 W₀ ∈ TubeDomain bochnerHalfBox12 := by
  intro W₀
  refine ⟨⟨-1 - Complex.I, -Complex.I, 1 - Complex.I, -Complex.I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · dsimp [W₀]; linear_combination -Complex.I_sq
  · dsimp [W₀]; linear_combination -Complex.I_sq
  · dsimp [W₀]; linear_combination -4 * Complex.I_sq
  · have hcut : W₀ ∈ invariantCutDomain3 := by
      intro k ⟨him, hre⟩
      fin_cases k
      · simp [W₀] at him
      · simp [W₀] at him
      · simp [W₀] at hre; linarith
    have harg0 : (invLogMap3 W₀ 0).im = -(Real.pi / 4) := by
      dsimp [invLogMap3]
      rw [Complex.log_im]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have heq : -W₀ 0 = (Real.sqrt 2 : ℂ) *
          Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg,
          Real.sin_pi_div_four]
        apply Complex.ext
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
      rw [heq, Complex.arg_mul (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
        (Complex.exp_ne_zero _), Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add]
      · rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have harg1 : (invLogMap3 W₀ 1).im = Real.pi / 4 := by
      dsimp [invLogMap3]
      rw [Complex.log_im]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have heq : -W₀ 1 = (Real.sqrt 2 : ℂ) *
          Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
        apply Complex.ext
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
      rw [heq, Complex.arg_mul (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
        (Complex.exp_ne_zero _), Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add]
      · rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have harg2 : (invLogMap3 W₀ 2).im = 0 := by
      dsimp [invLogMap3]
      rw [Complex.log_im]
      have heq : -W₀ 2 = ((4 : ℝ) : ℂ) := by dsimp [W₀]; ring
      rw [heq]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only; simp only [harg0, harg1, harg2]; linarith [Real.pi_pos])

lemma p44_convex_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have hc : a * c + b * c = c := by linear_combination c * hab
    linarith

private lemma p44_convex_le {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c := by
  have h1 : a * x ≤ a * c := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy hb
  have hc : a * c + b * c = c := by linear_combination c * hab
  linarith

lemma invExpMap3_bochnerHalfBox12_subset_invariantExtendedTube3 :
    invExpMap3 '' TubeDomain bochnerHalfBox12 ⊆ invariantExtendedTube3 := by
  have hconv : Convex ℝ bochnerHalfBox12 := fun x hx y hy a b ha hb hab => by
    simp only [bochnerHalfBox12, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * x 0 + b * y 0 < 0 := p44_convex_lt ha hb hab hx.1 hy.1
    have h2 : 0 < a * x 1 + b * y 1 := by
      have hn := p44_convex_lt ha hb hab (neg_lt_zero.mpr hx.2.1) (neg_lt_zero.mpr hy.2.1)
      linarith
    have h3 : (a * x 1 + b * y 1) - (a * x 0 + b * y 0) < Real.pi := by
      have heq : (a * x 1 + b * y 1) - (a * x 0 + b * y 0) =
          a * (x 1 - x 0) + b * (y 1 - y 0) := by ring
      rw [heq]
      exact p44_convex_lt ha hb hab hx.2.2.1 hy.2.2.1
    have h4 : a * x 0 + b * y 0 < a * x 2 + b * y 2 := by
      have hn := p44_convex_lt ha hb hab (sub_lt_zero.mpr hx.2.2.2.1) (sub_lt_zero.mpr hy.2.2.2.1)
      linarith
    have h5 : a * x 2 + b * y 2 ≤ a * x 1 + b * y 1 := by
      have hn := p44_convex_le ha hb hab (sub_nonpos.mpr hx.2.2.2.2) (sub_nonpos.mpr hy.2.2.2.2)
      linarith
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨hW_11, hZ_mem⟩ := base_bochnerHalfBox12_witness
  let W₀ : Fin 3 → ℂ := ![-1 + Complex.I, -1 - Complex.I, -4]
  have hW₀_cut : W₀ ∈ invariantCutDomain3 := fun k ⟨him, hre⟩ => by
    fin_cases k
    · simp [W₀] at him
    · simp [W₀] at him
    · simp [W₀] at hre; linarith
  have hW₀_img : W₀ ∈ invExpMap3 '' TubeDomain bochnerHalfBox12 :=
    ⟨invLogMap3 W₀, hZ_mem, invExpMap3_invLogMap3 hW₀_cut⟩
  have h_pre : IsPreconnected (invExpMap3 '' TubeDomain bochnerHalfBox12) :=
    (convex_TubeDomain hconv).isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn
  have hW₀_ext : W₀ ∈ invariantExtendedTube3 :=
    invariantTube11D3_subset_invariantExtendedTube3 hW_11
  have h_sub_cc := h_pre.subset_connectedComponentIn hW₀_img
    invExpMap3_bochnerHalfBox12_subset_invariantAlgSet3
  have h_cc_eq : connectedComponentIn invariantAlgSet3 W₀ =
      connectedComponentIn invariantAlgSet3 basePointInv3 := by
    rw [invariantExtendedTube3_eq_connectedComponentIn] at hW₀_ext
    exact (connectedComponentIn_eq hW₀_ext).symm
  intro W hW
  rw [invariantExtendedTube3_eq_connectedComponentIn, ← h_cc_eq]
  exact h_sub_cc hW

def octUp (k a b : Fin 3) : Set (Fin 3 → ℝ) :=
  { θ | θ k < 0 ∧ 0 < θ a ∧ 0 < θ b ∧ θ a - θ k < Real.pi ∧ θ b - θ k < Real.pi }

def octDown (k a b : Fin 3) : Set (Fin 3 → ℝ) :=
  { θ | 0 < θ k ∧ θ a < 0 ∧ θ b < 0 ∧ θ k - θ a < Real.pi ∧ θ k - θ b < Real.pi }

def octWedge (i j k : Fin 3) : Set (Fin 3 → ℝ) :=
  { θ | θ i < 0 ∧ 0 < θ j ∧ θ j - θ i < Real.pi ∧ θ i < θ k ∧ θ k < θ j }

def bochnerSeedChain3 : Fin 12 → Set (Fin 3 → ℝ)
  | 0 => octUp 0 1 2
  | 1 => octWedge 0 1 2
  | 2 => octDown 1 0 2
  | 3 => octWedge 2 1 0
  | 4 => octUp 2 0 1
  | 5 => octWedge 2 0 1
  | 6 => octDown 0 1 2
  | 7 => octWedge 1 0 2
  | 8 => octUp 1 0 2
  | 9 => octWedge 1 2 0
  | 10 => octDown 2 0 1
  | 11 => octWedge 0 2 1

def bochnerTubeSeed3 : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin 12, bochnerSeedChain3 i

def bochnerLogBase3 : Set (Fin 3 → ℝ) :=
  { θ | (∀ k : Fin 3, |θ k| < Real.pi) ∧ (∀ i j : Fin 3, |θ i - θ j| < Real.pi) ∧
    |θ 0 + θ 1 + θ 2| < 2 * Real.pi }

lemma isOpen_octUp (k a b : Fin 3) : IsOpen (octUp k a b) := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | θ k < 0 } := isOpen_Iio.preimage (continuous_apply k)
  have h2 : IsOpen { θ : Fin 3 → ℝ | 0 < θ a } :=
    isOpen_lt continuous_const (continuous_apply a)
  have h3 : IsOpen { θ : Fin 3 → ℝ | 0 < θ b } :=
    isOpen_lt continuous_const (continuous_apply b)
  have h4 : IsOpen { θ : Fin 3 → ℝ | θ a - θ k < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply a).sub (continuous_apply k))
  have h5 : IsOpen { θ : Fin 3 → ℝ | θ b - θ k < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply b).sub (continuous_apply k))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

lemma isOpen_octDown (k a b : Fin 3) : IsOpen (octDown k a b) := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | 0 < θ k } :=
    isOpen_lt continuous_const (continuous_apply k)
  have h2 : IsOpen { θ : Fin 3 → ℝ | θ a < 0 } := isOpen_Iio.preimage (continuous_apply a)
  have h3 : IsOpen { θ : Fin 3 → ℝ | θ b < 0 } := isOpen_Iio.preimage (continuous_apply b)
  have h4 : IsOpen { θ : Fin 3 → ℝ | θ k - θ a < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply k).sub (continuous_apply a))
  have h5 : IsOpen { θ : Fin 3 → ℝ | θ k - θ b < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply k).sub (continuous_apply b))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))


end

end QFT
