import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

private lemma p51_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma p51_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma p51_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private lemma p51_permInv3_one (W : Fin 3 → ℂ) : permInv3 1 W = W := by
  ext k
  rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl

private lemma p51_invariantExtendedTube3_subset_perm :
    invariantExtendedTube3 ⊆ invariantPermutedTube3 := by
  intro W hW
  rw [invariantPermutedTube3_eq_union_perm]
  refine Set.mem_iUnion.mpr ⟨1, ?_⟩
  change permInv3 1 W ∈ invariantExtendedTube3
  rwa [p51_permInv3_one]

private lemma p51_notMem_nonnegRealRay_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ∉ nonnegRealRay := by
  intro ⟨_, hre⟩
  simp only [Complex.ofReal_re] at hre
  linarith

private lemma p51_negOne_notMem_nonnegRealRay : (-1 : ℂ) ∉ nonnegRealRay := by
  intro ⟨_, hre⟩
  norm_num at hre

private lemma p51_poly_im (a b : ℝ) (w : ℂ) (r : ℝ) :
    (kallenWightmanPoly (a : ℂ) (b : ℂ) w r).im = -(r * w.im) := by
  dsimp [kallenWightmanPoly]
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma p51_quad_im (a b : ℝ) (w : ℂ) (s : ℝ) :
    ((s : ℂ) ^ 2 * (a : ℂ) + (s : ℂ) * (w - (a : ℂ) - (b : ℂ)) + (b : ℂ)).im = s * w.im := by
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma p51_convex_neg {t a b : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : a < 0) (hb : b < 0) :
    (1 - t) * a + t * b < 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · linarith
  · have h1 : 0 ≤ (1 - t) * (-a) := mul_nonneg (by linarith [ht.2]) (by linarith)
    have h2 : 0 < t * (-b) := mul_pos ht_pos (by linarith)
    linarith

private lemma p51_segment_mem_connectedComponentIn {m : ℕ} {S : Set (Fin m → ℂ)}
    {p q : Fin m → ℂ}
    (h_seg : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → (1 - t) • p + t • q ∈ S) :
    q ∈ connectedComponentIn S p := by
  let γ : ℝ → Fin m → ℂ := fun t => (1 - t) • p + t • q
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have h_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have h_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    exact h_seg t ht
  have hp_img : p ∈ γ '' Set.Icc (0 : ℝ) 1 := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [γ]
  have hq_img : q ∈ γ '' Set.Icc (0 : ℝ) 1 := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp [γ]
  exact h_pre.subset_connectedComponentIn hp_img h_sub hq_img

theorem negReal_negReal_nonReal_mem_invariantExtendedTube3 {a b : ℝ} {w : ℂ}
    (ha : a < 0) (hb : b < 0) (hw : w.im ≠ 0) :
    ![(a : ℂ), (b : ℂ), w] ∈ invariantExtendedTube3 := by
  rw [invariantExtendedTube3_eq_connectedComponentIn]
  let p₁ : Fin 3 → ℂ := ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), w]
  let p₂ : Fin 3 → ℂ := ![(a : ℂ), (b : ℂ), w]
  have hp₁_mem : p₁ ∈ connectedComponentIn invariantAlgSet3 basePointInv3 := by
    refine p51_segment_mem_connectedComponentIn fun t ht => ?_
    let qt : ℂ := ((1 - t : ℝ) : ℂ) * ((-4 : ℝ) : ℂ) + (t : ℂ) * w
    have hqt_eq : ((1 - t) • basePointInv3 + t • p₁) = ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), qt] := by
      ext k
      rcases p51_fin3_cases k with rfl | rfl | rfl
      · change ((1 - t : ℝ) : ℂ) * basePointInv3 0 + (t : ℂ) * p₁ 0 = ((-1 : ℝ) : ℂ)
        rw [basePointInv3_apply_zero]
        simp only [p₁, Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one,
          Complex.ofReal_sub]
        ring
      · change ((1 - t : ℝ) : ℂ) * basePointInv3 1 + (t : ℂ) * p₁ 1 = ((-1 : ℝ) : ℂ)
        rw [basePointInv3_apply_one]
        simp only [p₁, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_sub]
        ring
      · change ((1 - t : ℝ) : ℂ) * basePointInv3 2 + (t : ℂ) * p₁ 2 = qt
        rw [basePointInv3_apply_two]
        simp only [p₁, qt, Complex.ofReal_neg, Complex.ofReal_ofNat]
        rfl
    change ((1 - t) • basePointInv3 + t • p₁) ∈ invariantAlgSet3
    rw [hqt_eq]
    by_cases ht0 : t = 0
    · have hbase_alg : basePointInv3 ∈ invariantAlgSet3 :=
        invariantExtendedTube3_subset_invariantAlgSet3
          (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
      have h_b : ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), qt] = basePointInv3 := by
        ext k
        rcases p51_fin3_cases k with rfl | rfl | rfl
        · rw [basePointInv3_apply_zero]; norm_num
        · rw [basePointInv3_apply_one]; norm_num
        · change qt = basePointInv3 2
          rw [basePointInv3_apply_two]
          simp only [qt, ht0, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
            one_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [h_b]
      exact hbase_alg
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hqt_im : qt.im = t * w.im := by
        simp only [qt, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hqt_im_ne : qt.im ≠ 0 := by
        rw [hqt_im]
        exact mul_ne_zero ht_pos.ne' hw
      have h0 : (![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), qt] : Fin 3 → ℂ) 0 = ((-1 : ℝ) : ℂ) := rfl
      have h1 : (![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), qt] : Fin 3 → ℂ) 1 = ((-1 : ℝ) : ℂ) := rfl
      have h2 : (![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), qt] : Fin 3 → ℂ) 2 = qt := rfl
      refine ⟨?_, ?_, fun s hs hray => ?_, fun r hr hzero => ?_⟩
      · rw [h0]; exact p51_notMem_nonnegRealRay_of_neg (x := -1) (by norm_num)
      · rw [h1]; exact p51_notMem_nonnegRealRay_of_neg (x := -1) (by norm_num)
      · rw [h0, h1, h2] at hray
        have him := hray.1
        rw [p51_quad_im (-1) (-1) qt s] at him
        exact mul_ne_zero hs.ne' hqt_im_ne him
      · rw [h0, h1, h2] at hzero
        have him : (kallenWightmanPoly ((-1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) qt r).im = 0 := by
          rw [hzero, Complex.zero_im]
        rw [p51_poly_im (-1) (-1) qt r] at him
        exact mul_ne_zero hr.ne' hqt_im_ne (neg_eq_zero.mp him)
  have hp₁_cc : connectedComponentIn invariantAlgSet3 p₁ =
      connectedComponentIn invariantAlgSet3 basePointInv3 :=
    (connectedComponentIn_eq hp₁_mem).symm
  rw [← hp₁_cc]
  refine p51_segment_mem_connectedComponentIn fun t ht => ?_
  let at_ : ℝ := (1 - t) * (-1) + t * a
  let bt_ : ℝ := (1 - t) * (-1) + t * b
  have hat_neg : at_ < 0 := p51_convex_neg ht (by norm_num) ha
  have hbt_neg : bt_ < 0 := p51_convex_neg ht (by norm_num) hb
  have h_eq : ((1 - t) • p₁ + t • p₂) = ![(at_ : ℂ), (bt_ : ℂ), w] := by
    ext k
    rcases p51_fin3_cases k with rfl | rfl | rfl
    · change ((1 - t : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) + (t : ℂ) * (a : ℂ) = (at_ : ℂ)
      simp only [at_, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_neg]
    · change ((1 - t : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) + (t : ℂ) * (b : ℂ) = (bt_ : ℂ)
      simp only [bt_, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_neg]
    · change ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w = w
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
      ring
  change ((1 - t) • p₁ + t • p₂) ∈ invariantAlgSet3
  rw [h_eq]
  have h0 : (![(at_ : ℂ), (bt_ : ℂ), w] : Fin 3 → ℂ) 0 = (at_ : ℂ) := rfl
  have h1 : (![(at_ : ℂ), (bt_ : ℂ), w] : Fin 3 → ℂ) 1 = (bt_ : ℂ) := rfl
  have h2 : (![(at_ : ℂ), (bt_ : ℂ), w] : Fin 3 → ℂ) 2 = w := rfl
  refine ⟨p51_notMem_nonnegRealRay_of_neg hat_neg, p51_notMem_nonnegRealRay_of_neg hbt_neg,
    fun s hs hray => ?_, fun r hr hzero => ?_⟩
  · rw [h0, h1, h2] at hray
    have him := hray.1
    rw [p51_quad_im at_ bt_ w s] at him
    exact mul_ne_zero hs.ne' hw him
  · rw [h0, h1, h2] at hzero
    have him : (kallenWightmanPoly (at_ : ℂ) (bt_ : ℂ) w r).im = 0 := by
      rw [hzero, Complex.zero_im]
    rw [p51_poly_im at_ bt_ w r] at him
    exact mul_ne_zero hr.ne' hw (neg_eq_zero.mp him)

theorem negReal_triple_ordered_mem_invariantExtendedTube3 {a b c : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : c < 0) (hca : c ≤ a) (hcb : c ≤ b) :
    ![(a : ℂ), (b : ℂ), (c : ℂ)] ∈ invariantExtendedTube3 := by
  rw [invariantExtendedTube3_eq_connectedComponentIn]
  let p : Fin 3 → ℂ := ![(a : ℂ), (b : ℂ), (c : ℂ)]
  refine p51_segment_mem_connectedComponentIn fun t ht => ?_
  let at_ : ℝ := (1 - t) * (-1) + t * a
  let bt_ : ℝ := (1 - t) * (-1) + t * b
  let ct_ : ℝ := (1 - t) * (-4) + t * c
  have hat_neg : at_ < 0 := p51_convex_neg ht (by norm_num) ha
  have hbt_neg : bt_ < 0 := p51_convex_neg ht (by norm_num) hb
  have hct_neg : ct_ < 0 := p51_convex_neg ht (by norm_num) hc
  have hct_at : ct_ ≤ at_ := by nlinarith [ht.1, ht.2, hca]
  have hct_bt : ct_ ≤ bt_ := by nlinarith [ht.1, ht.2, hcb]
  let A : ℝ := Real.sqrt (-at_)
  let B : ℝ := Real.sqrt (-bt_)
  let C : ℝ := Real.sqrt (-ct_)
  have hA_sq : A ^ 2 = -at_ := Real.sq_sqrt (by linarith)
  have hB_sq : B ^ 2 = -bt_ := Real.sq_sqrt (by linarith)
  have hC_sq : C ^ 2 = -ct_ := Real.sq_sqrt (by linarith)
  have hAC : A ≤ C := Real.sqrt_le_sqrt (by linarith)
  have hBC : B ≤ C := Real.sqrt_le_sqrt (by linarith)
  have hAB_lt_C : |A - B| < C := by
    rw [abs_lt]
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by linarith)
    constructor <;> linarith
  have hAB_sq_lt : (A - B) ^ 2 < C ^ 2 := by
    nlinarith [abs_nonneg (A - B), sq_abs (A - B), hAB_lt_C]
  have h_eq : ((1 - t) • basePointInv3 + t • p) = ![(at_ : ℂ), (bt_ : ℂ), (ct_ : ℂ)] := by
    ext k
    rcases p51_fin3_cases k with rfl | rfl | rfl
    · change ((1 - t : ℝ) : ℂ) * basePointInv3 0 + (t : ℂ) * (a : ℂ) = (at_ : ℂ)
      rw [basePointInv3_apply_zero]
      simp only [at_, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_neg]
    · change ((1 - t : ℝ) : ℂ) * basePointInv3 1 + (t : ℂ) * (b : ℂ) = (bt_ : ℂ)
      rw [basePointInv3_apply_one]
      simp only [bt_, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_neg]
    · change ((1 - t : ℝ) : ℂ) * basePointInv3 2 + (t : ℂ) * (c : ℂ) = (ct_ : ℂ)
      rw [basePointInv3_apply_two]
      simp only [ct_, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
  change ((1 - t) • basePointInv3 + t • p) ∈ invariantAlgSet3
  rw [h_eq]
  have h0 : (![(at_ : ℂ), (bt_ : ℂ), (ct_ : ℂ)] : Fin 3 → ℂ) 0 = (at_ : ℂ) := rfl
  have h1 : (![(at_ : ℂ), (bt_ : ℂ), (ct_ : ℂ)] : Fin 3 → ℂ) 1 = (bt_ : ℂ) := rfl
  have h2 : (![(at_ : ℂ), (bt_ : ℂ), (ct_ : ℂ)] : Fin 3 → ℂ) 2 = (ct_ : ℂ) := rfl
  refine ⟨p51_notMem_nonnegRealRay_of_neg hat_neg, p51_notMem_nonnegRealRay_of_neg hbt_neg,
    fun s hs => ?_, fun r hr => ?_⟩
  · rw [h0, h1, h2]
    have h_alg : s ^ 2 * at_ + s * (ct_ - at_ - bt_) + bt_ =
        -((s * A - B) ^ 2 + s * (C ^ 2 - (A - B) ^ 2)) := by
      have ha' : at_ = -A ^ 2 := by linarith [hA_sq]
      have hb' : bt_ = -B ^ 2 := by linarith [hB_sq]
      have hc' : ct_ = -C ^ 2 := by linarith [hC_sq]
      rw [ha', hb', hc']
      ring
    have h_val_neg : s ^ 2 * at_ + s * (ct_ - at_ - bt_) + bt_ < 0 := by
      rw [h_alg]
      have h_pos1 : 0 < s * (C ^ 2 - (A - B) ^ 2) := mul_pos hs (by linarith)
      nlinarith [sq_nonneg (s * A - B)]
    have hC_eq : (s : ℂ) ^ 2 * (at_ : ℂ) + (s : ℂ) * ((ct_ : ℂ) - (at_ : ℂ) - (bt_ : ℂ)) +
        (bt_ : ℂ) = ((s ^ 2 * at_ + s * (ct_ - at_ - bt_) + bt_ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hC_eq]
    exact p51_notMem_nonnegRealRay_of_neg h_val_neg
  · rw [h0, h1, h2]
    have h_alg : r ^ 2 + r * (at_ + bt_ - ct_) + at_ * bt_ =
        (r - A * B) ^ 2 + r * (C ^ 2 - (A - B) ^ 2) := by
      have ha' : at_ = -A ^ 2 := by linarith [hA_sq]
      have hb' : bt_ = -B ^ 2 := by linarith [hB_sq]
      have hc' : ct_ = -C ^ 2 := by linarith [hC_sq]
      rw [ha', hb', hc']
      ring
    have h_val_pos : 0 < r ^ 2 + r * (at_ + bt_ - ct_) + at_ * bt_ := by
      rw [h_alg]
      have h_pos1 : 0 < r * (C ^ 2 - (A - B) ^ 2) := mul_pos hr (by linarith)
      nlinarith [sq_nonneg (r - A * B)]
    have hC_eq : kallenWightmanPoly (at_ : ℂ) (bt_ : ℂ) (ct_ : ℂ) r =
        ((r ^ 2 + r * (at_ + bt_ - ct_) + at_ * bt_ : ℝ) : ℂ) := by
      dsimp [kallenWightmanPoly]
      push_cast
      ring
    rw [hC_eq]
    exact Complex.ofReal_ne_zero.mpr h_val_pos.ne'

private lemma p51_permInv3_swap12 (W₀ W₁ W₂ : ℂ) :
    permInv3 (Equiv.swap 1 2) ![W₀, W₁, W₂] = ![W₂, W₁, W₀] := by
  have i0 : Equiv.swap (1 : Fin 3) 2 (0 + 2) + 1 = 2 := by decide
  have i1 : Equiv.swap (1 : Fin 3) 2 (1 + 2) + 1 = 1 := by decide
  have i2 : Equiv.swap (1 : Fin 3) 2 (2 + 2) + 1 = 0 := by decide
  ext k
  rcases p51_fin3_cases k with rfl | rfl | rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (1 : Fin 3) 2 (0 + 2) + 1) = W₂
    rw [i0]; rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (1 : Fin 3) 2 (1 + 2) + 1) = W₁
    rw [i1]; rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (1 : Fin 3) 2 (2 + 2) + 1) = W₀
    rw [i2]; rfl

private lemma p51_permInv3_swap01 (W₀ W₁ W₂ : ℂ) :
    permInv3 (Equiv.swap 0 1) ![W₀, W₁, W₂] = ![W₀, W₂, W₁] := by
  have i0 : Equiv.swap (0 : Fin 3) 1 (0 + 2) + 1 = 0 := by decide
  have i1 : Equiv.swap (0 : Fin 3) 1 (1 + 2) + 1 = 2 := by decide
  have i2 : Equiv.swap (0 : Fin 3) 1 (2 + 2) + 1 = 1 := by decide
  ext k
  rcases p51_fin3_cases k with rfl | rfl | rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (0 : Fin 3) 1 (0 + 2) + 1) = W₀
    rw [i0]; rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (0 : Fin 3) 1 (1 + 2) + 1) = W₂
    rw [i1]; rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (0 : Fin 3) 1 (2 + 2) + 1) = W₁
    rw [i2]; rfl

private lemma p51_permInv3_swap02 (W₀ W₁ W₂ : ℂ) :
    permInv3 (Equiv.swap 0 2) ![W₀, W₁, W₂] = ![W₁, W₀, W₂] := by
  have i0 : Equiv.swap (0 : Fin 3) 2 (0 + 2) + 1 = 1 := by decide
  have i1 : Equiv.swap (0 : Fin 3) 2 (1 + 2) + 1 = 0 := by decide
  have i2 : Equiv.swap (0 : Fin 3) 2 (2 + 2) + 1 = 2 := by decide
  ext k
  rcases p51_fin3_cases k with rfl | rfl | rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (0 : Fin 3) 2 (0 + 2) + 1) = W₁
    rw [i0]; rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (0 : Fin 3) 2 (1 + 2) + 1) = W₀
    rw [i1]; rfl
  · change (![W₀, W₁, W₂] : Fin 3 → ℂ) (Equiv.swap (0 : Fin 3) 2 (2 + 2) + 1) = W₂
    rw [i2]; rfl

private lemma p51_mem_invariantPermutedTube3_of_permInv3 {π : Equiv.Perm (Fin 3)}
    {W : Fin 3 → ℂ} (h : permInv3 π W ∈ invariantExtendedTube3) :
    W ∈ invariantPermutedTube3 := by
  rw [invariantPermutedTube3_eq_union_perm]
  exact Set.mem_iUnion.mpr ⟨π, h⟩

theorem negReal_triple_mem_invariantPermutedTube3 {a b c : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : c < 0) :
    ![(a : ℂ), (b : ℂ), (c : ℂ)] ∈ invariantPermutedTube3 := by
  rcases le_total c a with hca | hac
  · rcases le_total c b with hcb | hbc
    · exact p51_invariantExtendedTube3_subset_perm
        (negReal_triple_ordered_mem_invariantExtendedTube3 ha hb hc hca hcb)
    · refine p51_mem_invariantPermutedTube3_of_permInv3 (π := Equiv.swap 0 1) ?_
      rw [p51_permInv3_swap01]
      exact negReal_triple_ordered_mem_invariantExtendedTube3 ha hc hb (by linarith) hbc
  · rcases le_total a b with hab | hba
    · refine p51_mem_invariantPermutedTube3_of_permInv3 (π := Equiv.swap 1 2) ?_
      rw [p51_permInv3_swap12]
      exact negReal_triple_ordered_mem_invariantExtendedTube3 hc hb ha hac hab
    · refine p51_mem_invariantPermutedTube3_of_permInv3 (π := Equiv.swap 0 1) ?_
      rw [p51_permInv3_swap01]
      exact negReal_triple_ordered_mem_invariantExtendedTube3 ha hc hb hba (by linarith)

theorem negReal_negReal_cut_mem_invariantPermutedTube3 {a b : ℝ} {w : ℂ}
    (ha : a < 0) (hb : b < 0) (hw : w ∉ nonnegRealRay) :
    ![(a : ℂ), (b : ℂ), w] ∈ invariantPermutedTube3 := by
  by_cases him : w.im = 0
  · have hre : w.re < 0 := by
      by_contra h_nn
      push Not at h_nn
      exact hw ⟨him, h_nn⟩
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
    rw [hw_eq]
    exact negReal_triple_mem_invariantPermutedTube3 ha hb hre
  · exact p51_invariantExtendedTube3_subset_perm
      (negReal_negReal_nonReal_mem_invariantExtendedTube3 ha hb him)

theorem exists_mem_invariantTube11D3_linear_eq {p₀ p₁ q : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 ≤ p₁) (hq : 0 ≤ q) :
    ∃ W ∈ invariantTube11D3, (p₀ : ℂ) * W 0 + (p₁ : ℂ) * W 1 + W 2 = (q : ℂ) := by
  let C : ℝ := p₀ * (p₁ + 2) ^ 2 + p₁ * (p₀ + 2) ^ 2 + (p₁ - p₀) ^ 2
  let D : ℝ := p₀ + p₁ + 4
  have hC_pos : 0 < C := by
    have h1 : 0 < p₀ * (p₁ + 2) ^ 2 := mul_pos hp₀ (by positivity)
    have h2 : 0 ≤ p₁ * (p₀ + 2) ^ 2 := mul_nonneg hp₁ (by positivity)
    have h3 : 0 ≤ (p₁ - p₀) ^ 2 := sq_nonneg _
    dsimp [C]
    linarith
  have hD_pos : 0 < D := by dsimp [D]; linarith
  let k : ℝ := Real.sqrt ((D + q) / C)
  have hk_sq : k ^ 2 = (D + q) / C := Real.sq_sqrt (by positivity)
  let ζ : ℂ := (((p₁ + 2) * k : ℝ) : ℂ) - Complex.I
  let ξ : ℂ := ((-(p₀ + 2) * k : ℝ) : ℂ) - Complex.I
  let W : Fin 3 → ℂ := ![ζ * ζ, ξ * ξ, (ζ + ξ) * (ζ + ξ)]
  have hζ_im : 0 < -ζ.im := by simp [ζ]
  have hξ_im : 0 < -ξ.im := by simp [ξ]
  refine ⟨W, ⟨ζ, ζ, ξ, ξ, hζ_im, hζ_im, hξ_im, hξ_im, rfl, rfl, rfl⟩, ?_⟩
  have hW0 : W 0 = ζ * ζ := rfl
  have hW1 : W 1 = ξ * ξ := rfl
  have hW2 : W 2 = (ζ + ξ) * (ζ + ξ) := rfl
  rw [hW0, hW1, hW2]
  have hC_ne : C ≠ 0 := hC_pos.ne'
  apply Complex.ext
  · have h_re_alg : p₀ * (((p₁ + 2) * k) ^ 2 - 1) + p₁ * ((-(p₀ + 2) * k) ^ 2 - 1) +
        ((((p₁ + 2) * k + -(p₀ + 2) * k)) ^ 2 - 4) = q := by
      have h1 : p₀ * (((p₁ + 2) * k) ^ 2 - 1) + p₁ * ((-(p₀ + 2) * k) ^ 2 - 1) +
          ((((p₁ + 2) * k + -(p₀ + 2) * k)) ^ 2 - 4) = C * k ^ 2 - D := by
        dsimp [C, D]
        ring
      rw [h1, hk_sq]
      field_simp [hC_ne]
      ring
    simp only [ζ, ξ, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    linarith [h_re_alg]
  · simp only [ζ, ξ, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re]
    ring

private lemma p51_affine_pair_nonzero_contradiction {a₀ a₁ a₂ c : ℂ}
    (ha₀ : a₀ ≠ 0) (ha₂ : a₂ ≠ 0)
    (h : ∀ W ∈ invariantPermutedTube3, a₀ * W 0 + a₁ * W 1 + a₂ * W 2 ≠ c) : False := by
  let p₀ : ℂ := a₀ / a₂
  let p₁ : ℂ := a₁ / a₂
  let q : ℂ := c / a₂
  have hp₀_ne : p₀ ≠ 0 := div_ne_zero ha₀ ha₂
  have h_ray : ∀ u v : ℝ, 0 < u → 0 < v →
      q + p₀ * (u : ℂ) + p₁ * (v : ℂ) ∈ nonnegRealRay := by
    intro u v hu hv
    by_contra hw_cut
    let W : Fin 3 → ℂ := ![((-u : ℝ) : ℂ), ((-v : ℝ) : ℂ), q + p₀ * (u : ℂ) + p₁ * (v : ℂ)]
    have hW_mem : W ∈ invariantPermutedTube3 :=
      negReal_negReal_cut_mem_invariantPermutedTube3 (a := -u) (b := -v)
        (neg_lt_zero.mpr hu) (neg_lt_zero.mpr hv) hw_cut
    apply h W hW_mem
    have hW0 : W 0 = -(u : ℂ) := by simp [W]
    have hW1 : W 1 = -(v : ℂ) := by simp [W]
    have hW2 : W 2 = q + p₀ * (u : ℂ) + p₁ * (v : ℂ) := rfl
    rw [hW0, hW1, hW2]
    dsimp [p₀, p₁, q]
    field_simp [ha₂]
    ring
  have him11 : (q + p₀ * ((1 : ℝ) : ℂ) + p₁ * ((1 : ℝ) : ℂ)).im = 0 :=
    (h_ray 1 1 one_pos one_pos).1
  have him21 : (q + p₀ * ((2 : ℝ) : ℂ) + p₁ * ((1 : ℝ) : ℂ)).im = 0 :=
    (h_ray 2 1 (by norm_num) one_pos).1
  have him12 : (q + p₀ * ((1 : ℝ) : ℂ) + p₁ * ((2 : ℝ) : ℂ)).im = 0 :=
    (h_ray 1 2 one_pos (by norm_num)).1
  have h_im_eq : ∀ u v : ℝ, (q + p₀ * (u : ℂ) + p₁ * (v : ℂ)).im =
      q.im + p₀.im * u + p₁.im * v := by
    intro u v
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hp₀_im : p₀.im = 0 := by
    have h1 := h_im_eq 1 1
    have h2 := h_im_eq 2 1
    linarith [h1, h2, him11, him21]
  have hp₁_im : p₁.im = 0 := by
    have h1 := h_im_eq 1 1
    have h2 := h_im_eq 1 2
    linarith [h1, h2, him11, him12]
  have hq_im : q.im = 0 := by
    have h1 := h_im_eq 1 1
    linarith [h1, him11, hp₀_im, hp₁_im]
  have hp₀_re_ne : p₀.re ≠ 0 := fun hre => hp₀_ne (Complex.ext hre hp₀_im)
  have h_re_nonneg : ∀ u v : ℝ, 0 < u → 0 < v →
      0 ≤ q.re + p₀.re * u + p₁.re * v := by
    intro u v hu hv
    have hr := (h_ray u v hu hv).2
    have hcalc : (q + p₀ * (u : ℂ) + p₁ * (v : ℂ)).re = q.re + p₀.re * u + p₁.re * v := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith [hcalc, hr]
  have hp₀_pos : 0 < p₀.re := by
    by_contra h_le
    push Not at h_le
    have h_neg : p₀.re < 0 := lt_of_le_of_ne h_le hp₀_re_ne
    have h_pos_neg : 0 < -p₀.re := by linarith
    let u : ℝ := 1 + |q.re + p₁.re| / (-p₀.re)
    have hu : 0 < u := by positivity
    have hnn := h_re_nonneg u 1 hu one_pos
    have hm : p₀.re * (|q.re + p₁.re| / (-p₀.re)) = -|q.re + p₁.re| := by
      field_simp [h_neg.ne]
    have hle_abs : q.re + p₁.re ≤ |q.re + p₁.re| := le_abs_self _
    have h_exp : q.re + p₀.re * u + p₁.re * 1 =
        (q.re + p₁.re) - |q.re + p₁.re| + p₀.re := by
      dsimp [u]
      nlinarith [hm]
    linarith
  have hp₁_nn : 0 ≤ p₁.re := by
    by_contra h_lt
    push Not at h_lt
    have h_pos_neg : 0 < -p₁.re := by linarith
    let v : ℝ := 1 + |q.re + p₀.re| / (-p₁.re)
    have hv : 0 < v := by positivity
    have hnn := h_re_nonneg 1 v one_pos hv
    have hm : p₁.re * (|q.re + p₀.re| / (-p₁.re)) = -|q.re + p₀.re| := by
      field_simp [h_lt.ne]
    have hle_abs : q.re + p₀.re ≤ |q.re + p₀.re| := le_abs_self _
    have h_exp : q.re + p₀.re * 1 + p₁.re * v =
        (q.re + p₀.re) - |q.re + p₀.re| + p₁.re := by
      dsimp [v]
      nlinarith [hm]
    linarith
  have hq_nn : 0 ≤ q.re := by
    by_contra h_lt
    push Not at h_lt
    have h_pos_neg : 0 < -q.re := by linarith
    let u : ℝ := (-q.re) / (4 * p₀.re)
    have hu : 0 < u := by positivity
    let v : ℝ := if p₁.re = 0 then 1 else (-q.re) / (4 * p₁.re)
    have hv : 0 < v := by
      by_cases h1 : p₁.re = 0
      · simp [v, h1]
      · have hp₁_pos : 0 < p₁.re := lt_of_le_of_ne hp₁_nn (Ne.symm h1)
        simp only [v, ite_eq_right h1]
        positivity
    have hnn := h_re_nonneg u v hu hv
    have hu_mul : p₀.re * u = (-q.re) / 4 := by
      dsimp [u]
      field_simp [hp₀_pos.ne']
    have hv_mul : p₁.re * v ≤ (-q.re) / 4 := by
      by_cases h1 : p₁.re = 0
      · simp only [v, ite_eq_left h1, h1, zero_mul]
        linarith
      · simp only [v, ite_eq_right h1]
        have h_eq : p₁.re * ((-q.re) / (4 * p₁.re)) = (-q.re) / 4 := by
          field_simp [h1]
        linarith
    linarith
  obtain ⟨W, hW_tube, hW_eq⟩ := exists_mem_invariantTube11D3_linear_eq hp₀_pos hp₁_nn hq_nn
  have hW_perm : W ∈ invariantPermutedTube3 :=
    p51_invariantExtendedTube3_subset_perm (invariantTube11D3_subset_invariantExtendedTube3 hW_tube)
  apply h W hW_perm
  have hp₀_eq : p₀ = (p₀.re : ℂ) := Complex.ext rfl hp₀_im
  have hp₁_eq : p₁ = (p₁.re : ℂ) := Complex.ext rfl hp₁_im
  have hq_eq : q = (q.re : ℂ) := Complex.ext rfl hq_im
  rw [← hp₀_eq, ← hp₁_eq, ← hq_eq] at hW_eq
  have h_mul := congrArg (a₂ * ·) hW_eq
  dsimp [p₀, p₁, q] at h_mul
  field_simp [ha₂] at h_mul
  linear_combination h_mul

theorem affine_nonvanishing_invariantPermutedTube3_classification {a₀ a₁ a₂ c : ℂ}
    (h : ∀ W ∈ invariantPermutedTube3, a₀ * W 0 + a₁ * W 1 + a₂ * W 2 ≠ c) :
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ c ≠ 0) ∨
    (a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ c / a₀ ∈ nonnegRealRay) ∨
    (a₀ = 0 ∧ a₁ ≠ 0 ∧ a₂ = 0 ∧ c / a₁ ∈ nonnegRealRay) ∨
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ ≠ 0 ∧ c / a₂ ∈ nonnegRealRay) := by
  by_cases ha₀ : a₀ = 0 <;> by_cases ha₁ : a₁ = 0 <;> by_cases ha₂ : a₂ = 0
  · refine Or.inl ⟨ha₀, ha₁, ha₂, fun hc => ?_⟩
    have hbase : basePointInv3 ∈ invariantPermutedTube3 :=
      p51_invariantExtendedTube3_subset_perm
        (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
    apply h basePointInv3 hbase
    simp [ha₀, ha₁, ha₂, hc]
  · refine Or.inr (Or.inr (Or.inr ⟨ha₀, ha₁, ha₂, ?_⟩))
    by_contra h_not
    let W : Fin 3 → ℂ := ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), c / a₂]
    have hW_mem : W ∈ invariantPermutedTube3 :=
      negReal_negReal_cut_mem_invariantPermutedTube3 (a := -1) (b := -1)
        (by norm_num) (by norm_num) h_not
    apply h W hW_mem
    have hW2 : W 2 = c / a₂ := rfl
    simp [ha₀, ha₁, hW2, mul_div_cancel₀ _ ha₂]
  · refine Or.inr (Or.inr (Or.inl ⟨ha₀, ha₁, ha₂, ?_⟩))
    by_contra h_not
    have h_mem : ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), c / a₁] ∈ invariantPermutedTube3 :=
      negReal_negReal_cut_mem_invariantPermutedTube3 (a := -1) (b := -1)
        (by norm_num) (by norm_num) h_not
    have h_mem' := invariantPermutedTube3_perm_invariant (Equiv.swap 0 1) h_mem
    rw [p51_permInv3_swap01] at h_mem'
    apply h ![((-1 : ℝ) : ℂ), c / a₁, ((-1 : ℝ) : ℂ)] h_mem'
    change a₀ * ((-1 : ℝ) : ℂ) + a₁ * (c / a₁) + a₂ * ((-1 : ℝ) : ℂ) = c
    rw [ha₀, ha₂]
    simp only [zero_mul, zero_add, add_zero, mul_div_cancel₀ _ ha₁]
  · refine False.elim (p51_affine_pair_nonzero_contradiction (a₁ := a₀) (c := c) ha₁ ha₂ ?_)
    intro W hW
    have hW_perm : permInv3 (Equiv.swap 0 2) W ∈ invariantPermutedTube3 :=
      invariantPermutedTube3_perm_invariant (Equiv.swap 0 2) hW
    have h_eq : permInv3 (Equiv.swap 0 2) W = ![W 1, W 0, W 2] := by
      have h_id : ![W 0, W 1, W 2] = W := by
        ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
      have h_sw := p51_permInv3_swap02 (W 0) (W 1) (W 2)
      rwa [h_id] at h_sw
    rw [h_eq] at hW_perm
    have hres := h ![W 1, W 0, W 2] hW_perm
    intro heq
    apply hres
    change a₀ * W 1 + a₁ * W 0 + a₂ * W 2 = c
    rw [ha₀, zero_mul, zero_add]
    rw [ha₀, zero_mul, add_zero] at heq
    exact heq
  · refine Or.inr (Or.inl ⟨ha₀, ha₁, ha₂, ?_⟩)
    by_contra h_not
    have h_mem : ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), c / a₀] ∈ invariantPermutedTube3 :=
      negReal_negReal_cut_mem_invariantPermutedTube3 (a := -1) (b := -1)
        (by norm_num) (by norm_num) h_not
    have h_mem' := invariantPermutedTube3_perm_invariant (Equiv.swap 1 2) h_mem
    rw [p51_permInv3_swap12] at h_mem'
    apply h ![c / a₀, ((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ)] h_mem'
    change a₀ * (c / a₀) + a₁ * ((-1 : ℝ) : ℂ) + a₂ * ((-1 : ℝ) : ℂ) = c
    rw [ha₁, ha₂]
    simp only [zero_mul, add_zero, mul_div_cancel₀ _ ha₀]
  · exact False.elim (p51_affine_pair_nonzero_contradiction ha₀ ha₂ h)
  · refine False.elim (p51_affine_pair_nonzero_contradiction (a₁ := a₂) (c := c) ha₀ ha₁ ?_)
    intro W hW
    have hW_perm : permInv3 (Equiv.swap 0 1) W ∈ invariantPermutedTube3 :=
      invariantPermutedTube3_perm_invariant (Equiv.swap 0 1) hW
    have h_eq : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
      have h_id : ![W 0, W 1, W 2] = W := by
        ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
      have h_sw := p51_permInv3_swap01 (W 0) (W 1) (W 2)
      rwa [h_id] at h_sw
    rw [h_eq] at hW_perm
    have hres := h ![W 0, W 2, W 1] hW_perm
    intro heq
    apply hres
    change a₀ * W 0 + a₁ * W 2 + a₂ * W 1 = c
    rw [ha₂, zero_mul, add_zero]
    rw [ha₂, zero_mul, add_zero] at heq
    exact heq
  · exact False.elim (p51_affine_pair_nonzero_contradiction ha₀ ha₂ h)

theorem no_nontrivial_affine_barrier_invariantPermutedTube3 {a₀ a₁ a₂ c : ℂ}
    (h : ∀ W ∈ invariantPermutedTube3, a₀ * W 0 + a₁ * W 1 + a₂ * W 2 ≠ c) :
    ∀ W ∈ invariantCutDomain3, a₀ * W 0 + a₁ * W 1 + a₂ * W 2 ≠ c := by
  rcases affine_nonvanishing_invariantPermutedTube3_classification h with
    ⟨rfl, rfl, rfl, hc⟩ | ⟨ha₀, rfl, rfl, hc⟩ | ⟨rfl, ha₁, rfl, hc⟩ | ⟨rfl, rfl, ha₂, hc⟩
  · intro W _
    simpa using hc.symm
  · intro W hW heq
    have h0 : W 0 = c / a₀ := by
      apply eq_div_of_mul_eq ha₀
      linear_combination heq
    exact hW 0 (h0 ▸ hc)
  · intro W hW heq
    have h1 : W 1 = c / a₁ := by
      apply eq_div_of_mul_eq ha₁
      linear_combination heq
    exact hW 1 (h1 ▸ hc)
  · intro W hW heq
    have h2 : W 2 = c / a₂ := by
      apply eq_div_of_mul_eq ha₂
      linear_combination heq
    exact hW 2 (h2 ▸ hc)

theorem exists_sqrt_re_pos_of_notMem_nonnegRealRay {w : ℂ} (hw : w ∉ nonnegRealRay) :
    ∃ s : ℂ, 0 < s.re ∧ s ^ 2 = -w := by
  obtain ⟨α, hα_im, hα_sq⟩ := exists_sq_eq_of_notMem_nonnegRealRay hw
  refine ⟨Complex.I * α, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    exact hα_im
  · calc (Complex.I * α) ^ 2 = Complex.I ^ 2 * α ^ 2 := by ring
      _ = -w := by rw [Complex.I_sq, hα_sq]; ring

theorem invariantExtendedTube3_proj01_surjective {w₀ w₁ : ℂ}
    (h0 : w₀ ∉ nonnegRealRay) (h1 : w₁ ∉ nonnegRealRay) :
    ∃ W ∈ invariantExtendedTube3, W 0 = w₀ ∧ W 1 = w₁ := by
  obtain ⟨α, hα_im, hα_sq⟩ := exists_sq_eq_of_notMem_nonnegRealRay h0
  obtain ⟨β, hβ_im, hβ_sq⟩ := exists_sq_eq_of_notMem_nonnegRealRay h1
  let W : Fin 3 → ℂ := ![α * α, β * β, (α + β) * (α + β)]
  refine ⟨W, invariantTube11D3_subset_invariantExtendedTube3
    ⟨α, α, β, β, hα_im, hα_im, hβ_im, hβ_im, rfl, rfl, rfl⟩, ?_, ?_⟩
  · change α * α = w₀
    rwa [← sq]
  · change β * β = w₁
    rwa [← sq]

theorem invariantPermutedTube3_proj_pair_surjective {i j : Fin 3} (hij : i ≠ j)
    {w₁ w₂ : ℂ} (h1 : w₁ ∉ nonnegRealRay) (h2 : w₂ ∉ nonnegRealRay) :
    ∃ W ∈ invariantPermutedTube3, W i = w₁ ∧ W j = w₂ := by
  rcases p51_fin3_cases i with rfl | rfl | rfl <;>
    rcases p51_fin3_cases j with rfl | rfl | rfl
  · exact False.elim (hij rfl)
  · obtain ⟨W, hW, h0, h1'⟩ := invariantExtendedTube3_proj01_surjective h1 h2
    exact ⟨W, p51_invariantExtendedTube3_subset_perm hW, h0, h1'⟩
  · obtain ⟨W, hW, h0, h1'⟩ := invariantExtendedTube3_proj01_surjective h1 h2
    have hW_perm : W ∈ invariantPermutedTube3 := p51_invariantExtendedTube3_subset_perm hW
    have hW'_perm := invariantPermutedTube3_perm_invariant (Equiv.swap 0 1) hW_perm
    have hW_eq : W = ![W 0, W 1, W 2] := by
      ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
    have hW'_eq : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
      conv_lhs => rw [hW_eq]
      exact p51_permInv3_swap01 (W 0) (W 1) (W 2)
    rw [hW'_eq] at hW'_perm
    exact ⟨![W 0, W 2, W 1], hW'_perm, h0, h1'⟩
  · obtain ⟨W, hW, h0, h1'⟩ := invariantExtendedTube3_proj01_surjective h2 h1
    exact ⟨W, p51_invariantExtendedTube3_subset_perm hW, h1', h0⟩
  · exact False.elim (hij rfl)
  · obtain ⟨W, hW, h0, h1'⟩ := invariantExtendedTube3_proj01_surjective h2 h1
    have hW_perm : W ∈ invariantPermutedTube3 := p51_invariantExtendedTube3_subset_perm hW
    have hW'_perm := invariantPermutedTube3_perm_invariant (Equiv.swap 1 2) hW_perm
    have hW_eq : W = ![W 0, W 1, W 2] := by
      ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
    have hW'_eq : permInv3 (Equiv.swap 1 2) W = ![W 2, W 1, W 0] := by
      conv_lhs => rw [hW_eq]
      exact p51_permInv3_swap12 (W 0) (W 1) (W 2)
    rw [hW'_eq] at hW'_perm
    exact ⟨![W 2, W 1, W 0], hW'_perm, h1', h0⟩
  · obtain ⟨W, hW, h0, h1'⟩ := invariantExtendedTube3_proj01_surjective h2 h1
    have hW_perm : W ∈ invariantPermutedTube3 := p51_invariantExtendedTube3_subset_perm hW
    have hW'_perm := invariantPermutedTube3_perm_invariant (Equiv.swap 0 1) hW_perm
    have hW_eq : W = ![W 0, W 1, W 2] := by
      ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
    have hW'_eq : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
      conv_lhs => rw [hW_eq]
      exact p51_permInv3_swap01 (W 0) (W 1) (W 2)
    rw [hW'_eq] at hW'_perm
    exact ⟨![W 0, W 2, W 1], hW'_perm, h1', h0⟩
  · obtain ⟨W, hW, h0, h1'⟩ := invariantExtendedTube3_proj01_surjective h1 h2
    have hW_perm : W ∈ invariantPermutedTube3 := p51_invariantExtendedTube3_subset_perm hW
    have hW'_perm := invariantPermutedTube3_perm_invariant (Equiv.swap 1 2) hW_perm
    have hW_eq : W = ![W 0, W 1, W 2] := by
      ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
    have hW'_eq : permInv3 (Equiv.swap 1 2) W = ![W 2, W 1, W 0] := by
      conv_lhs => rw [hW_eq]
      exact p51_permInv3_swap12 (W 0) (W 1) (W 2)
    rw [hW'_eq] at hW'_perm
    exact ⟨![W 2, W 1, W 0], hW'_perm, h0, h1'⟩
  · exact False.elim (hij rfl)

theorem no_twoVariable_barrier_invariantPermutedTube3 {i j : Fin 3} (hij : i ≠ j)
    {g : ℂ → ℂ → ℂ} (hg : ∀ W ∈ invariantPermutedTube3, g (W i) (W j) ≠ 0) :
    ∀ W ∈ invariantCutDomain3, g (W i) (W j) ≠ 0 := by
  intro W hW
  obtain ⟨W', hW'_mem, hWi, hWj⟩ :=
    invariantPermutedTube3_proj_pair_surjective hij (hW i) (hW j)
  rw [← hWi, ← hWj]
  exact hg W' hW'_mem

def kallenDiscriminant3 (W : Fin 3 → ℂ) : ℂ :=
  W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 - 2 * W 0 * W 1 - 2 * W 1 * W 2 - 2 * W 2 * W 0

private lemma p51_invariantTube11D3_of_sqrt_sum {a b c : ℂ}
    {sa sb : ℂ} (hsa_re : 0 < sa.re) (hsb_re : 0 < sb.re)
    (ha : a = -(sa ^ 2)) (hb : b = -(sb ^ 2)) (hc : c = -((sa + sb) ^ 2)) :
    ![a, b, c] ∈ invariantExtendedTube3 := by
  refine invariantTube11D3_subset_invariantExtendedTube3 ⟨-Complex.I * sa, -Complex.I * sa,
    -Complex.I * sb, -Complex.I * sb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Complex.mul_im] using hsa_re
  · simpa [Complex.mul_im] using hsa_re
  · simpa [Complex.mul_im] using hsb_re
  · simpa [Complex.mul_im] using hsb_re
  · change a = (-Complex.I * sa) * (-Complex.I * sa)
    rw [ha]
    calc -(sa ^ 2) = Complex.I ^ 2 * sa ^ 2 := by rw [Complex.I_sq]; ring
      _ = (-Complex.I * sa) * (-Complex.I * sa) := by ring
  · change b = (-Complex.I * sb) * (-Complex.I * sb)
    rw [hb]
    calc -(sb ^ 2) = Complex.I ^ 2 * sb ^ 2 := by rw [Complex.I_sq]; ring
      _ = (-Complex.I * sb) * (-Complex.I * sb) := by ring
  · change c = (-Complex.I * sa + -Complex.I * sb) * (-Complex.I * sa + -Complex.I * sb)
    rw [hc]
    calc -((sa + sb) ^ 2) = Complex.I ^ 2 * (sa + sb) ^ 2 := by rw [Complex.I_sq]; ring
      _ = (-Complex.I * sa + -Complex.I * sb) * (-Complex.I * sa + -Complex.I * sb) := by ring

theorem kallenDiscriminant3_zero_inter_cutDomain_subset_invariantPermutedTube3 :
    { W : Fin 3 → ℂ | W ∈ invariantCutDomain3 ∧ kallenDiscriminant3 W = 0 } ⊆
      invariantPermutedTube3 := by
  rintro W ⟨hW_cut, hW_zero⟩
  obtain ⟨s₀, hs₀_re, hs₀_sq⟩ := exists_sqrt_re_pos_of_notMem_nonnegRealRay (hW_cut 0)
  obtain ⟨s₁, hs₁_re, hs₁_sq⟩ := exists_sqrt_re_pos_of_notMem_nonnegRealRay (hW_cut 1)
  obtain ⟨s₂, hs₂_re, hs₂_sq⟩ := exists_sqrt_re_pos_of_notMem_nonnegRealRay (hW_cut 2)
  have hW0 : W 0 = -(s₀ ^ 2) := by linear_combination hs₀_sq
  have hW1 : W 1 = -(s₁ ^ 2) := by linear_combination hs₁_sq
  have hW2 : W 2 = -(s₂ ^ 2) := by linear_combination hs₂_sq
  have h_fac : kallenDiscriminant3 W =
      -(s₀ + s₁ + s₂) * (s₀ + s₁ - s₂) * (s₀ - s₁ + s₂) * (-s₀ + s₁ + s₂) := by
    dsimp [kallenDiscriminant3]
    rw [hW0, hW1, hW2]
    ring
  rw [h_fac] at hW_zero
  have h_sum_ne : s₀ + s₁ + s₂ ≠ 0 := by
    intro h0
    have hre : (s₀ + s₁ + s₂).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re] at hre
    linarith
  have hW_vec : W = ![W 0, W 1, W 2] := by
    ext k; rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
  rcases mul_eq_zero.mp hW_zero with h123 | hs012
  · rcases mul_eq_zero.mp h123 with h12 | hs021
    · rcases mul_eq_zero.mp h12 with hneg | hs2
      · exact False.elim (h_sum_ne (neg_eq_zero.mp hneg))
      · have hs₂_eq : s₂ = s₀ + s₁ := (sub_eq_zero.mp hs2).symm
        have hW2' : W 2 = -((s₀ + s₁) ^ 2) := by rw [hW2, hs₂_eq]
        have hext := p51_invariantTube11D3_of_sqrt_sum hs₀_re hs₁_re hW0 hW1 hW2'
        rw [← hW_vec] at hext
        exact p51_invariantExtendedTube3_subset_perm hext
    · have hs₁_eq : s₁ = s₀ + s₂ := by linear_combination -hs021
      have hW1' : W 1 = -((s₀ + s₂) ^ 2) := by rw [hW1, hs₁_eq]
      have hext := p51_invariantTube11D3_of_sqrt_sum hs₀_re hs₂_re hW0 hW2 hW1'
      refine p51_mem_invariantPermutedTube3_of_permInv3 (π := Equiv.swap 0 1) ?_
      have h_sw : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
        conv_lhs => rw [hW_vec]
        exact p51_permInv3_swap01 (W 0) (W 1) (W 2)
      rwa [h_sw]
  · have hs₀_eq : s₀ = s₂ + s₁ := by linear_combination -hs012
    have hW0' : W 0 = -((s₂ + s₁) ^ 2) := by rw [hW0, hs₀_eq]
    have hext := p51_invariantTube11D3_of_sqrt_sum hs₂_re hs₁_re hW2 hW1 hW0'
    refine p51_mem_invariantPermutedTube3_of_permInv3 (π := Equiv.swap 1 2) ?_
    have h_sw : permInv3 (Equiv.swap 1 2) W = ![W 2, W 1, W 0] := by
      conv_lhs => rw [hW_vec]
      exact p51_permInv3_swap12 (W 0) (W 1) (W 2)
    rwa [h_sw]

theorem no_kallenDiscriminant3_barrier :
    (∃ W ∈ invariantExtendedTube3, kallenDiscriminant3 W = 0) ∧
    (¬ ∃ W ∈ invariantCutDomain3 \ invariantPermutedTube3, kallenDiscriminant3 W = 0) := by
  refine ⟨⟨![(-1 : ℂ), (-1 : ℂ), (-4 : ℂ)],
      invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3, ?_⟩, ?_⟩
  · dsimp [kallenDiscriminant3]
    norm_num
  · rintro ⟨W, ⟨hW_cut, hW_not⟩, hW_zero⟩
    exact hW_not (kallenDiscriminant3_zero_inter_cutDomain_subset_invariantPermutedTube3
      ⟨hW_cut, hW_zero⟩)

private lemma p51_complexMinkowskiBilin_explicit (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
  simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, minkowskiMetric, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma p51_complexLorentz_smul_sub (Λ : SpecialSpecialComplexLorentzGroup)
    (u v : Fin 4 → ℂ) :
    Λ • u - Λ • v = Λ • (u - v) := by
  change Λ.val.val *ᵥ u - Λ.val.val *ᵥ v = Λ.val.val *ᵥ (u - v)
  rw [Matrix.mulVec_sub]

private lemma p51_complexMinkowskiSq_sub (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiSq (ζ₁ - ζ₂) =
      complexMinkowskiSq ζ₁ - 2 * complexMinkowskiBilin ζ₁ ζ₂ + complexMinkowskiSq ζ₂ := by
  rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, complexMinkowskiSq_explicit,
    p51_complexMinkowskiBilin_explicit]
  simp only [Pi.sub_apply]
  ring

private lemma p51_complexMinkowskiSq_add (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiSq (ζ₁ + ζ₂) =
      complexMinkowskiSq ζ₁ + 2 * complexMinkowskiBilin ζ₁ ζ₂ + complexMinkowskiSq ζ₂ := by
  rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, complexMinkowskiSq_explicit,
    p51_complexMinkowskiBilin_explicit]
  simp only [Pi.add_apply]
  ring

private lemma p51_complexMinkowskiBilin_comm (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ = complexMinkowskiBilin ζ₂ ζ₁ := by
  rw [p51_complexMinkowskiBilin_explicit, p51_complexMinkowskiBilin_explicit]
  ring

def invariantMap4 (z : Fin 4 → Fin 4 → ℂ) : Fin 6 → ℂ :=
  fun k =>
    if k = 0 then complexMinkowskiSq (z 0 - z 1)
    else if k = 1 then complexMinkowskiSq (z 1 - z 2)
    else if k = 2 then complexMinkowskiSq (z 2 - z 3)
    else if k = 3 then complexMinkowskiSq (z 0 - z 2)
    else if k = 4 then complexMinkowskiSq (z 1 - z 3)
    else complexMinkowskiSq (z 0 - z 3)

lemma invariantMap4_apply_zero (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 z 0 = complexMinkowskiSq (z 0 - z 1) := rfl

lemma invariantMap4_apply_one (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 z 1 = complexMinkowskiSq (z 1 - z 2) := rfl

lemma invariantMap4_apply_two (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 z 2 = complexMinkowskiSq (z 2 - z 3) := rfl

lemma invariantMap4_apply_three (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 z 3 = complexMinkowskiSq (z 0 - z 2) := rfl

lemma invariantMap4_apply_four (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 z 4 = complexMinkowskiSq (z 1 - z 3) := rfl

lemma invariantMap4_apply_five (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 z 5 = complexMinkowskiSq (z 0 - z 3) := rfl

private lemma p51_differentiable_complexMinkowskiSq_diff (i j : Fin 4) :
    Differentiable ℂ (fun z : Fin 4 → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) :=
  differentiable_complexMinkowskiSq.comp ((differentiable_apply i).sub (differentiable_apply j))

private lemma p51_analyticOnNhd_complexMinkowskiSq_diff (i j : Fin 4) :
    AnalyticOnNhd ℂ (fun z : Fin 4 → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) Set.univ := by
  let coord (μ : Fin 4) : (Fin 4 → Fin 4 → ℂ) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => Fin 4 → ℂ) i)) -
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => Fin 4 → ℂ) j))
  have h_eq : (fun z : Fin 4 → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) =
      (((fun z => (coord 0 z) ^ 2) - (fun z => (coord 1 z) ^ 2)) -
        (fun z => (coord 2 z) ^ 2)) - (fun z => (coord 3 z) ^ 2) := by
    ext z
    dsimp [coord]
    exact complexMinkowskiSq_explicit (z i - z j)
  rw [h_eq]
  exact (((((coord 0).analyticOnNhd Set.univ).pow 2).sub
    (((coord 1).analyticOnNhd Set.univ).pow 2)).sub
    (((coord 2).analyticOnNhd Set.univ).pow 2)).sub
    (((coord 3).analyticOnNhd Set.univ).pow 2)

lemma differentiable_invariantMap4 : Differentiable ℂ invariantMap4 := by
  refine differentiable_pi.mpr fun k => ?_
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p51_differentiable_complexMinkowskiSq_diff 0 1
  · exact p51_differentiable_complexMinkowskiSq_diff 1 2
  · exact p51_differentiable_complexMinkowskiSq_diff 2 3
  · exact p51_differentiable_complexMinkowskiSq_diff 0 2
  · exact p51_differentiable_complexMinkowskiSq_diff 1 3
  · exact p51_differentiable_complexMinkowskiSq_diff 0 3

lemma continuous_invariantMap4 : Continuous invariantMap4 :=
  differentiable_invariantMap4.continuous

lemma analyticOnNhd_invariantMap4 : AnalyticOnNhd ℂ invariantMap4 Set.univ := by
  refine AnalyticOnNhd.pi fun k => ?_
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p51_analyticOnNhd_complexMinkowskiSq_diff 0 1
  · exact p51_analyticOnNhd_complexMinkowskiSq_diff 1 2
  · exact p51_analyticOnNhd_complexMinkowskiSq_diff 2 3
  · exact p51_analyticOnNhd_complexMinkowskiSq_diff 0 2
  · exact p51_analyticOnNhd_complexMinkowskiSq_diff 1 3
  · exact p51_analyticOnNhd_complexMinkowskiSq_diff 0 3

lemma invariantMap4_add_const (c : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (fun i => z i + c) = invariantMap4 z := by
  have hsub : ∀ i j : Fin 4, (z i + c) - (z j + c) = z i - z j := fun i j => by
    ext μ
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change complexMinkowskiSq ((z 0 + c) - (z 1 + c)) = complexMinkowskiSq (z 0 - z 1)
    rw [hsub 0 1]
  · change complexMinkowskiSq ((z 1 + c) - (z 2 + c)) = complexMinkowskiSq (z 1 - z 2)
    rw [hsub 1 2]
  · change complexMinkowskiSq ((z 2 + c) - (z 3 + c)) = complexMinkowskiSq (z 2 - z 3)
    rw [hsub 2 3]
  · change complexMinkowskiSq ((z 0 + c) - (z 2 + c)) = complexMinkowskiSq (z 0 - z 2)
    rw [hsub 0 2]
  · change complexMinkowskiSq ((z 1 + c) - (z 3 + c)) = complexMinkowskiSq (z 1 - z 3)
    rw [hsub 1 3]
  · change complexMinkowskiSq ((z 0 + c) - (z 3 + c)) = complexMinkowskiSq (z 0 - z 3)
    rw [hsub 0 3]

lemma invariantMap4_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (Λ • z) = invariantMap4 z := by
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change complexMinkowskiSq (Λ • z 0 - Λ • z 1) = complexMinkowskiSq (z 0 - z 1)
    rw [p51_complexLorentz_smul_sub Λ (z 0) (z 1), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 1 - Λ • z 2) = complexMinkowskiSq (z 1 - z 2)
    rw [p51_complexLorentz_smul_sub Λ (z 1) (z 2), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 2 - Λ • z 3) = complexMinkowskiSq (z 2 - z 3)
    rw [p51_complexLorentz_smul_sub Λ (z 2) (z 3), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 0 - Λ • z 2) = complexMinkowskiSq (z 0 - z 2)
    rw [p51_complexLorentz_smul_sub Λ (z 0) (z 2), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 1 - Λ • z 3) = complexMinkowskiSq (z 1 - z 3)
    rw [p51_complexLorentz_smul_sub Λ (z 1) (z 3), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 0 - Λ • z 3) = complexMinkowskiSq (z 0 - z 3)
    rw [p51_complexLorentz_smul_sub Λ (z 0) (z 3), complexMinkowskiSq_lorentz_invariant]

lemma invariantMap4_smul (c : ℂ) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (c • z) = (c ^ 2) • invariantMap4 z := by
  have hsub : ∀ i j : Fin 4, c • z i - c • z j = c • (z i - z j) := fun i j =>
    (smul_sub c (z i) (z j)).symm
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change complexMinkowskiSq (c • z 0 - c • z 1) = c ^ 2 * complexMinkowskiSq (z 0 - z 1)
    rw [hsub 0 1, complexMinkowskiSq_smul]
  · change complexMinkowskiSq (c • z 1 - c • z 2) = c ^ 2 * complexMinkowskiSq (z 1 - z 2)
    rw [hsub 1 2, complexMinkowskiSq_smul]
  · change complexMinkowskiSq (c • z 2 - c • z 3) = c ^ 2 * complexMinkowskiSq (z 2 - z 3)
    rw [hsub 2 3, complexMinkowskiSq_smul]
  · change complexMinkowskiSq (c • z 0 - c • z 2) = c ^ 2 * complexMinkowskiSq (z 0 - z 2)
    rw [hsub 0 2, complexMinkowskiSq_smul]
  · change complexMinkowskiSq (c • z 1 - c • z 3) = c ^ 2 * complexMinkowskiSq (z 1 - z 3)
    rw [hsub 1 3, complexMinkowskiSq_smul]
  · change complexMinkowskiSq (c • z 0 - c • z 3) = c ^ 2 * complexMinkowskiSq (z 0 - z 3)
    rw [hsub 0 3, complexMinkowskiSq_smul]

def diffTuple4 (z : Fin 4 → Fin 4 → ℂ) : Fin 3 → Fin 4 → ℂ :=
  ![z 0 - z 1, z 1 - z 2, z 2 - z 3]

def gramMatrix4 (z : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b)

def gramMatrixOfInv4 (W : Fin 6 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![W 0, (W 3 - W 0 - W 1) / 2, (W 5 - W 3 - W 4 + W 1) / 2],
    ![(W 3 - W 0 - W 1) / 2, W 1, (W 4 - W 1 - W 2) / 2],
    ![(W 5 - W 3 - W 4 + W 1) / 2, (W 4 - W 1 - W 2) / 2, W 2]]

def gramDet4 (W : Fin 6 → ℂ) : ℂ :=
  Matrix.det (gramMatrixOfInv4 W)

lemma gramMatrixOfInv4_transpose (W : Fin 6 → ℂ) :
    (gramMatrixOfInv4 W)ᵀ = gramMatrixOfInv4 W := by
  ext a b
  rcases p51_fin3_cases a with rfl | rfl | rfl <;>
    rcases p51_fin3_cases b with rfl | rfl | rfl <;> rfl

lemma gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 (z : Fin 4 → Fin 4 → ℂ) :
    gramMatrixOfInv4 (invariantMap4 z) = gramMatrix4 z := by
  ext a b
  dsimp [gramMatrixOfInv4, gramMatrix4, diffTuple4]
  rw [invariantMap4_apply_zero, invariantMap4_apply_one, invariantMap4_apply_two,
    invariantMap4_apply_three, invariantMap4_apply_four, invariantMap4_apply_five]
  rcases p51_fin3_cases a with rfl | rfl | rfl <;>
    rcases p51_fin3_cases b with rfl | rfl | rfl <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    repeat rw [complexMinkowskiSq_explicit]
    rw [p51_complexMinkowskiBilin_explicit]
    simp only [Pi.sub_apply]
    ring

lemma gramDet4_invariantMap4 (z : Fin 4 → Fin 4 → ℂ) :
    gramDet4 (invariantMap4 z) = Matrix.det (gramMatrix4 z) := by
  dsimp [gramDet4]
  rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]

lemma differentiable_gramDet4 : Differentiable ℂ gramDet4 := by
  let p : (Fin 6 → ℂ) → ℂ := fun W =>
    gramMatrixOfInv4 W 0 0 * gramMatrixOfInv4 W 1 1 * gramMatrixOfInv4 W 2 2 +
    gramMatrixOfInv4 W 0 1 * gramMatrixOfInv4 W 1 2 * gramMatrixOfInv4 W 2 0 +
    gramMatrixOfInv4 W 0 2 * gramMatrixOfInv4 W 1 0 * gramMatrixOfInv4 W 2 1 -
    gramMatrixOfInv4 W 0 2 * gramMatrixOfInv4 W 1 1 * gramMatrixOfInv4 W 2 0 -
    gramMatrixOfInv4 W 0 0 * gramMatrixOfInv4 W 1 2 * gramMatrixOfInv4 W 2 1 -
    gramMatrixOfInv4 W 0 1 * gramMatrixOfInv4 W 1 0 * gramMatrixOfInv4 W 2 2
  have h_eq : gramDet4 = p := by
    ext W
    dsimp [gramDet4, p]
    rw [Matrix.det_fin_three]
    ring
  rw [h_eq]
  have dW : ∀ k : Fin 6, Differentiable ℂ (fun W : Fin 6 → ℂ => W k) := fun k =>
    differentiable_apply k
  have dsub : ∀ {f g : (Fin 6 → ℂ) → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
      Differentiable ℂ (fun W => f W - g W) := fun hf hg => hf.sub hg
  have dadd : ∀ {f g : (Fin 6 → ℂ) → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
      Differentiable ℂ (fun W => f W + g W) := fun hf hg => hf.add hg
  have ddiv2 : ∀ {f : (Fin 6 → ℂ) → ℂ}, Differentiable ℂ f →
      Differentiable ℂ (fun W => f W / 2) := by
    intro _ hf
    simp_rw [div_eq_mul_inv]
    exact hf.mul_const ((2 : ℂ)⁻¹)
  have hent : ∀ a b : Fin 3, Differentiable ℂ (fun W : Fin 6 → ℂ => gramMatrixOfInv4 W a b) := by
    intro a b
    rcases p51_fin3_cases a with rfl | rfl | rfl <;>
      rcases p51_fin3_cases b with rfl | rfl | rfl
    · exact dW 0
    · exact ddiv2 (dsub (dsub (dW 3) (dW 0)) (dW 1))
    · exact ddiv2 (dadd (dsub (dsub (dW 5) (dW 3)) (dW 4)) (dW 1))
    · exact ddiv2 (dsub (dsub (dW 3) (dW 0)) (dW 1))
    · exact dW 1
    · exact ddiv2 (dsub (dsub (dW 4) (dW 1)) (dW 2))
    · exact ddiv2 (dadd (dsub (dsub (dW 5) (dW 3)) (dW 4)) (dW 1))
    · exact ddiv2 (dsub (dsub (dW 4) (dW 1)) (dW 2))
    · exact dW 2
  have t1 := ((hent 0 0).mul (hent 1 1)).mul (hent 2 2)
  have t2 := ((hent 0 1).mul (hent 1 2)).mul (hent 2 0)
  have t3 := ((hent 0 2).mul (hent 1 0)).mul (hent 2 1)
  have t4 := ((hent 0 2).mul (hent 1 1)).mul (hent 2 0)
  have t5 := ((hent 0 0).mul (hent 1 2)).mul (hent 2 1)
  have t6 := ((hent 0 1).mul (hent 1 0)).mul (hent 2 2)
  exact ((((t1.add t2).add t3).sub t4).sub t5).sub t6

private lemma p51_exists_sq_eq_complex (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  by_cases hw : w ∈ nonnegRealRay
  · refine ⟨(Real.sqrt w.re : ℂ), ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt hw.2]
    exact Complex.ext rfl hw.1.symm
  · obtain ⟨α, _, hα⟩ := exists_sq_eq_of_notMem_nonnegRealRay hw
    exact ⟨α, hα⟩

private def p51_vecFromU (u : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![u 0, Complex.I * u 1, Complex.I * u 2, Complex.I * u 3]

private lemma p51_complexMinkowskiBilin_vecFromU (u v : Fin 4 → ℂ) :
    complexMinkowskiBilin (p51_vecFromU u) (p51_vecFromU v) =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [p51_complexMinkowskiBilin_explicit]
  dsimp [p51_vecFromU]
  have h1 : (Complex.I * u 1) * (Complex.I * v 1) = -(u 1 * v 1) := by
    calc (Complex.I * u 1) * (Complex.I * v 1) = Complex.I ^ 2 * (u 1 * v 1) := by ring
      _ = -(u 1 * v 1) := by rw [Complex.I_sq]; ring
  have h2 : (Complex.I * u 2) * (Complex.I * v 2) = -(u 2 * v 2) := by
    calc (Complex.I * u 2) * (Complex.I * v 2) = Complex.I ^ 2 * (u 2 * v 2) := by ring
      _ = -(u 2 * v 2) := by rw [Complex.I_sq]; ring
  have h3 : (Complex.I * u 3) * (Complex.I * v 3) = -(u 3 * v 3) := by
    calc (Complex.I * u 3) * (Complex.I * v 3) = Complex.I ^ 2 * (u 3 * v 3) := by ring
      _ = -(u 3 * v 3) := by rw [Complex.I_sq]; ring
  rw [h1, h2, h3]
  ring

private lemma p51_exists_gram_realization (g00 g11 g22 g01 g12 g02 : ℂ) :
    ∃ a₁ b₁ a₂ b₂ : ℂ,
      let u₀ : Fin 4 → ℂ := ![(g00 + 1) / 2, Complex.I * (g00 - 1) / 2, 0, 0]
      let u₁ : Fin 4 → ℂ := ![g01, Complex.I * g01, a₁, b₁]
      let u₂ : Fin 4 → ℂ := ![g02, Complex.I * g02, a₂, b₂]
      u₀ 0 * u₀ 0 + u₀ 1 * u₀ 1 + u₀ 2 * u₀ 2 + u₀ 3 * u₀ 3 = g00 ∧
      u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1 + u₀ 2 * u₁ 2 + u₀ 3 * u₁ 3 = g01 ∧
      u₀ 0 * u₂ 0 + u₀ 1 * u₂ 1 + u₀ 2 * u₂ 2 + u₀ 3 * u₂ 3 = g02 ∧
      u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1 + u₁ 2 * u₁ 2 + u₁ 3 * u₁ 3 = g11 ∧
      u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2 + u₁ 3 * u₂ 3 = g12 ∧
      u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 + u₂ 2 * u₂ 2 + u₂ 3 * u₂ 3 = g22 := by
  have h00_id : ((g00 + 1) / 2) * ((g00 + 1) / 2) +
      (Complex.I * (g00 - 1) / 2) * (Complex.I * (g00 - 1) / 2) = g00 := by
    calc ((g00 + 1) / 2) * ((g00 + 1) / 2) +
          (Complex.I * (g00 - 1) / 2) * (Complex.I * (g00 - 1) / 2)
        = ((g00 + 1) ^ 2 + Complex.I ^ 2 * (g00 - 1) ^ 2) / 4 := by ring
      _ = g00 := by rw [Complex.I_sq]; ring
  have h0_dot : ∀ x : ℂ, ((g00 + 1) / 2) * x + (Complex.I * (g00 - 1) / 2) * (Complex.I * x) = x :=
    fun x => by
      calc ((g00 + 1) / 2) * x + (Complex.I * (g00 - 1) / 2) * (Complex.I * x)
          = ((g00 + 1) * x + Complex.I ^ 2 * (g00 - 1) * x) / 2 := by ring
        _ = x := by rw [Complex.I_sq]; ring
  have h_g0_sq : ∀ x : ℂ, x * x + (Complex.I * x) * (Complex.I * x) = 0 := fun x => by
    calc x * x + (Complex.I * x) * (Complex.I * x) = (1 + Complex.I ^ 2) * x ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have h_g0_pair : ∀ x y : ℂ, x * y + (Complex.I * x) * (Complex.I * y) = 0 := fun x y => by
    calc x * y + (Complex.I * x) * (Complex.I * y) = (1 + Complex.I ^ 2) * (x * y) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  by_cases hg11 : g11 ≠ 0
  · obtain ⟨r, hr⟩ := p51_exists_sq_eq_complex (g12 ^ 2 - g11 * g22)
    let y : ℂ := (g12 + r) / (2 * g11)
    let x : ℂ := (g12 - r) / 2
    let a₁ : ℂ := (g11 + 1) / 2
    let b₁ : ℂ := Complex.I * (g11 - 1) / 2
    let a₂ : ℂ := x + y
    let b₂ : ℂ := Complex.I * (x - y)
    refine ⟨a₁, b₁, a₂, b₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      exact h00_id
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      exact h0_dot g01
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      exact h0_dot g02
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h0sq := h_g0_sq g01
      have hmid : a₁ * a₁ + b₁ * b₁ = g11 := by
        calc a₁ * a₁ + b₁ * b₁
            = ((g11 + 1) ^ 2 + Complex.I ^ 2 * (g11 - 1) ^ 2) / 4 := by dsimp [a₁, b₁]; ring
          _ = g11 := by rw [Complex.I_sq]; ring
      linear_combination h0sq + hmid
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h0pair := h_g0_pair g01 g02
      have hmid : a₁ * a₂ + b₁ * b₂ = g12 := by
        calc a₁ * a₂ + b₁ * b₂
            = ((g11 + 1) * (x + y) + Complex.I ^ 2 * (g11 - 1) * (x - y)) / 2 := by
              dsimp [a₁, b₁, a₂, b₂]; ring
          _ = g11 * y + x := by rw [Complex.I_sq]; ring
          _ = g12 := by dsimp [x, y]; field_simp [hg11]; ring
      linear_combination h0pair + hmid
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h0sq := h_g0_sq g02
      have hmid : a₂ * a₂ + b₂ * b₂ = g22 := by
        calc a₂ * a₂ + b₂ * b₂
            = (x + y) ^ 2 + Complex.I ^ 2 * (x - y) ^ 2 := by dsimp [a₂, b₂]; ring
          _ = 4 * x * y := by rw [Complex.I_sq]; ring
          _ = ((g12 ^ 2 - r ^ 2) / g11) := by dsimp [x, y]; field_simp [hg11]; ring
          _ = g22 := by rw [hr]; field_simp [hg11]; ring
      linear_combination h0sq + hmid
  · have hg11_0 : g11 = 0 := not_not.mp hg11
    by_cases hg12 : g12 ≠ 0
    · let a₁ : ℂ := 1 / 2
      let b₁ : ℂ := -(Complex.I / 2)
      let x : ℂ := g12
      let y : ℂ := g22 / (4 * g12)
      let a₂ : ℂ := x + y
      let b₂ : ℂ := Complex.I * (x - y)
      refine ⟨a₁, b₁, a₂, b₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        exact h00_id
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
        exact h0_dot g01
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
        exact h0_dot g02
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h0sq := h_g0_sq g01
        have hmid : a₁ * a₁ + b₁ * b₁ = 0 := by
          calc a₁ * a₁ + b₁ * b₁ = (1 + Complex.I ^ 2) / 4 := by dsimp [a₁, b₁]; ring
            _ = 0 := by rw [Complex.I_sq]; ring
        rw [hg11_0]
        linear_combination h0sq + hmid
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h0pair := h_g0_pair g01 g02
        have hmid : a₁ * a₂ + b₁ * b₂ = g12 := by
          calc a₁ * a₂ + b₁ * b₂
              = ((x + y) - Complex.I ^ 2 * (x - y)) / 2 := by dsimp [a₁, b₁, a₂, b₂]; ring
            _ = x := by rw [Complex.I_sq]; ring
        linear_combination h0pair + hmid
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h0sq := h_g0_sq g02
        have hmid : a₂ * a₂ + b₂ * b₂ = g22 := by
          calc a₂ * a₂ + b₂ * b₂
              = (x + y) ^ 2 + Complex.I ^ 2 * (x - y) ^ 2 := by dsimp [a₂, b₂]; ring
            _ = 4 * x * y := by rw [Complex.I_sq]; ring
            _ = g22 := by dsimp [x, y]; field_simp [hg12]
        linear_combination h0sq + hmid
    · have hg12_0 : g12 = 0 := not_not.mp hg12
      let a₂ : ℂ := (g22 + 1) / 2
      let b₂ : ℂ := Complex.I * (g22 - 1) / 2
      refine ⟨0, 0, a₂, b₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        exact h00_id
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
        exact h0_dot g01
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
        exact h0_dot g02
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        rw [hg11_0]
        exact h_g0_sq g01
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
        rw [hg12_0]
        exact h_g0_pair g01 g02
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h0sq := h_g0_sq g02
        have hmid : a₂ * a₂ + b₂ * b₂ = g22 := by
          calc a₂ * a₂ + b₂ * b₂
              = ((g22 + 1) ^ 2 + Complex.I ^ 2 * (g22 - 1) ^ 2) / 4 := by dsimp [a₂, b₂]; ring
            _ = g22 := by rw [Complex.I_sq]; ring
        linear_combination h0sq + hmid

theorem exists_preimage_gramMatrixOfInv4 (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : Mᵀ = M) :
    ∃ z : Fin 4 → Fin 4 → ℂ, gramMatrix4 z = M := by
  obtain ⟨a₁, b₁, a₂, b₂, h00, h01, h02, h11, h12, h22⟩ :=
    p51_exists_gram_realization (M 0 0) (M 1 1) (M 2 2) (M 0 1) (M 1 2) (M 0 2)
  let u₀ : Fin 4 → ℂ := ![(M 0 0 + 1) / 2, Complex.I * (M 0 0 - 1) / 2, 0, 0]
  let u₁ : Fin 4 → ℂ := ![M 0 1, Complex.I * M 0 1, a₁, b₁]
  let u₂ : Fin 4 → ℂ := ![M 0 2, Complex.I * M 0 2, a₂, b₂]
  let d₀ := p51_vecFromU u₀
  let d₁ := p51_vecFromU u₁
  let d₂ := p51_vecFromU u₂
  let z : Fin 4 → Fin 4 → ℂ := ![d₀ + d₁ + d₂, d₁ + d₂, d₂, 0]
  have hd0 : z 0 - z 1 = d₀ := by
    ext μ; simp only [z, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hd1 : z 1 - z 2 = d₁ := by
    ext μ; simp only [z, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val]; ring
  have hd2 : z 2 - z 3 = d₂ := by
    ext μ; simp only [z, Pi.sub_apply, Matrix.cons_val, Pi.zero_apply, sub_zero]
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hM 1) 0
    exact h.symm
  have h20 : M 2 0 = M 0 2 := by
    have h := congrFun (congrFun hM 2) 0
    exact h.symm
  have h21 : M 2 1 = M 1 2 := by
    have h := congrFun (congrFun hM 2) 1
    exact h.symm
  refine ⟨z, ?_⟩
  ext a b
  have hd_eq : diffTuple4 z = ![d₀, d₁, d₂] := by
    ext i μ
    rcases p51_fin3_cases i with rfl | rfl | rfl
    · exact congrFun hd0 μ
    · exact congrFun hd1 μ
    · exact congrFun hd2 μ
  change complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) = M a b
  rw [hd_eq]
  rcases p51_fin3_cases a with rfl | rfl | rfl <;>
    rcases p51_fin3_cases b with rfl | rfl | rfl
  · exact (p51_complexMinkowskiBilin_vecFromU u₀ u₀).trans h00
  · exact (p51_complexMinkowskiBilin_vecFromU u₀ u₁).trans h01
  · exact (p51_complexMinkowskiBilin_vecFromU u₀ u₂).trans h02
  · rw [p51_complexMinkowskiBilin_comm, h10]
    exact (p51_complexMinkowskiBilin_vecFromU u₀ u₁).trans h01
  · exact (p51_complexMinkowskiBilin_vecFromU u₁ u₁).trans h11
  · exact (p51_complexMinkowskiBilin_vecFromU u₁ u₂).trans h12
  · rw [p51_complexMinkowskiBilin_comm, h20]
    exact (p51_complexMinkowskiBilin_vecFromU u₀ u₂).trans h02
  · rw [p51_complexMinkowskiBilin_comm, h21]
    exact (p51_complexMinkowskiBilin_vecFromU u₁ u₂).trans h12
  · exact (p51_complexMinkowskiBilin_vecFromU u₂ u₂).trans h22

theorem surjective_invariantMap4 : Function.Surjective invariantMap4 := by
  intro W
  obtain ⟨z, hz⟩ :=
    exists_preimage_gramMatrixOfInv4 (gramMatrixOfInv4 W) (gramMatrixOfInv4_transpose W)
  rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4] at hz
  refine ⟨z, ?_⟩
  have h00 : invariantMap4 z 0 = W 0 := by
    have h := congrFun (congrFun hz 0) 0
    exact h
  have h11 : invariantMap4 z 1 = W 1 := by
    have h := congrFun (congrFun hz 1) 1
    exact h
  have h22 : invariantMap4 z 2 = W 2 := by
    have h := congrFun (congrFun hz 2) 2
    exact h
  have h01 : invariantMap4 z 3 = W 3 := by
    have h := congrFun (congrFun hz 0) 1
    dsimp [gramMatrixOfInv4] at h
    linear_combination 2 * h + h00 + h11
  have h12 : invariantMap4 z 4 = W 4 := by
    have h := congrFun (congrFun hz 1) 2
    dsimp [gramMatrixOfInv4] at h
    linear_combination 2 * h + h11 + h22
  have h02 : invariantMap4 z 5 = W 5 := by
    have h := congrFun (congrFun hz 0) 2
    dsimp [gramMatrixOfInv4] at h
    linear_combination 2 * h + h01 + h12 - h11
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h00
  · exact h11
  · exact h22
  · exact h01
  · exact h12
  · exact h02

def invariantCutDomain4 : Set (Fin 6 → ℂ) :=
  { W | ∀ k : Fin 6, W k ∉ nonnegRealRay }

def invariantExtendedTube4 : Set (Fin 6 → ℂ) :=
  invariantMap4 '' (extended_tube_n 4)

def invariantPermutedTube4 : Set (Fin 6 → ℂ) :=
  invariantMap4 '' (permutedExtendedTube 4)

lemma mem_pairwiseCutDomain_four_iff (z : Fin 4 → Fin 4 → ℂ) :
    z ∈ pairwiseCutDomain 4 ↔ invariantMap4 z ∈ invariantCutDomain4 := by
  constructor
  · intro hz k
    rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz 0 1 (by decide)
    · exact hz 1 2 (by decide)
    · exact hz 2 3 (by decide)
    · exact hz 0 2 (by decide)
    · exact hz 1 3 (by decide)
    · exact hz 0 3 (by decide)
  · intro hz i j hij
    have h01 : complexMinkowskiSq (z 0 - z 1) ∉ nonnegRealRay := hz 0
    have h12 : complexMinkowskiSq (z 1 - z 2) ∉ nonnegRealRay := hz 1
    have h23 : complexMinkowskiSq (z 2 - z 3) ∉ nonnegRealRay := hz 2
    have h02 : complexMinkowskiSq (z 0 - z 2) ∉ nonnegRealRay := hz 3
    have h13 : complexMinkowskiSq (z 1 - z 3) ∉ nonnegRealRay := hz 4
    have h03 : complexMinkowskiSq (z 0 - z 3) ∉ nonnegRealRay := hz 5
    rcases p51_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases p51_fin4_cases j with rfl | rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · exact h01
    · exact h02
    · exact h03
    · rw [← neg_sub (z 0) (z 1), complexMinkowskiSq_neg]; exact h01
    · exact False.elim (hij rfl)
    · exact h12
    · exact h13
    · rw [← neg_sub (z 0) (z 2), complexMinkowskiSq_neg]; exact h02
    · rw [← neg_sub (z 1) (z 2), complexMinkowskiSq_neg]; exact h12
    · exact False.elim (hij rfl)
    · exact h23
    · rw [← neg_sub (z 0) (z 3), complexMinkowskiSq_neg]; exact h03
    · rw [← neg_sub (z 1) (z 3), complexMinkowskiSq_neg]; exact h13
    · rw [← neg_sub (z 2) (z 3), complexMinkowskiSq_neg]; exact h23
    · exact False.elim (hij rfl)

theorem pairwiseCutDomain_four_eq_preimage_invariantCutDomain4 :
    pairwiseCutDomain 4 = invariantMap4 ⁻¹' invariantCutDomain4 := by
  ext z
  exact mem_pairwiseCutDomain_four_iff z

lemma isOpen_invariantCutDomain4 : IsOpen invariantCutDomain4 := by
  have h_eq : invariantCutDomain4 =
      ⋂ k : Fin 6, (fun W : Fin 6 → ℂ => W k) ⁻¹' { w : ℂ | w ∉ nonnegRealRay } := by
    ext W
    simp [invariantCutDomain4]
  rw [h_eq]
  exact isOpen_iInter_of_finite fun k => isOpen_compl_nonnegRealRay.preimage (continuous_apply k)

private lemma p51_isConnected_compl_nonnegRealRay :
    IsConnected { w : ℂ | w ∉ nonnegRealRay } := by
  have h_img :
      { w : ℂ | w ∉ nonnegRealRay } = (fun W : Fin 1 → ℂ => W 0) '' invariantCutDomain2 := by
    ext w
    constructor
    · intro hw
      exact ⟨fun _ => w, hw, rfl⟩
    · rintro ⟨W, hW, rfl⟩
      exact hW
  rw [h_img]
  exact isConnected_invariantCutDomain2.image (fun W : Fin 1 → ℂ => W 0)
    (continuous_apply 0).continuousOn

theorem isConnected_invariantCutDomain4 : IsConnected invariantCutDomain4 := by
  have h_pi : invariantCutDomain4 =
      Set.univ.pi (fun _ : Fin 6 => { w : ℂ | w ∉ nonnegRealRay }) := by
    ext W
    simp [invariantCutDomain4]
  rw [h_pi]
  exact isConnected_univ_pi.mpr fun _ => p51_isConnected_compl_nonnegRealRay

theorem isDomainOfHolomorphyC_invariantCutDomain4 :
    IsDomainOfHolomorphyC invariantCutDomain4 := by
  refine ⟨isOpen_invariantCutDomain4, isConnected_invariantCutDomain4, fun Ω hΩ => ?_⟩
  by_cases h_sub : Ω ⊆ invariantCutDomain4
  · exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · obtain ⟨W₀, hW₀_Ω, hW₀_cut⟩ := Set.not_subset.mp h_sub
    have h_ex : ∃ k : Fin 6, W₀ k ∈ nonnegRealRay := by
      by_contra h_none
      push Not at h_none
      exact hW₀_cut h_none
    obtain ⟨k, hk_ray⟩ := h_ex
    let c : ℝ := (W₀ k).re
    have hc_nn : 0 ≤ c := hk_ray.2
    have hW₀k : W₀ k = (c : ℂ) := Complex.ext rfl hk_ray.1
    let P : (Fin 6 → ℂ) → ℂ := fun W => W k - (c : ℂ)
    have hP_diff : Differentiable ℂ P := (differentiable_apply k).sub (differentiable_const _)
    have hP_zero : P W₀ = 0 := by
      dsimp [P]
      rw [hW₀k, sub_self]
    have hP_ne : ∀ W ∈ invariantCutDomain4, P W ≠ 0 := by
      intro W hW hP0
      have hWeq : W k = (c : ℂ) := sub_eq_zero.mp hP0
      exact hW k ⟨by rw [hWeq, Complex.ofReal_im], by simpa [hWeq] using hc_nn⟩
    exact False.elim (no_differentiableOnC_extension_of_zero isOpen_invariantCutDomain4
      isConnected_invariantCutDomain4.nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1 hP_diff hP_ne
      hW₀_Ω hP_zero hΩ)

lemma invariantExtendedTube4_eq_image_forward_tube :
    invariantExtendedTube4 = invariantMap4 '' (forward_tube_n 4) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
    refine ⟨w, hw, ?_⟩
    rw [← hzw, invariantMap4_lorentz_invariant]
  · exact Set.image_mono (forward_tube_subset_extended_tube_n 4)

lemma isConnected_invariantExtendedTube4 : IsConnected invariantExtendedTube4 :=
  (extended_tube_is_connected 4).image invariantMap4 continuous_invariantMap4.continuousOn

lemma isConnected_invariantPermutedTube4 : IsConnected invariantPermutedTube4 :=
  (isConnected_permutedExtendedTube 4).image invariantMap4 continuous_invariantMap4.continuousOn

lemma invariantExtendedTube4_subset_invariantCutDomain4 :
    invariantExtendedTube4 ⊆ invariantCutDomain4 := by
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_pairwiseCutDomain_four_iff z).mp (extended_tube_subset_pairwiseCutDomain 4 hz)

lemma invariantPermutedTube4_subset_invariantCutDomain4 :
    invariantPermutedTube4 ⊆ invariantCutDomain4 := by
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_pairwiseCutDomain_four_iff z).mp (permutedExtendedTube_subset_pairwiseCutDomain 4 hz)

def pairIdx4 (i j : Fin 4) : Fin 6 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 4
  else 5

lemma pairIdx4_comm (i j : Fin 4) : pairIdx4 i j = pairIdx4 j i := by
  rcases p51_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p51_fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

private lemma p51_invariantMap4_pairIdx4 (z : Fin 4 → Fin 4 → ℂ) {i j : Fin 4} (hij : i ≠ j) :
    invariantMap4 z (pairIdx4 i j) = complexMinkowskiSq (z i - z j) := by
  rcases p51_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p51_fin4_cases j with rfl | rfl | rfl | rfl
  · exact False.elim (hij rfl)
  · exact invariantMap4_apply_zero z
  · exact invariantMap4_apply_three z
  · exact invariantMap4_apply_five z
  · rw [← neg_sub (z 0) (z 1), complexMinkowskiSq_neg]; exact invariantMap4_apply_zero z
  · exact False.elim (hij rfl)
  · exact invariantMap4_apply_one z
  · exact invariantMap4_apply_four z
  · rw [← neg_sub (z 0) (z 2), complexMinkowskiSq_neg]; exact invariantMap4_apply_three z
  · rw [← neg_sub (z 1) (z 2), complexMinkowskiSq_neg]; exact invariantMap4_apply_one z
  · exact False.elim (hij rfl)
  · exact invariantMap4_apply_two z
  · rw [← neg_sub (z 0) (z 3), complexMinkowskiSq_neg]; exact invariantMap4_apply_five z
  · rw [← neg_sub (z 1) (z 3), complexMinkowskiSq_neg]; exact invariantMap4_apply_four z
  · rw [← neg_sub (z 2) (z 3), complexMinkowskiSq_neg]; exact invariantMap4_apply_two z
  · exact False.elim (hij rfl)

def permPairIdx4 (π : Equiv.Perm (Fin 4)) : Fin 6 → Fin 6
  | 0 => pairIdx4 (π 0) (π 1)
  | 1 => pairIdx4 (π 1) (π 2)
  | 2 => pairIdx4 (π 2) (π 3)
  | 3 => pairIdx4 (π 0) (π 2)
  | 4 => pairIdx4 (π 1) (π 3)
  | 5 => pairIdx4 (π 0) (π 3)

lemma pairIdx4_permPairIdx4 (π : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    permPairIdx4 π (pairIdx4 i j) = pairIdx4 (π i) (π j) := by
  rcases p51_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p51_fin4_cases j with rfl | rfl | rfl | rfl
  · exact False.elim (hij rfl)
  · rfl
  · rfl
  · rfl
  · exact pairIdx4_comm (π 0) (π 1)
  · exact False.elim (hij rfl)
  · rfl
  · rfl
  · exact pairIdx4_comm (π 0) (π 2)
  · exact pairIdx4_comm (π 1) (π 2)
  · exact False.elim (hij rfl)
  · rfl
  · exact pairIdx4_comm (π 0) (π 3)
  · exact pairIdx4_comm (π 1) (π 3)
  · exact pairIdx4_comm (π 2) (π 3)
  · exact False.elim (hij rfl)

def permInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun k => W (permPairIdx4 π k)

lemma continuous_permInv4 (π : Equiv.Perm (Fin 4)) : Continuous (permInv4 π) :=
  continuous_pi fun k => continuous_apply (permPairIdx4 π k)

lemma differentiable_permInv4 (π : Equiv.Perm (Fin 4)) : Differentiable ℂ (permInv4 π) :=
  differentiable_pi.mpr fun k => differentiable_apply (permPairIdx4 π k)

lemma invariantMap4_perm (π : Equiv.Perm (Fin 4)) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (z ∘ π) = permInv4 π (invariantMap4 z) := by
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (p51_invariantMap4_pairIdx4 z (π.injective.ne (by decide))).symm
  · exact (p51_invariantMap4_pairIdx4 z (π.injective.ne (by decide))).symm
  · exact (p51_invariantMap4_pairIdx4 z (π.injective.ne (by decide))).symm
  · exact (p51_invariantMap4_pairIdx4 z (π.injective.ne (by decide))).symm
  · exact (p51_invariantMap4_pairIdx4 z (π.injective.ne (by decide))).symm
  · exact (p51_invariantMap4_pairIdx4 z (π.injective.ne (by decide))).symm

lemma permInv4_one (W : Fin 6 → ℂ) : permInv4 1 W = W := by
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma permInv4_mul (π σ : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    permInv4 (π * σ) W = permInv4 σ (permInv4 π W) := by
  ext k
  change W (permPairIdx4 (π * σ) k) = W (permPairIdx4 π (permPairIdx4 σ k))
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg W (pairIdx4_permPairIdx4 π (σ.injective.ne (by decide))).symm
  · exact congrArg W (pairIdx4_permPairIdx4 π (σ.injective.ne (by decide))).symm
  · exact congrArg W (pairIdx4_permPairIdx4 π (σ.injective.ne (by decide))).symm
  · exact congrArg W (pairIdx4_permPairIdx4 π (σ.injective.ne (by decide))).symm
  · exact congrArg W (pairIdx4_permPairIdx4 π (σ.injective.ne (by decide))).symm
  · exact congrArg W (pairIdx4_permPairIdx4 π (σ.injective.ne (by decide))).symm

lemma permInv4_inv_cancel (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    permInv4 π⁻¹ (permInv4 π W) = W := by
  rw [← permInv4_mul, mul_inv_cancel, permInv4_one]

lemma permInv4_cancel_inv (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    permInv4 π (permInv4 π⁻¹ W) = W := by
  rw [← permInv4_mul, inv_mul_cancel, permInv4_one]

lemma invariantPermutedTube4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantPermutedTube4) :
    permInv4 π W ∈ invariantPermutedTube4 := by
  rcases hW with ⟨z, hz, rfl⟩
  rw [← invariantMap4_perm]
  exact ⟨z ∘ π, permutedExtendedTube_perm_invariant 4 π hz, rfl⟩

theorem invariantPermutedTube4_eq_union_perm :
    invariantPermutedTube4 = ⋃ π : Equiv.Perm (Fin 4), permInv4 π ⁻¹' invariantExtendedTube4 := by
  ext W
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
    refine Set.mem_iUnion.mpr ⟨π, ?_⟩
    rw [Set.mem_preimage, ← invariantMap4_perm]
    exact ⟨z ∘ π, hzπ, rfl⟩
  · intro hW
    rcases Set.mem_iUnion.mp hW with ⟨π, ⟨w, hw, hw_eq⟩⟩
    refine ⟨w ∘ (π⁻¹ : Equiv.Perm (Fin 4)), Set.mem_iUnion.mpr ⟨π, ?_⟩, ?_⟩
    · have h_comp : (w ∘ (π⁻¹ : Equiv.Perm (Fin 4))) ∘ π = w := by
        ext i μ
        change w (π.symm (π i)) μ = w i μ
        simp
      change (w ∘ (π⁻¹ : Equiv.Perm (Fin 4))) ∘ π ∈ extended_tube_n 4
      rwa [h_comp]
    · rw [invariantMap4_perm, hw_eq, permInv4_inv_cancel]

lemma permInv4_rev_preimage_invariantExtendedTube4 :
    permInv4 (Equiv.swap 0 3 * Equiv.swap 1 2) ⁻¹' invariantExtendedTube4 =
      invariantExtendedTube4 := by
  let rev : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hrev_sq : rev * rev = 1 := by
    apply Equiv.ext
    intro x
    fin_cases x <;> rfl
  have h_sub : ∀ {U : Fin 6 → ℂ},
      U ∈ invariantExtendedTube4 → permInv4 rev U ∈ invariantExtendedTube4 := by
    rintro U ⟨z, hz, rfl⟩
    rw [← invariantMap4_perm]
    exact ⟨z ∘ rev, (extended_tube_four_revPerm_iff z).mpr hz, rfl⟩
  ext W
  constructor
  · intro hW
    have h2 := h_sub hW
    rwa [← permInv4_mul, hrev_sq, permInv4_one] at h2
  · intro hW
    exact h_sub hW

def invariantExtendedTubeBranch4 (k : Fin 12) : Set (Fin 6 → ℂ) :=
  permInv4 (permChainFour k) ⁻¹' invariantExtendedTube4

theorem invariantPermutedTube4_eq_union_twelve_branches :
    invariantPermutedTube4 = ⋃ k : Fin 12, invariantExtendedTubeBranch4 k := by
  rw [invariantPermutedTube4_eq_union_perm]
  ext W
  simp only [Set.mem_iUnion, Set.mem_preimage, invariantExtendedTubeBranch4]
  constructor
  · rintro ⟨π, hWπ⟩
    rcases perm_fin4_eq_chain π with ⟨k, rfl | rfl⟩
    · exact ⟨k, hWπ⟩
    · refine ⟨k, ?_⟩
      rw [permInv4_mul] at hWπ
      have hpre := permInv4_rev_preimage_invariantExtendedTube4
      have h_mem : permInv4 (permChainFour k) W ∈
          permInv4 (Equiv.swap 0 3 * Equiv.swap 1 2) ⁻¹' invariantExtendedTube4 := hWπ
      rwa [hpre] at h_mem
  · rintro ⟨k, hWk⟩
    exact ⟨permChainFour k, hWk⟩

def tripleProj4 (ψ : Fin 3 → Fin 4) (W : Fin 6 → ℂ) : Fin 3 → ℂ :=
  ![W (pairIdx4 (ψ 0) (ψ 1)), W (pairIdx4 (ψ 1) (ψ 2)), W (pairIdx4 (ψ 0) (ψ 2))]

lemma continuous_tripleProj4 (ψ : Fin 3 → Fin 4) : Continuous (tripleProj4 ψ) := by
  refine continuous_pi fun k => ?_
  rcases p51_fin3_cases k with rfl | rfl | rfl
  · exact continuous_apply _
  · exact continuous_apply _
  · exact continuous_apply _

lemma tripleProj4_invariantMap4 {ψ : Fin 3 → Fin 4} (hψ : Function.Injective ψ)
    (z : Fin 4 → Fin 4 → ℂ) :
    tripleProj4 ψ (invariantMap4 z) = invariantMap3 (z ∘ ψ) := by
  ext k
  rcases p51_fin3_cases k with rfl | rfl | rfl
  · exact p51_invariantMap4_pairIdx4 z (hψ.ne (by decide))
  · exact p51_invariantMap4_pairIdx4 z (hψ.ne (by decide))
  · exact p51_invariantMap4_pairIdx4 z (hψ.ne (by decide))

def subtupleInv4 (m : Fin 4) (W : Fin 6 → ℂ) : Fin 3 → ℂ :=
  match m with
  | 0 => ![W 1, W 2, W 4]
  | 1 => ![W 2, W 5, W 3]
  | 2 => ![W 5, W 0, W 4]
  | 3 => ![W 0, W 1, W 3]

lemma cycTriple4_injective (m : Fin 4) : Function.Injective (cycTriple4 m) := by
  intro i j hij
  fin_cases m <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction

lemma subtupleInv4_eq_tripleProj4 (m : Fin 4) (W : Fin 6 → ℂ) :
    subtupleInv4 m W = tripleProj4 (cycTriple4 m) W := by
  fin_cases m <;>
  · ext k
    rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl

lemma invariantMap3_cycTriple4 (m : Fin 4) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap3 (z ∘ cycTriple4 m) = subtupleInv4 m (invariantMap4 z) := by
  rw [subtupleInv4_eq_tripleProj4, tripleProj4_invariantMap4 (cycTriple4_injective m)]

lemma continuous_subtupleInv4 (m : Fin 4) : Continuous (subtupleInv4 m) := by
  have h_eq : subtupleInv4 m = tripleProj4 (cycTriple4 m) :=
    funext (subtupleInv4_eq_tripleProj4 m)
  rw [h_eq]
  exact continuous_tripleProj4 (cycTriple4 m)

def threeSubtupleInv4 : Set (Fin 6 → ℂ) :=
  { W | ∀ m : Fin 4, subtupleInv4 m W ∈ invariantPermutedTube3 }

lemma isOpen_threeSubtupleInv4 : IsOpen threeSubtupleInv4 := by
  have h_eq : threeSubtupleInv4 =
      ⋂ m : Fin 4, subtupleInv4 m ⁻¹' invariantPermutedTube3 := by
    ext W
    simp [threeSubtupleInv4]
  rw [h_eq]
  exact isOpen_iInter_of_finite fun m =>
    isOpen_invariantPermutedTube3.preimage (continuous_subtupleInv4 m)

private lemma p51_fin3_inj_eq_cycTriple4_perm {ψ : Fin 3 → Fin 4} (hψ : Function.Injective ψ) :
    ∃ (m : Fin 4) (σ : Equiv.Perm (Fin 3)), ψ = cycTriple4 m ∘ σ := by
  have h_exists_m : ∃ m : Fin 4, ∀ k : Fin 3, ψ k ≠ m := by
    by_contra h_all
    push Not at h_all
    let f : Fin 4 → Fin 3 := fun m => Classical.choose (h_all m)
    have hf : Function.Injective f := fun m₁ m₂ heq => by
      have h1 : ψ (f m₁) = m₁ := Classical.choose_spec (h_all m₁)
      have h2 : ψ (f m₂) = m₂ := Classical.choose_spec (h_all m₂)
      rw [← h1, ← h2, heq]
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  obtain ⟨m, hm⟩ := h_exists_m
  let S := { x : Fin 4 // x ≠ m }
  have hcardS : Fintype.card S = 3 := by
    fin_cases m <;> decide
  let g : Fin 3 → S := fun k => ⟨ψ k, hm k⟩
  have hg_inj : Function.Injective g := fun i j hij =>
    hψ (congrArg Subtype.val hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [hcardS]; rfl⟩
  have hc_ne : ∀ k : Fin 3, cycTriple4 m k ≠ m := by
    intro k
    fin_cases m <;> fin_cases k <;> decide
  let c : Fin 3 → S := fun k => ⟨cycTriple4 m k, hc_ne k⟩
  have hc_inj : Function.Injective c := fun i j hij =>
    cycTriple4_injective m (congrArg Subtype.val hij)
  have hc_bij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc_inj, by rw [hcardS]; rfl⟩
  let eg : Fin 3 ≃ S := Equiv.ofBijective g hg_bij
  let ec : Fin 3 ≃ S := Equiv.ofBijective c hc_bij
  let σ : Equiv.Perm (Fin 3) := eg.trans ec.symm
  refine ⟨m, σ, ?_⟩
  funext k
  have h_eq : c (σ k) = g k := by
    change ec (ec.symm (eg k)) = eg k
    exact ec.apply_symm_apply (eg k)
  exact (congrArg Subtype.val h_eq).symm

theorem threeSubtupleTube4_eq_preimage_threeSubtupleInv4 :
    threeSubtupleTube4 = invariantMap4 ⁻¹' threeSubtupleInv4 := by
  ext z
  constructor
  · intro hz m
    rw [← invariantMap3_cycTriple4 m z, ← mem_permutedExtendedTube_three_iff_invariantMap3]
    exact hz (cycTriple4 m) (cycTriple4_injective m)
  · intro hz ψ hψ
    obtain ⟨m, σ, rfl⟩ := p51_fin3_inj_eq_cycTriple4_perm hψ
    have h_comp : z ∘ (cycTriple4 m ∘ σ) = (z ∘ cycTriple4 m) ∘ σ := rfl
    rw [h_comp]
    apply permutedExtendedTube_perm_invariant 3 σ
    rw [mem_permutedExtendedTube_three_iff_invariantMap3, invariantMap3_cycTriple4 m z]
    exact hz m

theorem invariantPermutedTube4_subset_threeSubtupleInv4 :
    invariantPermutedTube4 ⊆ threeSubtupleInv4 := by
  rintro _ ⟨z, hz, rfl⟩ m
  rw [← invariantMap3_cycTriple4 m z, ← mem_permutedExtendedTube_three_iff_invariantMap3]
  exact permutedExtendedTube_comp_injective (cycTriple4_injective m) hz

theorem threeSubtupleInv4_subset_invariantCutDomain4 :
    threeSubtupleInv4 ⊆ invariantCutDomain4 := by
  intro W hW k
  have h3 := invariantPermutedTube3_subset_invariantCutDomain3 (hW 3)
  have h0 := invariantPermutedTube3_subset_invariantCutDomain3 (hW 0)
  have h1 := invariantPermutedTube3_subset_invariantCutDomain3 (hW 1)
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3 0
  · exact h3 1
  · exact h0 1
  · exact h3 2
  · exact h0 2
  · exact h1 1

def invCrossRatioU (W : Fin 6 → ℂ) : ℂ :=
  (W 0 * W 2) / (W 3 * W 4)

def invCrossRatioV (W : Fin 6 → ℂ) : ℂ :=
  (W 5 * W 1) / (W 3 * W 4)

lemma conformalCrossRatioU_eq_invCrossRatioU (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioU z = invCrossRatioU (invariantMap4 z) := rfl

lemma conformalCrossRatioV_eq_invCrossRatioV (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioV z = invCrossRatioV (invariantMap4 z) := rfl

private lemma p51_inv_coord_ne_zero {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) (k : Fin 6) :
    W k ≠ 0 := by
  intro h0
  exact hW k ⟨by rw [h0, Complex.zero_im], by rw [h0, Complex.zero_re]⟩

lemma invCrossRatioU_ne_zero {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) :
    invCrossRatioU W ≠ 0 := by
  dsimp [invCrossRatioU]
  exact div_ne_zero
    (mul_ne_zero (p51_inv_coord_ne_zero hW 0) (p51_inv_coord_ne_zero hW 2))
    (mul_ne_zero (p51_inv_coord_ne_zero hW 3) (p51_inv_coord_ne_zero hW 4))

lemma invCrossRatioV_ne_zero {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) :
    invCrossRatioV W ≠ 0 := by
  dsimp [invCrossRatioV]
  exact div_ne_zero
    (mul_ne_zero (p51_inv_coord_ne_zero hW 5) (p51_inv_coord_ne_zero hW 1))
    (mul_ne_zero (p51_inv_coord_ne_zero hW 3) (p51_inv_coord_ne_zero hW 4))

lemma analyticOnNhd_invCrossRatioU :
    AnalyticOnNhd ℂ invCrossRatioU invariantCutDomain4 := by
  intro W hW
  have hproj : ∀ k : Fin 6, AnalyticAt ℂ (fun X : Fin 6 → ℂ => X k) W := fun k =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).analyticAt W
  have hnum : AnalyticAt ℂ (fun X : Fin 6 → ℂ => X 0 * X 2) W := (hproj 0).mul (hproj 2)
  have hden : AnalyticAt ℂ (fun X : Fin 6 → ℂ => X 3 * X 4) W := (hproj 3).mul (hproj 4)
  have hne : W 3 * W 4 ≠ 0 :=
    mul_ne_zero (p51_inv_coord_ne_zero hW 3) (p51_inv_coord_ne_zero hW 4)
  exact hnum.div hden hne

lemma analyticOnNhd_invCrossRatioV :
    AnalyticOnNhd ℂ invCrossRatioV invariantCutDomain4 := by
  intro W hW
  have hproj : ∀ k : Fin 6, AnalyticAt ℂ (fun X : Fin 6 → ℂ => X k) W := fun k =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).analyticAt W
  have hnum : AnalyticAt ℂ (fun X : Fin 6 → ℂ => X 5 * X 1) W := (hproj 5).mul (hproj 1)
  have hden : AnalyticAt ℂ (fun X : Fin 6 → ℂ => X 3 * X 4) W := (hproj 3).mul (hproj 4)
  have hne : W 3 * W 4 ≠ 0 :=
    mul_ne_zero (p51_inv_coord_ne_zero hW 3) (p51_inv_coord_ne_zero hW 4)
  exact hnum.div hden hne

theorem invCrossRatios_kleinFour_invariant (W : Fin 6 → ℂ) :
    (invCrossRatioU (permInv4 (Equiv.swap 0 1 * Equiv.swap 2 3) W) = invCrossRatioU W ∧
      invCrossRatioV (permInv4 (Equiv.swap 0 1 * Equiv.swap 2 3) W) = invCrossRatioV W) ∧
    (invCrossRatioU (permInv4 (Equiv.swap 0 2 * Equiv.swap 1 3) W) = invCrossRatioU W ∧
      invCrossRatioV (permInv4 (Equiv.swap 0 2 * Equiv.swap 1 3) W) = invCrossRatioV W) ∧
    (invCrossRatioU (permInv4 (Equiv.swap 0 3 * Equiv.swap 1 2) W) = invCrossRatioU W ∧
      invCrossRatioV (permInv4 (Equiv.swap 0 3 * Equiv.swap 1 2) W) = invCrossRatioV W) := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let τ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have h10 : permPairIdx4 τ₁ 0 = 0 := by decide
  have h11 : permPairIdx4 τ₁ 1 = 5 := by decide
  have h12 : permPairIdx4 τ₁ 2 = 2 := by decide
  have h13 : permPairIdx4 τ₁ 3 = 4 := by decide
  have h14 : permPairIdx4 τ₁ 4 = 3 := by decide
  have h15 : permPairIdx4 τ₁ 5 = 1 := by decide
  have h20 : permPairIdx4 τ₂ 0 = 2 := by decide
  have h21 : permPairIdx4 τ₂ 1 = 5 := by decide
  have h22 : permPairIdx4 τ₂ 2 = 0 := by decide
  have h23 : permPairIdx4 τ₂ 3 = 3 := by decide
  have h24 : permPairIdx4 τ₂ 4 = 4 := by decide
  have h25 : permPairIdx4 τ₂ 5 = 1 := by decide
  have h30 : permPairIdx4 τ₃ 0 = 2 := by decide
  have h31 : permPairIdx4 τ₃ 1 = 1 := by decide
  have h32 : permPairIdx4 τ₃ 2 = 0 := by decide
  have h33 : permPairIdx4 τ₃ 3 = 4 := by decide
  have h34 : permPairIdx4 τ₃ 4 = 3 := by decide
  have h35 : permPairIdx4 τ₃ 5 = 5 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change invCrossRatioU (permInv4 τ₁ W) = invCrossRatioU W
    dsimp [invCrossRatioU, permInv4]
    rw [h10, h12, h13, h14]; ring
  · change invCrossRatioV (permInv4 τ₁ W) = invCrossRatioV W
    dsimp [invCrossRatioV, permInv4]
    rw [h15, h11, h13, h14]; ring
  · change invCrossRatioU (permInv4 τ₂ W) = invCrossRatioU W
    dsimp [invCrossRatioU, permInv4]
    rw [h20, h22, h23, h24]; ring
  · change invCrossRatioV (permInv4 τ₂ W) = invCrossRatioV W
    dsimp [invCrossRatioV, permInv4]
    rw [h25, h21, h23, h24]; ring
  · change invCrossRatioU (permInv4 τ₃ W) = invCrossRatioU W
    dsimp [invCrossRatioU, permInv4]
    rw [h30, h32, h33, h34]; ring
  · change invCrossRatioV (permInv4 τ₃ W) = invCrossRatioV W
    dsimp [invCrossRatioV, permInv4]
    rw [h35, h31, h33, h34]; ring

theorem invCrossRatios_swap13 (W : Fin 6 → ℂ) :
    invCrossRatioU (permInv4 (Equiv.swap 1 3) W) = invCrossRatioV W ∧
      invCrossRatioV (permInv4 (Equiv.swap 1 3) W) = invCrossRatioU W := by
  have h0 : permPairIdx4 (Equiv.swap 1 3) 0 = 5 := by decide
  have h1 : permPairIdx4 (Equiv.swap 1 3) 1 = 2 := by decide
  have h2 : permPairIdx4 (Equiv.swap 1 3) 2 = 1 := by decide
  have h3 : permPairIdx4 (Equiv.swap 1 3) 3 = 3 := by decide
  have h4 : permPairIdx4 (Equiv.swap 1 3) 4 = 4 := by decide
  have h5 : permPairIdx4 (Equiv.swap 1 3) 5 = 0 := by decide
  dsimp [invCrossRatioU, invCrossRatioV, permInv4]
  constructor
  · rw [h0, h2, h3, h4]
  · rw [h5, h1, h3, h4]

theorem invCrossRatios_swap01 {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) :
    invCrossRatioU (permInv4 (Equiv.swap 0 1) W) = invCrossRatioU W / invCrossRatioV W ∧
      invCrossRatioV (permInv4 (Equiv.swap 0 1) W) = (invCrossRatioV W)⁻¹ := by
  have h0 := p51_inv_coord_ne_zero hW 0
  have h1 := p51_inv_coord_ne_zero hW 1
  have h2 := p51_inv_coord_ne_zero hW 2
  have h3 := p51_inv_coord_ne_zero hW 3
  have h4 := p51_inv_coord_ne_zero hW 4
  have h5 := p51_inv_coord_ne_zero hW 5
  have p0 : permPairIdx4 (Equiv.swap 0 1) 0 = 0 := by decide
  have p1 : permPairIdx4 (Equiv.swap 0 1) 1 = 3 := by decide
  have p2 : permPairIdx4 (Equiv.swap 0 1) 2 = 2 := by decide
  have p3 : permPairIdx4 (Equiv.swap 0 1) 3 = 1 := by decide
  have p4 : permPairIdx4 (Equiv.swap 0 1) 4 = 5 := by decide
  have p5 : permPairIdx4 (Equiv.swap 0 1) 5 = 4 := by decide
  dsimp [invCrossRatioU, invCrossRatioV, permInv4]
  constructor
  · rw [p0, p2, p3, p4]; field_simp [h0, h1, h2, h3, h4, h5]
  · rw [p5, p1, p3, p4]; field_simp [h0, h1, h2, h3, h4, h5]

theorem invCrossRatios_swap12 {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) :
    invCrossRatioU (permInv4 (Equiv.swap 1 2) W) = (invCrossRatioU W)⁻¹ ∧
      invCrossRatioV (permInv4 (Equiv.swap 1 2) W) = invCrossRatioV W / invCrossRatioU W := by
  have h0 := p51_inv_coord_ne_zero hW 0
  have h1 := p51_inv_coord_ne_zero hW 1
  have h2 := p51_inv_coord_ne_zero hW 2
  have h3 := p51_inv_coord_ne_zero hW 3
  have h4 := p51_inv_coord_ne_zero hW 4
  have h5 := p51_inv_coord_ne_zero hW 5
  have p0 : permPairIdx4 (Equiv.swap 1 2) 0 = 3 := by decide
  have p1 : permPairIdx4 (Equiv.swap 1 2) 1 = 1 := by decide
  have p2 : permPairIdx4 (Equiv.swap 1 2) 2 = 4 := by decide
  have p3 : permPairIdx4 (Equiv.swap 1 2) 3 = 0 := by decide
  have p4 : permPairIdx4 (Equiv.swap 1 2) 4 = 2 := by decide
  have p5 : permPairIdx4 (Equiv.swap 1 2) 5 = 5 := by decide
  dsimp [invCrossRatioU, invCrossRatioV, permInv4]
  constructor
  · rw [p0, p2, p3, p4]; field_simp [h0, h1, h2, h3, h4, h5]
  · rw [p5, p1, p3, p4]; field_simp [h0, h1, h2, h3, h4, h5]

def zDiamond4Inv : Fin 6 → ℂ :=
  invariantMap4 zDiamond4

lemma zDiamond4Inv_eq :
    zDiamond4Inv = ![-6 + 8 * Complex.I, -6 + 8 * Complex.I, -6 + 8 * Complex.I,
      -12 + 16 * Complex.I, -12 + 16 * Complex.I, -6 + 8 * Complex.I] := by
  ext k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp [zDiamond4Inv, invariantMap4, zDiamond4]
    rw [complexMinkowskiSq_explicit]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
    rw [Complex.I_sq]
    ring

lemma zDiamond4Inv_mem_threeSubtupleInv4 : zDiamond4Inv ∈ threeSubtupleInv4 := by
  intro m
  rw [zDiamond4Inv, ← invariantMap3_cycTriple4 m zDiamond4,
    ← mem_permutedExtendedTube_three_iff_invariantMap3]
  exact phase3_1_fourPoint_structure_and_obstruction_summary.2.2.2.2.1 (cycTriple4 m)
    (cycTriple4_injective m)

def kwObstructedInv3 : Set (Fin 3 → ℂ) :=
  { W |
    let S := W 0 + W 1 - W 2
    let P := W 0 * W 1
    0 < (W 0).im ∧ 0 < (W 1).im ∧ 0 < S.im ∧ P.im < 0 ∧
      P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 < 0 }

lemma isOpen_kwObstructedInv3 : IsOpen kwObstructedInv3 := by
  let W0f : (Fin 3 → ℂ) → ℂ := fun W => W 0
  let W1f : (Fin 3 → ℂ) → ℂ := fun W => W 1
  let W2f : (Fin 3 → ℂ) → ℂ := fun W => W 2
  let Sf : (Fin 3 → ℂ) → ℂ := fun W => W0f W + W1f W - W2f W
  let Pf : (Fin 3 → ℂ) → ℂ := fun W => W0f W * W1f W
  have hW0 : Continuous W0f := continuous_apply 0
  have hW1 : Continuous W1f := continuous_apply 1
  have hW2 : Continuous W2f := continuous_apply 2
  have hS : Continuous Sf := (hW0.add hW1).sub hW2
  have hP : Continuous Pf := hW0.mul hW1
  have h1 : IsOpen { W : Fin 3 → ℂ | 0 < (W0f W).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW0)
  have h2 : IsOpen { W : Fin 3 → ℂ | 0 < (W1f W).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW1)
  have h3 : IsOpen { W : Fin 3 → ℂ | 0 < (Sf W).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hS)
  have h4 : IsOpen { W : Fin 3 → ℂ | (Pf W).im < 0 } :=
    isOpen_lt (Complex.continuous_im.comp hP) continuous_const
  have h5 : IsOpen { W : Fin 3 → ℂ |
      (Pf W).im ^ 2 - (Sf W).re * (Sf W).im * (Pf W).im +
        (Pf W).re * (Sf W).im ^ 2 < 0 } := by
    have hc : Continuous (fun W : Fin 3 → ℂ =>
        (Pf W).im ^ 2 - (Sf W).re * (Sf W).im * (Pf W).im +
          (Pf W).re * (Sf W).im ^ 2) :=
      ((((Complex.continuous_im.comp hP).pow 2).sub
        (((Complex.continuous_re.comp hS).mul (Complex.continuous_im.comp hS)).mul
          (Complex.continuous_im.comp hP))).add
        ((Complex.continuous_re.comp hP).mul ((Complex.continuous_im.comp hS).pow 2)))
    exact isOpen_lt hc continuous_const
  have h_eq : kwObstructedInv3 =
      { W : Fin 3 → ℂ | 0 < (W0f W).im } ∩
      ({ W : Fin 3 → ℂ | 0 < (W1f W).im } ∩
      ({ W : Fin 3 → ℂ | 0 < (Sf W).im } ∩
      ({ W : Fin 3 → ℂ | (Pf W).im < 0 } ∩
      { W : Fin 3 → ℂ |
        (Pf W).im ^ 2 - (Sf W).re * (Sf W).im * (Pf W).im +
          (Pf W).re * (Sf W).im ^ 2 < 0 }))) := by
    ext W
    simp [kwObstructedInv3, W0f, W1f, W2f, Sf, Pf]
  rw [h_eq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem zDiamond4Inv_notMem_closure_invariantPermutedTube4 :
    zDiamond4Inv ∉ closure invariantPermutedTube4 := by
  let ϕ : Equiv.Perm (Fin 4) → Fin 3 → Fin 4 := fun π =>
    let pa : Fin 4 := π.symm (π 0 + 1)
    let pc : Fin 4 := π.symm (π 0 + 3)
    if pa < pc then ![0, pa, pc] else ![0, pc, pa]
  have h1 : ∀ a : Fin 4, a + 1 ≠ a := by decide
  have h3 : ∀ a : Fin 4, a + 3 ≠ a := by decide
  have h13 : ∀ a : Fin 4, a + 1 ≠ a + 3 := by decide
  have hϕ_strict : ∀ π : Equiv.Perm (Fin 4), StrictMono (ϕ π) := by
    intro π
    let pa : Fin 4 := π.symm (π 0 + 1)
    let pc : Fin 4 := π.symm (π 0 + 3)
    have hpa0 : pa ≠ 0 := fun h => h1 (π 0) ((π.apply_symm_apply _).symm.trans (congrArg π h))
    have hpc0 : pc ≠ 0 := fun h => h3 (π 0) ((π.apply_symm_apply _).symm.trans (congrArg π h))
    have hpac : pa ≠ pc := fun h =>
      h13 (π 0) (((π.apply_symm_apply _).symm.trans (congrArg π h)).trans (π.apply_symm_apply _))
    have hpa_pos : (0 : Fin 4) < pa := Fin.pos_iff_ne_zero.mpr hpa0
    have hpc_pos : (0 : Fin 4) < pc := Fin.pos_iff_ne_zero.mpr hpc0
    by_cases hlt : pa < pc
    · have hdef : ϕ π = ![0, pa, pc] := ite_eq_left hlt
      rw [hdef]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · have hgt : pc < pa := lt_of_le_of_ne (le_of_not_gt hlt) hpac.symm
      have hdef : ϕ π = ![0, pc, pa] := ite_eq_right hlt
      rw [hdef]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  have hzd_mem : ∀ π : Equiv.Perm (Fin 4),
      tripleProj4 (π ∘ ϕ π) zDiamond4Inv ∈ kwObstructedInv3 := by
    intro π
    have h0 : π (ϕ π 0) = π 0 := by
      dsimp [ϕ]
      split_ifs <;> rfl
    have h12_cases : (π (ϕ π 1) = π 0 + 1 ∧ π (ϕ π 2) = π 0 + 3) ∨
        (π (ϕ π 1) = π 0 + 3 ∧ π (ϕ π 2) = π 0 + 1) := by
      dsimp [ϕ]
      split_ifs
      · exact Or.inl ⟨π.apply_symm_apply _, π.apply_symm_apply _⟩
      · exact Or.inr ⟨π.apply_symm_apply _, π.apply_symm_apply _⟩
    have hz_eq : tripleProj4 (π ∘ ϕ π) zDiamond4Inv =
        ![(-6 : ℂ) + 8 * Complex.I, (-12 : ℂ) + 16 * Complex.I, (-6 : ℂ) + 8 * Complex.I] := by
      rw [zDiamond4Inv_eq]
      dsimp [tripleProj4]
      rw [h0]
      rcases h12_cases with ⟨ha, hc⟩ | ⟨hc, ha⟩ <;>
      · rw [ha, hc]
        rcases p51_fin4_cases (π 0) with hm | hm | hm | hm <;>
        · rw [hm]
          ext k
          rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
    rw [hz_eq]
    dsimp [kwObstructedInv3]
    norm_num
  let U : Set (Fin 6 → ℂ) :=
    ⋂ π : Equiv.Perm (Fin 4), tripleProj4 (π ∘ ϕ π) ⁻¹' kwObstructedInv3
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun π =>
    isOpen_kwObstructedInv3.preimage (continuous_tripleProj4 (π ∘ ϕ π))
  have hU_mem : zDiamond4Inv ∈ U := Set.mem_iInter.mpr hzd_mem
  have hU_disj : Disjoint U invariantPermutedTube4 := by
    refine Set.disjoint_left.mpr fun W hWU ⟨z, hz, hWz⟩ => ?_
    rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
    have hW_mem := Set.mem_iInter.mp hWU π
    rw [Set.mem_preimage, ← hWz,
      tripleProj4_invariantMap4 (π.injective.comp (hϕ_strict π).injective)] at hW_mem
    have hw_obs : ((z ∘ π) ∘ ϕ π) ∈ kwObstructedSet3 1 := by
      exact hW_mem
    have h_not3 := not_mem_extendedTube_of_mem_kwObstructedSet3 hw_obs
    have h_ext3 : (((z ∘ π) ∘ ϕ π) ∘ (1 : Equiv.Perm (Fin 3))) ∈ extended_tube_n 3 := by
      change (z ∘ π) ∘ ϕ π ∈ extended_tube_n 3
      exact extended_tube_comp_strictMono (hϕ_strict π) hzπ
    exact h_not3 h_ext3
  intro h_cl
  have h_nonempty : (U ∩ invariantPermutedTube4).Nonempty :=
    mem_closure_iff.mp h_cl U hU_open hU_mem
  rcases h_nonempty with ⟨W, hWU, hWP⟩
  exact Set.disjoint_left.mp hU_disj hWU hWP

lemma zDiamond4Inv_notMem_invariantPermutedTube4 :
    zDiamond4Inv ∉ invariantPermutedTube4 :=
  fun h => zDiamond4Inv_notMem_closure_invariantPermutedTube4 (subset_closure h)

def zStar3Lift4Inv : Fin 6 → ℂ :=
  ![-32 + 60 * Complex.I, -32 + 60 * Complex.I, -1, -32 + 60 * Complex.I, -1, -1]

lemma zStar3Lift4Inv_mem_cut_diff_threeSubtupleInv4 :
    zStar3Lift4Inv ∈ invariantCutDomain4 \ threeSubtupleInv4 := by
  refine ⟨fun k => ?_, fun h_mem => ?_⟩
  · rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · intro ⟨him, _⟩
      simp [zStar3Lift4Inv] at him
    · intro ⟨him, _⟩
      simp [zStar3Lift4Inv] at him
    · intro ⟨_, hre⟩
      have h2 : zStar3Lift4Inv 2 = -1 := rfl
      rw [h2] at hre
      norm_num at hre
    · intro ⟨him, _⟩
      simp [zStar3Lift4Inv] at him
    · intro ⟨_, hre⟩
      have h4 : zStar3Lift4Inv 4 = -1 := rfl
      rw [h4] at hre
      norm_num at hre
    · intro ⟨_, hre⟩
      have h5 : zStar3Lift4Inv 5 = -1 := rfl
      rw [h5] at hre
      norm_num at hre
  · have h3 : subtupleInv4 3 zStar3Lift4Inv ∈ invariantPermutedTube3 := h_mem 3
    have h_eq : subtupleInv4 3 zStar3Lift4Inv = invariantMap3 zStar3 := by
      rw [invariantMap3_zStar3_eq]
      ext k
      rcases p51_fin3_cases k with rfl | rfl | rfl <;> rfl
    rw [h_eq, ← mem_permutedExtendedTube_three_iff_invariantMap3] at h3
    exact zStar3_not_mem_permutedExtendedTube h3

theorem invariant_fourPoint_strict_hierarchy :
    invariantPermutedTube4 ⊂ threeSubtupleInv4 ∧
      threeSubtupleInv4 ⊂ invariantCutDomain4 := by
  refine ⟨⟨invariantPermutedTube4_subset_threeSubtupleInv4, fun h_sub => ?_⟩,
    ⟨threeSubtupleInv4_subset_invariantCutDomain4, fun h_sub => ?_⟩⟩
  · exact zDiamond4Inv_notMem_invariantPermutedTube4 (h_sub zDiamond4Inv_mem_threeSubtupleInv4)
  · exact zStar3Lift4Inv_mem_cut_diff_threeSubtupleInv4.2
      (h_sub zStar3Lift4Inv_mem_cut_diff_threeSubtupleInv4.1)

private lemma p51_complexMinkowskiBilin_add_right (u v w : Fin 4 → ℂ) :
    complexMinkowskiBilin u (v + w) =
      complexMinkowskiBilin u v + complexMinkowskiBilin u w := by
  rw [p51_complexMinkowskiBilin_explicit, p51_complexMinkowskiBilin_explicit,
    p51_complexMinkowskiBilin_explicit]
  simp only [Pi.add_apply]
  ring

private lemma p51_complexMinkowskiBilin_smul_right (u : Fin 4 → ℂ) (c : ℂ) (v : Fin 4 → ℂ) :
    complexMinkowskiBilin u (c • v) = c * complexMinkowskiBilin u v := by
  rw [p51_complexMinkowskiBilin_explicit, p51_complexMinkowskiBilin_explicit]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma p51_complexMinkowskiBilin_sum_right {ι : Type*} (s : Finset ι)
    (u : Fin 4 → ℂ) (f : ι → Fin 4 → ℂ) :
    complexMinkowskiBilin u (∑ i ∈ s, f i) = ∑ i ∈ s, complexMinkowskiBilin u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, p51_complexMinkowskiBilin_explicit]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p51_complexMinkowskiBilin_add_right, ih]

theorem gramDet4_eq_zero_of_linDep {z : Fin 4 → Fin 4 → ℂ} {c : Fin 3 → ℂ}
    (hc : c ≠ 0) (hdep : ∑ a : Fin 3, c a • diffTuple4 z a = 0) :
    gramDet4 (invariantMap4 z) = 0 := by
  rw [gramDet4_invariantMap4, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, hc, ?_⟩
  ext b
  change (∑ a : Fin 3, complexMinkowskiBilin (diffTuple4 z b) (diffTuple4 z a) * c a) = 0
  have h1 : (∑ a : Fin 3, complexMinkowskiBilin (diffTuple4 z b) (diffTuple4 z a) * c a) =
      complexMinkowskiBilin (diffTuple4 z b) (∑ a : Fin 3, c a • diffTuple4 z a) := by
    rw [p51_complexMinkowskiBilin_sum_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [p51_complexMinkowskiBilin_smul_right, mul_comm]
  rw [h1, hdep, p51_complexMinkowskiBilin_explicit]
  simp

theorem gramDet4_eq_zero_of_planar {z : Fin 4 → Fin 4 → ℂ}
    (h : ∀ i : Fin 4, z i 2 = 0 ∧ z i 3 = 0) :
    gramDet4 (invariantMap4 z) = 0 := by
  rw [gramDet4_invariantMap4, Matrix.det_fin_three]
  have h2 : ∀ a : Fin 3, diffTuple4 z a 2 = 0 := by
    intro a
    rcases p51_fin3_cases a with rfl | rfl | rfl
    · simp [diffTuple4, (h 0).1, (h 1).1]
    · simp [diffTuple4, (h 1).1, (h 2).1]
    · simp [diffTuple4, (h 2).1, (h 3).1]
  have h3 : ∀ a : Fin 3, diffTuple4 z a 3 = 0 := by
    intro a
    rcases p51_fin3_cases a with rfl | rfl | rfl
    · simp [diffTuple4, (h 0).2, (h 1).2]
    · simp [diffTuple4, (h 1).2, (h 2).2]
    · simp [diffTuple4, (h 2).2, (h 3).2]
  dsimp [gramMatrix4]
  repeat rw [p51_complexMinkowskiBilin_explicit]
  rw [h2 0, h2 1, h2 2, h3 0, h3 1, h3 2]
  ring

def zNonPlanar4 : Fin 4 → Fin 4 → ℂ :=
  let d0 : Fin 4 → ℂ := ![-2 * Complex.I, 0, 0, 0]
  let d1 : Fin 4 → ℂ := ![-2 * Complex.I, 1, 0, 0]
  let d2 : Fin 4 → ℂ := ![-2 * Complex.I, 0, 1, 0]
  ![d0 + d1 + d2, d1 + d2, d2, 0]

lemma zNonPlanar4_mem_forwardTube4 : zNonPlanar4 ∈ forward_tube_n 4 := by
  intro i hi
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp [zNonPlanar4]
    · rw [minkowskiInner_explicit]; simp [zNonPlanar4]
  · refine ⟨?_, ?_⟩
    · simp [zNonPlanar4]
    · rw [minkowskiInner_explicit]; simp [zNonPlanar4]
  · refine ⟨?_, ?_⟩
    · simp [zNonPlanar4]
    · rw [minkowskiInner_explicit]; simp [zNonPlanar4]

lemma zNonPlanar4_mem_extendedTube4 : zNonPlanar4 ∈ extended_tube_n 4 :=
  forward_tube_subset_extended_tube_n 4 zNonPlanar4_mem_forwardTube4

lemma gramDet4_zNonPlanar4_eq : gramDet4 (invariantMap4 zNonPlanar4) = (-4 : ℂ) := by
  rw [gramDet4_invariantMap4, Matrix.det_fin_three]
  dsimp [gramMatrix4, diffTuple4, zNonPlanar4]
  repeat rw [p51_complexMinkowskiBilin_explicit]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hsq : (-2 * Complex.I) * (-2 * Complex.I) = (-4 : ℂ) := by
    calc (-2 * Complex.I) * (-2 * Complex.I) = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  ring_nf
  rw [Complex.I_sq]
  norm_num

lemma gramDet4_zNonPlanar4_ne_zero : gramDet4 (invariantMap4 zNonPlanar4) ≠ 0 := by
  rw [gramDet4_zNonPlanar4_eq]
  norm_num

theorem not_exists_planar_realization_zNonPlanar4 :
    ¬ ∃ w : Fin 4 → Fin 4 → ℂ, invariantMap4 w = invariantMap4 zNonPlanar4 ∧
      ∀ i : Fin 4, w i 2 = 0 ∧ w i 3 = 0 := by
  rintro ⟨w, hw_eq, hw_pl⟩
  have hz0 := gramDet4_eq_zero_of_planar hw_pl
  rw [hw_eq, gramDet4_zNonPlanar4_eq] at hz0
  norm_num at hz0

theorem not_exists_linDep_realization_zNonPlanar4 :
    ¬ ∃ (w : Fin 4 → Fin 4 → ℂ) (c : Fin 3 → ℂ),
      invariantMap4 w = invariantMap4 zNonPlanar4 ∧ c ≠ 0 ∧
        ∑ a : Fin 3, c a • diffTuple4 w a = 0 := by
  rintro ⟨w, c, hw_eq, hc, hdep⟩
  have hz0 := gramDet4_eq_zero_of_linDep hc hdep
  rw [hw_eq, gramDet4_zNonPlanar4_eq] at hz0
  norm_num at hz0

lemma gramDet4_zDiamond4Inv_eq_zero : gramDet4 zDiamond4Inv = 0 := by
  rw [zDiamond4Inv_eq]
  dsimp [gramDet4]
  rw [Matrix.det_fin_three]
  simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

def gramQuadForm4 (W : Fin 6 → ℂ) (a b c : ℝ) : ℂ :=
  (a : ℂ) ^ 2 * W 0 + (b : ℂ) ^ 2 * W 1 + (c : ℂ) ^ 2 * W 2 +
    (a : ℂ) * (b : ℂ) * (W 3 - W 0 - W 1) +
    (b : ℂ) * (c : ℂ) * (W 4 - W 1 - W 2) +
    (a : ℂ) * (c : ℂ) * (W 5 - W 3 - W 4 + W 1)

lemma gramQuadForm4_invariantMap4 (z : Fin 4 → Fin 4 → ℂ) (a b c : ℝ) :
    gramQuadForm4 (invariantMap4 z) a b c =
      complexMinkowskiSq
        ((a : ℂ) • (z 0 - z 1) + (b : ℂ) • (z 1 - z 2) + (c : ℂ) • (z 2 - z 3)) := by
  dsimp [gramQuadForm4]
  rw [invariantMap4_apply_zero, invariantMap4_apply_one, invariantMap4_apply_two,
    invariantMap4_apply_three, invariantMap4_apply_four, invariantMap4_apply_five]
  repeat rw [complexMinkowskiSq_explicit]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  ring

private lemma p51_forward_light_cone_pos_smul {s : ℝ} (hs : 0 < s) {x : Fin 4 → ℝ}
    (hx : x ∈ forward_light_cone) : (s • x) ∈ forward_light_cone := by
  refine ⟨mul_pos hs hx.1, ?_⟩
  rw [minkowskiInner_explicit]
  have hxx := hx.2
  rw [minkowskiInner_explicit] at hxx
  simp only [Pi.smul_apply, smul_eq_mul]
  have hid : (s * x 0) * (s * x 0) - (s * x 1) * (s * x 1) -
      (s * x 2) * (s * x 2) - (s * x 3) * (s * x 3) =
      s ^ 2 * (x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3) := by ring
  rw [hid]
  exact mul_pos (sq_pos_of_pos hs) hxx

theorem gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4
    {W : Fin 6 → ℂ} (hW : W ∈ invariantExtendedTube4) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a + b + c) :
    gramQuadForm4 W a b c ∉ nonnegRealRay := by
  rcases hW with ⟨z, hz, rfl⟩
  rw [gramQuadForm4_invariantMap4]
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  have h_sub : (a : ℂ) • (z 0 - z 1) + (b : ℂ) • (z 1 - z 2) + (c : ℂ) • (z 2 - z 3) =
      Λ • ((a : ℂ) • (w 0 - w 1) + (b : ℂ) • (w 1 - w 2) + (c : ℂ) • (w 2 - w 3)) := by
    rw [← hzw]
    change (a : ℂ) • (Λ • w 0 - Λ • w 1) + (b : ℂ) • (Λ • w 1 - Λ • w 2) +
        (c : ℂ) • (Λ • w 2 - Λ • w 3) =
      Λ • ((a : ℂ) • (w 0 - w 1) + (b : ℂ) • (w 1 - w 2) + (c : ℂ) • (w 2 - w 3))
    rw [p51_complexLorentz_smul_sub Λ (w 0) (w 1),
      p51_complexLorentz_smul_sub Λ (w 1) (w 2),
      p51_complexLorentz_smul_sub Λ (w 2) (w 3)]
    change (a : ℂ) • (Λ.val.val *ᵥ (w 0 - w 1)) + (b : ℂ) • (Λ.val.val *ᵥ (w 1 - w 2)) +
        (c : ℂ) • (Λ.val.val *ᵥ (w 2 - w 3)) =
      Λ.val.val *ᵥ ((a : ℂ) • (w 0 - w 1) + (b : ℂ) • (w 1 - w 2) + (c : ℂ) • (w 2 - w 3))
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  rw [h_sub, complexMinkowskiSq_lorentz_invariant]
  let S : ℝ := a + b + c
  have hS : 0 < S := hs
  let u₀ : Fin 4 → ℝ := fun μ => -((w 0 - w 1) μ).im
  let u₁ : Fin 4 → ℝ := fun μ => -((w 1 - w 2) μ).im
  let u₂ : Fin 4 → ℝ := fun μ => -((w 2 - w 3) μ).im
  have hu₀ : u₀ ∈ forward_light_cone := hw 0 (by decide)
  have hu₁ : u₁ ∈ forward_light_cone := hw 1 (by decide)
  have hu₂ : u₂ ∈ forward_light_cone := hw 2 (by decide)
  let u : Fin 4 → ℝ := a • u₀ + b • u₁ + c • u₂
  have hu_cone : u ∈ forward_light_cone := by
    by_cases hbc : b + c = 0
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha_pos : 0 < a := by linarith
      have hu_eq : u = a • u₀ := by
        ext μ; simp [u, hb0, hc0]
      rw [hu_eq]
      exact p51_forward_light_cone_pos_smul ha_pos hu₀
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      let y := (b / (b + c)) • u₁ + (c / (b + c)) • u₂
      have hy_cone : y ∈ forward_light_cone := forward_light_cone_convex hu₁ hu₂
        (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le) (by
          rw [← add_div, div_self hbc_pos.ne'])
      let z_comb := (a / S) • u₀ + ((b + c) / S) • y
      have hz_cone : z_comb ∈ forward_light_cone := forward_light_cone_convex hu₀ hy_cone
        (div_nonneg ha hS.le) (div_nonneg hbc_pos.le hS.le) (by
          rw [← add_div, ← add_assoc]
          exact div_self hS.ne')
      have hu_eq : u = S • z_comb := by
        ext μ
        simp only [u, z_comb, y, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hbc_pos.ne', hS.ne']
        ring
      rw [hu_eq]
      exact p51_forward_light_cone_pos_smul hS hz_cone
  have him_eq : (fun μ => -(((a : ℂ) • (w 0 - w 1) + (b : ℂ) • (w 1 - w 2) +
      (c : ℂ) • (w 2 - w 3)) μ).im) = u := by
    have hsm : ∀ (r : ℝ) (v : Fin 4 → ℂ) (μ : Fin 4), ((r : ℂ) • v) μ = (r : ℂ) * v μ :=
      fun _ _ _ => rfl
    ext μ
    simp only [u, u₀, u₁, u₂, Pi.add_apply, Pi.smul_apply, hsm, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine complexMinkowskiSq_notMem_nonnegRealRay_of_neg_im_mem_cone ?_
  rw [him_eq]
  exact hu_cone

def oppPairSum4 (W : Fin 6 → ℂ) : ℂ :=
  W 0 + W 1 + W 2 + W 5 - W 3 - W 4

lemma oppPairSum4_eq_gramQuadForm4 (W : Fin 6 → ℂ) :
    oppPairSum4 W = gramQuadForm4 W 1 0 1 := by
  dsimp [oppPairSum4, gramQuadForm4]
  ring

theorem oppPairSum4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTube4) :
    oppPairSum4 W ∉ nonnegRealRay := by
  rw [oppPairSum4_eq_gramQuadForm4]
  exact gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 hW
    zero_le_one le_rfl zero_le_one (by norm_num)

def negRealBadWitness4 : Fin 6 → ℂ :=
  ![(-1 : ℂ), (-1 : ℂ), (-1 : ℂ), (-100 : ℂ), (-100 : ℂ), (-1 : ℂ)]

lemma negRealBadWitness4_negReal :
    ∀ k : Fin 6, (negRealBadWitness4 k).im = 0 ∧ (negRealBadWitness4 k).re < 0 := by
  intro k
  rcases p51_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [negRealBadWitness4]

lemma negRealBadWitness4_mem_threeSubtupleInv4 :
    negRealBadWitness4 ∈ threeSubtupleInv4 := by
  intro m
  have h100 : ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), ((-100 : ℝ) : ℂ)] ∈ invariantExtendedTube3 :=
    negReal_triple_ordered_mem_invariantExtendedTube3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h100p := p51_invariantExtendedTube3_subset_perm h100
  have heq : subtupleInv4 m negRealBadWitness4 =
      ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), ((-100 : ℝ) : ℂ)] := by
    fin_cases m <;> ext k <;> rcases p51_fin3_cases k with rfl | rfl | rfl <;>
    · simp [subtupleInv4, negRealBadWitness4]
  rw [heq]
  exact h100p

lemma oppPairSum4_negRealBadWitness4 : oppPairSum4 negRealBadWitness4 = (196 : ℂ) := by
  dsimp [oppPairSum4, negRealBadWitness4]
  norm_num

theorem negRealBadWitness4_notMem_invariantExtendedTube4 :
    negRealBadWitness4 ∉ invariantExtendedTube4 := by
  intro hW
  have hnot := oppPairSum4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 hW
  rw [oppPairSum4_negRealBadWitness4] at hnot
  exact hnot ⟨by norm_num, by norm_num⟩

private def p51_badWitnessInt : Fin 6 → ℤ := ![-1, -1, -1, -100, -100, -1]

private lemma p51_negRealBadWitness4_eq_intCast (j : Fin 6) :
    negRealBadWitness4 j = (p51_badWitnessInt j : ℂ) := by
  rcases p51_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [negRealBadWitness4, p51_badWitnessInt]

private def p51_gramQuadInt (f : Fin 6 → ℤ) (a b c : ℤ) : ℤ :=
  a ^ 2 * f 0 + b ^ 2 * f 1 + c ^ 2 * f 2 +
    a * b * (f 3 - f 0 - f 1) +
    b * c * (f 4 - f 1 - f 2) +
    a * c * (f 5 - f 3 - f 4 + f 1)

private lemma p51_gramQuadForm4_badWitness_eq_int (π : Equiv.Perm (Fin 4)) (a b c : ℤ) :
    gramQuadForm4 (permInv4 π negRealBadWitness4) (a : ℝ) (b : ℝ) (c : ℝ) =
      ((p51_gramQuadInt (fun j => p51_badWitnessInt (permPairIdx4 π j)) a b c : ℤ) : ℂ) := by
  dsimp [gramQuadForm4, permInv4, p51_gramQuadInt]
  simp only [p51_negRealBadWitness4_eq_intCast]
  push_cast
  ring

private lemma p51_badWitness_all12 (k : Fin 12) :
    p51_gramQuadInt (fun j => p51_badWitnessInt (permPairIdx4 (permChainFour k) j)) 1 0 1 = 196 ∨
    p51_gramQuadInt (fun j => p51_badWitnessInt (permPairIdx4 (permChainFour k) j)) 1 2 0 = 96 ∨
    p51_gramQuadInt (fun j => p51_badWitnessInt (permPairIdx4 (permChainFour k) j)) 2 1 0 = 96 := by
  fin_cases k <;> decide

private lemma p51_negRealBadWitness4_branch {k : Fin 12}
    (hbranch : permInv4 (permChainFour k) negRealBadWitness4 ∈ invariantExtendedTube4)
    (a b c val : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a + b + c)
    (hv : 0 ≤ val)
    (hval : gramQuadForm4 (permInv4 (permChainFour k) negRealBadWitness4) a b c = (val : ℂ)) :
    False := by
  have hq := gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 hbranch ha hb hc hs
  rw [hval] at hq
  exact hq ⟨Complex.ofReal_im val, by simpa using hv⟩

theorem negRealBadWitness4_notMem_invariantPermutedTube4 :
    negRealBadWitness4 ∉ invariantPermutedTube4 := by
  rw [invariantPermutedTube4_eq_union_twelve_branches]
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
  have hbranch : permInv4 (permChainFour k) negRealBadWitness4 ∈ invariantExtendedTube4 := hk
  rcases p51_badWitness_all12 k with h1 | h2 | h3
  · have hval := p51_gramQuadForm4_badWitness_eq_int (permChainFour k) 1 0 1
    rw [h1] at hval
    norm_num at hval
    exact p51_negRealBadWitness4_branch hbranch 1 0 1 196
      zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num) hval
  · have hval := p51_gramQuadForm4_badWitness_eq_int (permChainFour k) 1 2 0
    rw [h2] at hval
    norm_num at hval
    exact p51_negRealBadWitness4_branch hbranch 1 2 0 96
      zero_le_one (by norm_num) le_rfl (by norm_num) (by norm_num) hval
  · have hval := p51_gramQuadForm4_badWitness_eq_int (permChainFour k) 2 1 0
    rw [h3] at hval
    norm_num at hval
    exact p51_negRealBadWitness4_branch hbranch 2 1 0 96
      (by norm_num) zero_le_one le_rfl (by norm_num) (by norm_num) hval

theorem negReal_orthant_three_vs_four_contrast :
    (∀ a b c : ℝ, a < 0 → b < 0 → c < 0 → ![(a : ℂ), (b : ℂ), (c : ℂ)] ∈ invariantPermutedTube3) ∧
    (∃ W : Fin 6 → ℂ, (∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0) ∧
      W ∈ threeSubtupleInv4 ∧ W ∉ invariantPermutedTube4) :=
  ⟨fun _ _ _ ha hb hc => negReal_triple_mem_invariantPermutedTube3 ha hb hc,
   ⟨negRealBadWitness4, negRealBadWitness4_negReal,
     negRealBadWitness4_mem_threeSubtupleInv4, negRealBadWitness4_notMem_invariantPermutedTube4⟩⟩

theorem phase5_1_nogo_and_fourPoint_invariant_summary :
    (∀ {a₀ a₁ a₂ c : ℂ},
      (∀ W ∈ invariantPermutedTube3, a₀ * W 0 + a₁ * W 1 + a₂ * W 2 ≠ c) →
        ∀ W ∈ invariantCutDomain3, a₀ * W 0 + a₁ * W 1 + a₂ * W 2 ≠ c) ∧
    (∀ {i j : Fin 3}, i ≠ j → ∀ {g : ℂ → ℂ → ℂ},
      (∀ W ∈ invariantPermutedTube3, g (W i) (W j) ≠ 0) →
        ∀ W ∈ invariantCutDomain3, g (W i) (W j) ≠ 0) ∧
    ({ W : Fin 3 → ℂ | W ∈ invariantCutDomain3 ∧ kallenDiscriminant3 W = 0 } ⊆
      invariantPermutedTube3) ∧
    (∃ W ∈ invariantExtendedTube3, kallenDiscriminant3 W = 0) ∧
    Function.Surjective invariantMap4 ∧
    (∀ z : Fin 4 → Fin 4 → ℂ, gramMatrixOfInv4 (invariantMap4 z) = gramMatrix4 z) ∧
    IsDomainOfHolomorphyC invariantCutDomain4 ∧
    invariantPermutedTube4 = (⋃ k : Fin 12, invariantExtendedTubeBranch4 k) ∧
    threeSubtupleTube4 = invariantMap4 ⁻¹' threeSubtupleInv4 ∧
    invariantPermutedTube4 ⊂ threeSubtupleInv4 ∧
    threeSubtupleInv4 ⊂ invariantCutDomain4 ∧
    zDiamond4Inv ∈ threeSubtupleInv4 \ closure invariantPermutedTube4 ∧
    zStar3Lift4Inv ∈ invariantCutDomain4 \ threeSubtupleInv4 ∧
    gramDet4 (invariantMap4 zNonPlanar4) ≠ 0 ∧
    (¬ ∃ w : Fin 4 → Fin 4 → ℂ, invariantMap4 w = invariantMap4 zNonPlanar4 ∧
      ∀ i : Fin 4, w i 2 = 0 ∧ w i 3 = 0) ∧
    (∀ a b c : ℝ, a < 0 → b < 0 → c < 0 → ![(a : ℂ), (b : ℂ), (c : ℂ)] ∈ invariantPermutedTube3) ∧
    (∃ W : Fin 6 → ℂ, (∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0) ∧
      W ∈ threeSubtupleInv4 ∧ W ∉ invariantPermutedTube4) :=
  ⟨fun h => no_nontrivial_affine_barrier_invariantPermutedTube3 h,
   fun {_ _} hij {_} hg => no_twoVariable_barrier_invariantPermutedTube3 hij hg,
   kallenDiscriminant3_zero_inter_cutDomain_subset_invariantPermutedTube3,
   no_kallenDiscriminant3_barrier.1,
   surjective_invariantMap4,
   gramMatrixOfInv4_invariantMap4_eq_gramMatrix4,
   isDomainOfHolomorphyC_invariantCutDomain4,
   invariantPermutedTube4_eq_union_twelve_branches,
   threeSubtupleTube4_eq_preimage_threeSubtupleInv4,
   invariant_fourPoint_strict_hierarchy.1,
   invariant_fourPoint_strict_hierarchy.2,
   ⟨zDiamond4Inv_mem_threeSubtupleInv4, zDiamond4Inv_notMem_closure_invariantPermutedTube4⟩,
   zStar3Lift4Inv_mem_cut_diff_threeSubtupleInv4,
   gramDet4_zNonPlanar4_ne_zero,
   not_exists_planar_realization_zNonPlanar4,
   negReal_orthant_three_vs_four_contrast.1,
   negReal_orthant_three_vs_four_contrast.2⟩

lemma p52_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

lemma p52_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

lemma p52_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

lemma p52_complexMinkowskiBilin_explicit (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
  dsimp [complexMinkowskiBilin, minkowskiMetric]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma p52_complexMinkowskiBilin_comm (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ = complexMinkowskiBilin ζ₂ ζ₁ := by
  repeat rw [p52_complexMinkowskiBilin_explicit]
  ring

lemma p52_complexMinkowskiBilin_self (ζ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ ζ = complexMinkowskiSq ζ :=
  rfl

lemma p52_complexLorentz_smul_sub (Λ : SpecialSpecialComplexLorentzGroup)
    (u v : Fin 4 → ℂ) : Λ • u - Λ • v = Λ • (u - v) := by
  change Λ.val.val *ᵥ u - Λ.val.val *ᵥ v = Λ.val.val *ᵥ (u - v)
  rw [← Matrix.mulVec_sub]

lemma p52_minkowskiMetric_ne_zero (μ : Fin 4) : minkowskiMetric μ μ ≠ 0 := by
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [minkowskiMetric]

private lemma p52_minkowskiMetric_mul_self (μ : Fin 4) :
    minkowskiMetric μ μ * minkowskiMetric μ μ = 1 := by
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [minkowskiMetric]

lemma p52_det_minkowskiMetric : minkowskiMetric.det = (-1 : ℂ) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, minkowskiMetric, Fin.succAbove]

def p52_hodgeMat4 (z : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 3) ℂ :=
  fun μ a => diffTuple4 z a μ

def hodgeVec4 (z : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun μ =>
    minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) *
      ((p52_hodgeMat4 z).submatrix μ.succAbove id).det

private def p52_hodgeFrameAug4 (z : Fin 4 → Fin 4 → ℂ) (u : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ k =>
    if k = 0 then diffTuple4 z 0 μ
    else if k = 1 then diffTuple4 z 1 μ
    else if k = 2 then diffTuple4 z 2 μ
    else u μ

def hodgeFrame4 (z : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  p52_hodgeFrameAug4 z (hodgeVec4 z)

lemma p52_hodgeFrameAug4_col_cast (z : Fin 4 → Fin 4 → ℂ) (u : Fin 4 → ℂ)
    (a : Fin 3) (μ : Fin 4) :
    p52_hodgeFrameAug4 z u μ a.castSucc = diffTuple4 z a μ := by
  rcases p52_fin3_cases a with rfl | rfl | rfl <;> rfl

private lemma p52_hodgeFrameAug4_col3 (z : Fin 4 → Fin 4 → ℂ) (u : Fin 4 → ℂ) (μ : Fin 4) :
    p52_hodgeFrameAug4 z u μ 3 = u μ :=
  rfl

private lemma p52_det_hodgeFrameAug4_eq_neg_bilin (z : Fin 4 → Fin 4 → ℂ) (u : Fin 4 → ℂ) :
    (p52_hodgeFrameAug4 z u).det = -complexMinkowskiBilin u (hodgeVec4 z) := by
  rw [Matrix.det_succ_column (p52_hodgeFrameAug4 z u) 3]
  have hsub : ∀ μ : Fin 4,
      ((p52_hodgeFrameAug4 z u).submatrix μ.succAbove (3 : Fin 4).succAbove) =
        (p52_hodgeMat4 z).submatrix μ.succAbove id := by
    intro μ
    ext i a
    rcases p52_fin3_cases a with rfl | rfl | rfl <;> rfl
  have hterm : ∀ μ : Fin 4,
      (-1 : ℂ) ^ ((μ : ℕ) + ((3 : Fin 4) : ℕ)) *
          p52_hodgeFrameAug4 z u μ 3 *
          ((p52_hodgeFrameAug4 z u).submatrix μ.succAbove (3 : Fin 4).succAbove).det =
        -(minkowskiMetric μ μ * u μ * hodgeVec4 z μ) := by
    intro μ
    rw [p52_hodgeFrameAug4_col3, hsub μ]
    have hval : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [hval]
    have hsq : minkowskiMetric μ μ * minkowskiMetric μ μ = 1 := p52_minkowskiMetric_mul_self μ
    have hp : (-1 : ℂ) ^ ((μ : ℕ) + 3) = -(-1 : ℂ) ^ (μ : ℕ) := by
      rw [pow_add]
      ring
    rw [hp]
    dsimp [hodgeVec4]
    calc
      -(-1 : ℂ) ^ (μ : ℕ) * u μ * ((p52_hodgeMat4 z).submatrix μ.succAbove id).det
          = -((minkowskiMetric μ μ * minkowskiMetric μ μ) * u μ *
              ((-1 : ℂ) ^ (μ : ℕ) * ((p52_hodgeMat4 z).submatrix μ.succAbove id).det)) := by
            rw [hsq]; ring
      _ = -(minkowskiMetric μ μ * u μ *
            (minkowskiMetric μ μ * (-1 : ℂ) ^ (μ : ℕ) *
              ((p52_hodgeMat4 z).submatrix μ.succAbove id).det)) := by ring
  rw [Finset.sum_congr rfl fun μ _ => hterm μ, Fin.sum_univ_four]
  rw [p52_complexMinkowskiBilin_explicit]
  have he0 : minkowskiMetric 0 0 = 1 := by simp [minkowskiMetric]
  have he1 : minkowskiMetric 1 1 = -1 := by simp [minkowskiMetric]
  have he2 : minkowskiMetric 2 2 = -1 := by simp [minkowskiMetric]
  have he3 : minkowskiMetric 3 3 = -1 := by simp [minkowskiMetric]
  rw [he0, he1, he2, he3]
  ring

lemma complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero (z : Fin 4 → Fin 4 → ℂ) (a : Fin 3) :
    complexMinkowskiBilin (diffTuple4 z a) (hodgeVec4 z) = 0 := by
  have h0 : (p52_hodgeFrameAug4 z (diffTuple4 z a)).det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := Fin.castSucc a) (j := 3)
      (Fin.castSucc_lt_last a).ne fun μ => ?_
    rw [p52_hodgeFrameAug4_col_cast, p52_hodgeFrameAug4_col3]
  have heq := p52_det_hodgeFrameAug4_eq_neg_bilin z (diffTuple4 z a)
  rw [h0] at heq
  exact neg_eq_zero.mp heq.symm

lemma det_hodgeFrame4_eq_neg_sq (z : Fin 4 → Fin 4 → ℂ) :
    (hodgeFrame4 z).det = -complexMinkowskiSq (hodgeVec4 z) := by
  dsimp [hodgeFrame4]
  rw [p52_det_hodgeFrameAug4_eq_neg_bilin, p52_complexMinkowskiBilin_self]

def p52_blockGram4 (z : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if hi : i = 3 then
      if hj : j = 3 then complexMinkowskiSq (hodgeVec4 z) else 0
    else
      if hj : j = 3 then 0
      else gramMatrix4 z ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

lemma p52_hodgeFrame4_transpose_mul_eta_mul (z : Fin 4 → Fin 4 → ℂ) :
    (hodgeFrame4 z)ᵀ * minkowskiMetric * hodgeFrame4 z = p52_blockGram4 z := by
  have hentry : ∀ i j : Fin 4,
      ((hodgeFrame4 z)ᵀ * minkowskiMetric * hodgeFrame4 z) i j =
        complexMinkowskiBilin (fun μ => hodgeFrame4 z μ i) (fun μ => hodgeFrame4 z μ j) := by
    intro i j
    rw [p52_complexMinkowskiBilin_explicit]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    have h00 : minkowskiMetric 0 0 = 1 := by simp [minkowskiMetric]
    have h11 : minkowskiMetric 1 1 = -1 := by simp [minkowskiMetric]
    have h22 : minkowskiMetric 2 2 = -1 := by simp [minkowskiMetric]
    have h33 : minkowskiMetric 3 3 = -1 := by simp [minkowskiMetric]
    have h01 : minkowskiMetric 0 1 = 0 := by simp [minkowskiMetric]
    have h02 : minkowskiMetric 0 2 = 0 := by simp [minkowskiMetric]
    have h03 : minkowskiMetric 0 3 = 0 := by simp [minkowskiMetric]
    have h10 : minkowskiMetric 1 0 = 0 := by simp [minkowskiMetric]
    have h12 : minkowskiMetric 1 2 = 0 := by simp [minkowskiMetric]
    have h13 : minkowskiMetric 1 3 = 0 := by simp [minkowskiMetric]
    have h20 : minkowskiMetric 2 0 = 0 := by simp [minkowskiMetric]
    have h21 : minkowskiMetric 2 1 = 0 := by simp [minkowskiMetric]
    have h23 : minkowskiMetric 2 3 = 0 := by simp [minkowskiMetric]
    have h30 : minkowskiMetric 3 0 = 0 := by simp [minkowskiMetric]
    have h31 : minkowskiMetric 3 1 = 0 := by simp [minkowskiMetric]
    have h32 : minkowskiMetric 3 2 = 0 := by simp [minkowskiMetric]
    rw [h00, h11, h22, h33, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]
    ring
  ext i j
  rw [hentry i j]
  have hcol3 : (fun μ => hodgeFrame4 z μ 3) = hodgeVec4 z := rfl
  have hcolc : ∀ a : Fin 3, (fun μ => hodgeFrame4 z μ a.castSucc) = diffTuple4 z a :=
    fun a => funext fun μ => p52_hodgeFrameAug4_col_cast z (hodgeVec4 z) a μ
  rcases p52_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p52_fin4_cases j with rfl | rfl | rfl | rfl
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 0) (diffTuple4 z 0) = gramMatrix4 z 0 0)
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 0) (diffTuple4 z 1) = gramMatrix4 z 0 1)
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 0) (diffTuple4 z 2) = gramMatrix4 z 0 2)
  · exact complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 0
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 1) (diffTuple4 z 0) = gramMatrix4 z 1 0)
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 1) (diffTuple4 z 1) = gramMatrix4 z 1 1)
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 1) (diffTuple4 z 2) = gramMatrix4 z 1 2)
  · exact complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 1
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 2) (diffTuple4 z 0) = gramMatrix4 z 2 0)
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 2) (diffTuple4 z 1) = gramMatrix4 z 2 1)
  · exact (rfl : complexMinkowskiBilin (diffTuple4 z 2) (diffTuple4 z 2) = gramMatrix4 z 2 2)
  · exact complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 2
  · rw [hcol3, p52_complexMinkowskiBilin_comm]
    exact complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 0
  · rw [hcol3, p52_complexMinkowskiBilin_comm]
    exact complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 1
  · rw [hcol3, p52_complexMinkowskiBilin_comm]
    exact complexMinkowskiBilin_diffTuple4_hodgeVec4_eq_zero z 2
  · rfl


end

end QFT
