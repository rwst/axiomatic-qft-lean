import QFT.Envelope.FourPoint.Base
import QFT.Envelope.FourPoint.SymmetricPatchA

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix

namespace QFT

noncomputable section

private lemma m7_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma m7_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma m7_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private lemma m7_complexMinkowskiBilin_explicit (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
  simp only [complexMinkowskiBilin, dotProduct, Matrix.mulVec, minkowskiMetric,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma m7_invariantMap4_pairIdx4 (z : Fin 4 → Fin 4 → ℂ) {i j : Fin 4} (hij : i ≠ j) :
    invariantMap4 z (pairIdx4 i j) = complexMinkowskiSq (z i - z j) := by
  have hsymm : ∀ u v : Fin 4 → ℂ, complexMinkowskiSq (u - v) = complexMinkowskiSq (v - u) :=
    fun u v => by simp only [complexMinkowskiSq_explicit, Pi.sub_apply]; ring
  rcases m7_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases m7_fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact False.elim (hij rfl)
    | rfl
    | exact hsymm _ _

private lemma m7_invariantExtendedTube4_subset_PET4 {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTube4) : W ∈ invariantPermutedTube4 := by
  rw [invariantPermutedTube4_eq_union_perm]
  exact Set.mem_iUnion.mpr ⟨1, by simpa [permInv4_one] using hW⟩

private lemma m7_minkowskiInner_comb3 (c0 c1 c2 : ℝ) (u v : Fin 3 → Fin 4 → ℝ) :
    minkowskiInner (c0 • u 0 + c1 • u 1 + c2 • u 2) (c0 • v 0 + c1 • v 1 + c2 • v 2) =
      c0 * c0 * minkowskiInner (u 0) (v 0) +
      c1 * c1 * minkowskiInner (u 1) (v 1) +
      c2 * c2 * minkowskiInner (u 2) (v 2) +
      c0 * c1 * (minkowskiInner (u 0) (v 1) + minkowskiInner (u 1) (v 0)) +
      c1 * c2 * (minkowskiInner (u 1) (v 2) + minkowskiInner (u 2) (v 1)) +
      c0 * c2 * (minkowskiInner (u 0) (v 2) + minkowskiInner (u 2) (v 0)) := by
  simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma m7_forward_light_cone_linear_comb {u v : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone) (hv : v ∈ forward_light_cone)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (a • u + b • v) ∈ forward_light_cone := by
  have hu0 : 0 < u 0 := hu.1
  have hv0 : 0 < v 0 := hv.1
  have huu : 0 < minkowskiInner u u := hu.2
  have hvv : 0 < minkowskiInner v v := hv.2
  have huv : 0 < minkowskiInner u v := forward_light_cone_inner_pos hu hv
  have hsym : minkowskiInner v u = minkowskiInner u v := by
    simp only [minkowskiInner_explicit]; ring
  have htime : 0 < (a • u + b • v) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      nlinarith
    · nlinarith
  refine ⟨htime, ?_⟩
  have hexp : minkowskiInner (a • u + b • v) (a • u + b • v) =
      a ^ 2 * minkowskiInner u u + 2 * a * b * minkowskiInner u v + b ^ 2 * minkowskiInner v v := by
    simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp]
  have hab_nn : 0 ≤ 2 * a * b * minkowskiInner u v := by positivity
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : 0 < b := by linarith
    have hbb : 0 < b ^ 2 * minkowskiInner v v := by positivity
    linarith
  · have haa : 0 < a ^ 2 * minkowskiInner u u := by positivity
    have hbb : 0 ≤ b ^ 2 * minkowskiInner v v := by positivity
    linarith

lemma minkowskiInner_nonpos_of_orth_of_pos {x v : Fin 4 → ℝ}
    (hx : 0 < minkowskiInner x x) (horth : minkowskiInner x v = 0) :
    minkowskiInner v v ≤ 0 := by
  rw [minkowskiInner_explicit] at hx horth ⊢
  have hx0_sq_gt : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 < (x 0) ^ 2 := by linarith
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    rw [h0] at hx0_sq_gt
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hxv : x 0 * v 0 = x 1 * v 1 + x 2 * v 2 + x 3 * v 3 := by linarith
  have hcs : (x 1 * v 1 + x 2 * v 2 + x 3 * v 3) ^ 2 ≤
      ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) :=
    cauchy_schwarz_3 (x 1) (x 2) (x 3) (v 1) (v 2) (v 3)
  have hmul : (x 0) ^ 2 * (v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) ≤ 0 := by
    have h1 : (x 0) ^ 2 * v 0 ^ 2 = (x 1 * v 1 + x 2 * v 2 + x 3 * v 3) ^ 2 := by
      calc (x 0) ^ 2 * v 0 ^ 2 = (x 0 * v 0) ^ 2 := by ring
        _ = (x 1 * v 1 + x 2 * v 2 + x 3 * v 3) ^ 2 := by rw [hxv]
    have hvsp : 0 ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
    nlinarith
  have hx0_sq_pos : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0_ne
  nlinarith

lemma minkowskiInner_sq_ge_of_pos {x y : Fin 4 → ℝ} (hx : 0 < minkowskiInner x x) :
    minkowskiInner x x * minkowskiInner y y ≤ (minkowskiInner x y) ^ 2 := by
  let v : Fin 4 → ℝ := minkowskiInner x x • y - minkowskiInner x y • x
  have hlin_sub : ∀ u a b : Fin 4 → ℝ,
      minkowskiInner u (a - b) = minkowskiInner u a - minkowskiInner u b := by
    intro u a b
    simp only [minkowskiInner_explicit, Pi.sub_apply]
    ring
  have hlin_smul : ∀ u a : Fin 4 → ℝ, ∀ c : ℝ,
      minkowskiInner u (c • a) = c * minkowskiInner u a := by
    intro u a c
    simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
    ring
  have hsymm : ∀ a b : Fin 4 → ℝ, minkowskiInner a b = minkowskiInner b a := by
    intro a b; simp only [minkowskiInner_explicit]; ring
  have horth : minkowskiInner x v = 0 := by
    dsimp [v]
    rw [hlin_sub, hlin_smul, hlin_smul]
    ring
  have hv_le : minkowskiInner v v ≤ 0 := minkowskiInner_nonpos_of_orth_of_pos hx horth
  have hvv : minkowskiInner v v =
      minkowskiInner x x * (minkowskiInner x x * minkowskiInner y y - (minkowskiInner x y) ^ 2) :=
        by
    dsimp [v]
    rw [hsymm]
    simp only [minkowskiInner_explicit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvv] at hv_le
  nlinarith

lemma minkowskiInner_ne_zero_of_pos {x y : Fin 4 → ℝ}
    (hx : 0 < minkowskiInner x x) (hy : 0 < minkowskiInner y y) :
    minkowskiInner x y ≠ 0 := by
  intro h0
  have h := minkowskiInner_sq_ge_of_pos (x := x) (y := y) hx
  rw [h0] at h
  nlinarith [mul_pos hx hy]

lemma forward_light_cone_or_neg_of_pos {x : Fin 4 → ℝ} (hx : 0 < minkowskiInner x x) :
    x ∈ forward_light_cone ∨ (-x) ∈ forward_light_cone := by
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    rw [minkowskiInner_explicit, h0] at hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  rcases lt_or_gt_of_ne hx0_ne with hneg | hpos
  · right
    refine ⟨by simp only [Pi.neg_apply]; linarith, ?_⟩
    simpa only [minkowskiInner_explicit, Pi.neg_apply, neg_mul, mul_neg, neg_neg] using hx
  · exact Or.inl ⟨hpos, hx⟩

lemma forward_light_cone_inner_ge_sqrt {x y : Fin 4 → ℝ}
    (hx : x ∈ forward_light_cone) (hy : y ∈ forward_light_cone) :
    Real.sqrt (minkowskiInner x x) * Real.sqrt (minkowskiInner y y) ≤ minkowskiInner x y := by
  have hsq := minkowskiInner_sq_ge_of_pos (x := x) (y := y) hx.2
  have hpos := forward_light_cone_inner_pos hx hy
  have hrt : (Real.sqrt (minkowskiInner x x) * Real.sqrt (minkowskiInner y y)) ^ 2 =
      minkowskiInner x x * minkowskiInner y y := by
    rw [mul_pow, Real.sq_sqrt hx.2.le, Real.sq_sqrt hy.2.le]
  have hnonneg : 0 ≤ Real.sqrt (minkowskiInner x x) * Real.sqrt (minkowskiInner y y) := by
    positivity
  nlinarith

def negRealOrthant4 : Set (Fin 6 → ℂ) :=
  { W | ∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0 }

lemma symOppNeg4_mem_negRealOrthant4 {c : ℝ} (hc : 0 < c) :
    symOppNeg4 c ∈ negRealOrthant4 := by
  intro k
  rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.neg_im, Complex.one_im, neg_zero, Complex.ofReal_im,
        Complex.neg_re, Complex.one_re, Complex.ofReal_re, true_and]
      linarith

private def m7_gramRe (W : Fin 6 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (gramMatrixOfInv4 W a b).re

private lemma m7_gramRe_symm (W : Fin 6 → ℂ) (a b : Fin 3) :
    m7_gramRe W a b = m7_gramRe W b a := by
  have hT := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M a b).re)
    (gramMatrixOfInv4_transpose W)
  simpa [m7_gramRe] using hT.symm

private lemma m7_gramMatrixOfInv4_eq_ofReal_gramRe {W : Fin 6 → ℂ}
    (hW : ∀ k : Fin 6, (W k).im = 0) :
    gramMatrixOfInv4 W = (m7_gramRe W).map Complex.ofReal := by
  ext a b
  have him : (gramMatrixOfInv4 W a b).im = 0 := by
    rcases m7_fin3_cases a with rfl | rfl | rfl <;>
      rcases m7_fin3_cases b with rfl | rfl | rfl <;>
      · simp [gramMatrixOfInv4, hW 0, hW 1, hW 2, hW 3, hW 4, hW 5]
  exact Complex.ext rfl (by simp [m7_gramRe, him])

private lemma m7_gramDet4_re_eq_det_gramRe {W : Fin 6 → ℂ}
    (hW : ∀ k : Fin 6, (W k).im = 0) :
    (gramDet4 W).re = (m7_gramRe W).det := by
  have hm : gramMatrixOfInv4 W = (m7_gramRe W).map (algebraMap ℝ ℂ) :=
    m7_gramMatrixOfInv4_eq_ofReal_gramRe hW
  have hd : gramDet4 W = (((m7_gramRe W).det : ℝ) : ℂ) := by
    change (gramMatrixOfInv4 W).det = _
    rw [hm]
    exact (RingHom.map_det (algebraMap ℝ ℂ) (m7_gramRe W)).symm
  rw [hd, Complex.ofReal_re]

private lemma m7_schur_det_eq (g : Matrix (Fin 3) (Fin 3) ℝ) (hsym : ∀ a b, g a b = g b a)
    (hg00 : g 0 0 ≠ 0) :
    g.det = g 0 0 * ((g 1 1 - g 0 1 ^ 2 / g 0 0) * (g 2 2 - g 0 2 ^ 2 / g 0 0) -
      (g 1 2 - g 0 1 * g 0 2 / g 0 0) ^ 2) := by
  rw [Matrix.det_fin_three]
  have h10 : g 1 0 = g 0 1 := hsym 1 0
  have h20 : g 2 0 = g 0 2 := hsym 2 0
  have h21 : g 2 1 = g 1 2 := hsym 2 1
  rw [h10, h20, h21]
  field_simp [hg00]
  ring

private lemma m7_spatial_diffs_of_schur_nonpos {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : ∀ a b, g a b = g b a) (hg00 : g 0 0 < 0)
    (hm11 : g 1 1 - g 0 1 ^ 2 / g 0 0 ≤ 0)
    (hm22 : g 2 2 - g 0 2 ^ 2 / g 0 0 ≤ 0)
    (hschur : 0 ≤ (g 1 1 - g 0 1 ^ 2 / g 0 0) * (g 2 2 - g 0 2 ^ 2 / g 0 0) -
      (g 1 2 - g 0 1 * g 0 2 / g 0 0) ^ 2) :
    ∃ d : Fin 3 → Fin 4 → ℝ, ∀ a b : Fin 3, minkowskiInner (d a) (d b) = g a b := by
  let m11 := g 1 1 - g 0 1 ^ 2 / g 0 0
  let m22 := g 2 2 - g 0 2 ^ 2 / g 0 0
  let m12 := g 1 2 - g 0 1 * g 0 2 / g 0 0
  let r00 : ℝ := Real.sqrt (-g 0 0)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr (by linarith)
  have hr00_ne : r00 ≠ 0 := hr00_pos.ne'
  have hr00_sq : r00 ^ 2 = -g 0 0 := Real.sq_sqrt (by linarith)
  have hbuild : ∀ (a1 b1 b2 : ℝ),
      a1 ^ 2 = -m11 →
      b1 ^ 2 + b2 ^ 2 = -m22 →
      a1 * b1 = -m12 →
      ∃ d : Fin 3 → Fin 4 → ℝ, ∀ a b : Fin 3, minkowskiInner (d a) (d b) = g a b := by
    intro a1 b1 b2 ha1 hb12 hab
    let d0 : Fin 4 → ℝ := ![0, r00, 0, 0]
    let d1 : Fin 4 → ℝ := ![0, -g 0 1 / r00, a1, 0]
    let d2 : Fin 4 → ℝ := ![0, -g 0 2 / r00, b1, b2]
    refine ⟨![d0, d1, d2], fun a b => ?_⟩
    rcases m7_fin3_cases a with rfl | rfl | rfl <;>
      rcases m7_fin3_cases b with rfl | rfl | rfl
    · simp only [d0, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linarith [hr00_sq]
    · simp only [d0, d1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc 0 * 0 - r00 * (-g 0 1 / r00) - 0 * a1 - 0 * 0 = g 0 1 * (r00 / r00) := by ring
        _ = g 0 1 := by rw [div_self hr00_ne, mul_one]
    · simp only [d0, d2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc 0 * 0 - r00 * (-g 0 2 / r00) - 0 * b1 - 0 * b2 = g 0 2 * (r00 / r00) := by ring
        _ = g 0 2 := by rw [div_self hr00_ne, mul_one]
    · simp only [d0, d1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hsym 1 0]
      calc 0 * 0 - -g 0 1 / r00 * r00 - a1 * 0 - 0 * 0 = g 0 1 * (r00 / r00) := by ring
        _ = g 0 1 := by rw [div_self hr00_ne, mul_one]
    · simp only [d1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hsq : (-g 0 1 / r00) * (-g 0 1 / r00) = -g 0 1 ^ 2 / g 0 0 := by
        calc (-g 0 1 / r00) * (-g 0 1 / r00) = g 0 1 ^ 2 / r00 ^ 2 := by ring
          _ = g 0 1 ^ 2 / (-g 0 0) := by rw [hr00_sq]
          _ = -g 0 1 ^ 2 / g 0 0 := by ring
      rw [hsq]
      have ha1_mul : a1 * a1 = a1 ^ 2 := by ring
      rw [ha1_mul, ha1]
      dsimp [m11]; ring
    · simp only [d1, d2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hpr : (-g 0 1 / r00) * (-g 0 2 / r00) = -(g 0 1 * g 0 2 / g 0 0) := by
        calc (-g 0 1 / r00) * (-g 0 2 / r00) = (g 0 1 * g 0 2) / r00 ^ 2 := by ring
          _ = (g 0 1 * g 0 2) / (-g 0 0) := by rw [hr00_sq]
          _ = -(g 0 1 * g 0 2 / g 0 0) := by ring
      rw [hpr, hab]
      dsimp [m12]; ring
    · simp only [d0, d2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hsym 2 0]
      calc 0 * 0 - -g 0 2 / r00 * r00 - b1 * 0 - b2 * 0 = g 0 2 * (r00 / r00) := by ring
        _ = g 0 2 := by rw [div_self hr00_ne, mul_one]
    · simp only [d1, d2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hpr : (-g 0 2 / r00) * (-g 0 1 / r00) = -(g 0 1 * g 0 2 / g 0 0) := by
        calc (-g 0 2 / r00) * (-g 0 1 / r00) = (g 0 1 * g 0 2) / r00 ^ 2 := by ring
          _ = (g 0 1 * g 0 2) / (-g 0 0) := by rw [hr00_sq]
          _ = -(g 0 1 * g 0 2 / g 0 0) := by ring
      rw [hsym 2 1, hpr]
      have hab' : b1 * a1 = -m12 := by linarith
      rw [hab']
      dsimp [m12]; ring
    · simp only [d2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hsq : (-g 0 2 / r00) * (-g 0 2 / r00) = -g 0 2 ^ 2 / g 0 0 := by
        calc (-g 0 2 / r00) * (-g 0 2 / r00) = g 0 2 ^ 2 / r00 ^ 2 := by ring
          _ = g 0 2 ^ 2 / (-g 0 0) := by rw [hr00_sq]
          _ = -g 0 2 ^ 2 / g 0 0 := by ring
      rw [hsq]
      have hb_mul : b1 * b1 + b2 * b2 = b1 ^ 2 + b2 ^ 2 := by ring
      have hb_sq : b1 * b1 + b2 * b2 = -m22 := by linarith [hb_mul, hb12]
      have hdiv : -g 0 2 ^ 2 / g 0 0 = -(g 0 2 ^ 2 / g 0 0) := neg_div _ _
      dsimp [m22] at hb_sq
      linarith [hdiv, hb_sq]
  rcases eq_or_lt_of_le hm11 with hm11_zero | hm11_neg
  · have hm12_zero : m12 = 0 := by
      change 0 ≤ m11 * m22 - m12 ^ 2 at hschur
      have h1 : m11 = 0 := hm11_zero
      rw [h1, zero_mul, zero_sub] at hschur
      have hsq0 : m12 ^ 2 = 0 := by nlinarith [sq_nonneg m12]
      exact sq_eq_zero_iff.mp hsq0
    refine hbuild 0 0 (Real.sqrt (-m22)) (by dsimp [m11]; rw [hm11_zero]; norm_num)
      (by simp [Real.sq_sqrt (by linarith : 0 ≤ -m22)]) (by simp [hm12_zero])
  · let a1 : ℝ := Real.sqrt (-m11)
    have ha1_pos : 0 < a1 := Real.sqrt_pos.mpr (by linarith)
    have ha1_sq : a1 ^ 2 = -m11 := Real.sq_sqrt (by linarith)
    let b1 : ℝ := -m12 / a1
    have hb2_nonneg : 0 ≤ -m22 - b1 ^ 2 := by
      have hid : a1 ^ 2 * (-m22 - b1 ^ 2) = m11 * m22 - m12 ^ 2 := by
        dsimp [b1]
        field_simp [ha1_pos.ne']
        rw [ha1_sq]
        ring
      have ha1_sq_pos : 0 < a1 ^ 2 := sq_pos_of_pos ha1_pos
      nlinarith
    let b2 : ℝ := Real.sqrt (-m22 - b1 ^ 2)
    refine hbuild a1 b1 b2 ha1_sq ?_ ?_
    · rw [Real.sq_sqrt hb2_nonneg]; ring
    · dsimp [b1]; field_simp [ha1_pos.ne']

private lemma m7_timelike_diffs_of_schur_nonneg {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : ∀ a b, g a b = g b a) (hg00 : g 0 0 < 0)
    (hpos : 0 < g 1 1 - g 0 1 ^ 2 / g 0 0 ∨ 0 < g 2 2 - g 0 2 ^ 2 / g 0 0)
    (hschur : 0 ≤ (g 1 1 - g 0 1 ^ 2 / g 0 0) * (g 2 2 - g 0 2 ^ 2 / g 0 0) -
      (g 1 2 - g 0 1 * g 0 2 / g 0 0) ^ 2) :
    ∃ y : Fin 3 → Fin 4 → ℝ, ∀ a b : Fin 3, minkowskiInner (y a) (y b) = -g a b := by
  let m11 := g 1 1 - g 0 1 ^ 2 / g 0 0
  let m22 := g 2 2 - g 0 2 ^ 2 / g 0 0
  let m12 := g 1 2 - g 0 1 * g 0 2 / g 0 0
  have hm_nonneg : 0 ≤ m11 ∧ 0 ≤ m22 := by
    rcases hpos with h1 | h2
    · exact ⟨h1.le, by nlinarith [sq_nonneg m12]⟩
    · exact ⟨by nlinarith [sq_nonneg m12], h2.le⟩
  let r00 : ℝ := Real.sqrt (-g 0 0)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr (by linarith)
  have hr00_ne : r00 ≠ 0 := hr00_pos.ne'
  have hr00_sq : r00 ^ 2 = -g 0 0 := Real.sq_sqrt (by linarith)
  have hbuild : ∀ (a1 b1 b2 : ℝ),
      a1 ^ 2 = m11 →
      b1 ^ 2 + b2 ^ 2 = m22 →
      a1 * b1 = m12 →
      ∃ y : Fin 3 → Fin 4 → ℝ, ∀ a b : Fin 3, minkowskiInner (y a) (y b) = -g a b := by
    intro a1 b1 b2 ha1 hb12 hab
    let y0 : Fin 4 → ℝ := ![r00, 0, 0, 0]
    let y1 : Fin 4 → ℝ := ![-g 0 1 / r00, a1, 0, 0]
    let y2 : Fin 4 → ℝ := ![-g 0 2 / r00, b1, b2, 0]
    refine ⟨![y0, y1, y2], fun a b => ?_⟩
    rcases m7_fin3_cases a with rfl | rfl | rfl <;>
      rcases m7_fin3_cases b with rfl | rfl | rfl
    · simp only [y0, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linarith [hr00_sq]
    · simp only [y0, y1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc r00 * (-g 0 1 / r00) - 0 * a1 - 0 * 0 - 0 * 0 = -g 0 1 * (r00 / r00) := by ring
        _ = -g 0 1 := by rw [div_self hr00_ne, mul_one]
    · simp only [y0, y2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc r00 * (-g 0 2 / r00) - 0 * b1 - 0 * b2 - 0 * 0 = -g 0 2 * (r00 / r00) := by ring
        _ = -g 0 2 := by rw [div_self hr00_ne, mul_one]
    · simp only [y0, y1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hsym 1 0]
      calc (-g 0 1 / r00) * r00 - a1 * 0 - 0 * 0 - 0 * 0 = -g 0 1 * (r00 / r00) := by ring
        _ = -g 0 1 := by rw [div_self hr00_ne, mul_one]
    · simp only [y1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hsq : (-g 0 1 / r00) * (-g 0 1 / r00) = -g 0 1 ^ 2 / g 0 0 := by
        calc (-g 0 1 / r00) * (-g 0 1 / r00) = g 0 1 ^ 2 / r00 ^ 2 := by ring
          _ = g 0 1 ^ 2 / (-g 0 0) := by rw [hr00_sq]
          _ = -g 0 1 ^ 2 / g 0 0 := by ring
      rw [hsq]
      have ha1_mul : a1 * a1 = a1 ^ 2 := by ring
      rw [ha1_mul, ha1]
      dsimp [m11]; ring
    · simp only [y1, y2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hpr : (-g 0 1 / r00) * (-g 0 2 / r00) = -(g 0 1 * g 0 2 / g 0 0) := by
        calc (-g 0 1 / r00) * (-g 0 2 / r00) = (g 0 1 * g 0 2) / r00 ^ 2 := by ring
          _ = (g 0 1 * g 0 2) / (-g 0 0) := by rw [hr00_sq]
          _ = -(g 0 1 * g 0 2 / g 0 0) := by ring
      rw [hpr, hab]
      dsimp [m12]; ring
    · simp only [y0, y2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hsym 2 0]
      calc (-g 0 2 / r00) * r00 - b1 * 0 - b2 * 0 - 0 * 0 = -g 0 2 * (r00 / r00) := by ring
        _ = -g 0 2 := by rw [div_self hr00_ne, mul_one]
    · simp only [y1, y2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hpr : (-g 0 2 / r00) * (-g 0 1 / r00) = -(g 0 1 * g 0 2 / g 0 0) := by
        calc (-g 0 2 / r00) * (-g 0 1 / r00) = (g 0 1 * g 0 2) / r00 ^ 2 := by ring
          _ = (g 0 1 * g 0 2) / (-g 0 0) := by rw [hr00_sq]
          _ = -(g 0 1 * g 0 2 / g 0 0) := by ring
      rw [hsym 2 1, hpr]
      have hab' : b1 * a1 = m12 := by linarith
      rw [hab']
      dsimp [m12]; ring
    · simp only [y2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hsq : (-g 0 2 / r00) * (-g 0 2 / r00) = -g 0 2 ^ 2 / g 0 0 := by
        calc (-g 0 2 / r00) * (-g 0 2 / r00) = g 0 2 ^ 2 / r00 ^ 2 := by ring
          _ = g 0 2 ^ 2 / (-g 0 0) := by rw [hr00_sq]
          _ = -g 0 2 ^ 2 / g 0 0 := by ring
      rw [hsq]
      have hb_mul : b1 * b1 + b2 * b2 = b1 ^ 2 + b2 ^ 2 := by ring
      have hb_sq : b1 * b1 + b2 * b2 = m22 := by linarith [hb_mul, hb12]
      rw [show -g 0 2 ^ 2 / g 0 0 - b1 * b1 - b2 * b2 = -g 0 2 ^ 2 / g 0 0 - (b1 * b1 + b2 *
        b2) by ring,
        hb_sq]
      dsimp [m22]; ring
  rcases eq_or_lt_of_le hm_nonneg.1 with hm11_zero | hm11_pos
  · have hm12_zero : m12 = 0 := by
      change 0 ≤ m11 * m22 - m12 ^ 2 at hschur
      have h1 : m11 = 0 := hm11_zero.symm
      rw [h1, zero_mul, zero_sub] at hschur
      have hsq0 : m12 ^ 2 = 0 := by nlinarith [sq_nonneg m12]
      exact sq_eq_zero_iff.mp hsq0
    refine hbuild 0 0 (Real.sqrt m22) (by norm_num; exact hm11_zero)
      (by simp [Real.sq_sqrt hm_nonneg.2]) (by simp [hm12_zero])
  · let a1 : ℝ := Real.sqrt m11
    have ha1_pos : 0 < a1 := Real.sqrt_pos.mpr hm11_pos
    have ha1_sq : a1 ^ 2 = m11 := Real.sq_sqrt hm11_pos.le
    let b1 : ℝ := m12 / a1
    have hb2_nonneg : 0 ≤ m22 - b1 ^ 2 := by
      have hid : a1 ^ 2 * (m22 - b1 ^ 2) = m11 * m22 - m12 ^ 2 := by
        dsimp [b1]
        field_simp [ha1_pos.ne']
        rw [ha1_sq]
        ring
      have ha1_sq_pos : 0 < a1 ^ 2 := sq_pos_of_pos ha1_pos
      nlinarith
    let b2 : ℝ := Real.sqrt (m22 - b1 ^ 2)
    refine hbuild a1 b1 b2 ha1_sq ?_ ?_
    · rw [Real.sq_sqrt hb2_nonneg]; ring
    · dsimp [b1]; field_simp [ha1_pos.ne']

private lemma m7_strict_desc_sort_fin4 (f : Fin 4 → ℝ) (hinj : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i j : Fin 4, i < j → f (π j) < f (π i) := by
  let S : Finset ℝ := Finset.univ.image f
  have hcard : S.card = 4 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  let e : Fin 4 ↪o ℝ := S.orderEmbOfFin hcard
  have hex : ∀ k : Fin 4, ∃ a : Fin 4, f a = e (Fin.rev k) := by
    intro k
    have hmem : e (Fin.rev k) ∈ S := Finset.orderEmbOfFin_mem S hcard (Fin.rev k)
    exact Finset.mem_image.mp hmem |>.imp fun a ha => ha.2
  choose ψ hψ using hex
  have hψ_inj : Function.Injective ψ := by
    intro k₁ k₂ heq
    have he := hψ k₁ |>.symm.trans (congrArg f heq |>.trans (hψ k₂))
    exact Fin.rev_injective (e.injective he)
  have hψ_bij : Function.Bijective ψ := (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj,
    rfl⟩
  refine ⟨Equiv.ofBijective ψ hψ_bij, fun i j hij => ?_⟩
  change f (ψ j) < f (ψ i)
  rw [hψ j, hψ i]
  exact e.strictMono (Fin.rev_lt_rev.mpr hij)

private lemma m7_gramMatrixOfInv4_injective : Function.Injective gramMatrixOfInv4 := by
  intro W₁ W₂ h
  have h00 : W₁ 0 = W₂ 0 := by simpa [gramMatrixOfInv4] using congrFun (congrFun h 0) 0
  have h11 : W₁ 1 = W₂ 1 := by simpa [gramMatrixOfInv4] using congrFun (congrFun h 1) 1
  have h22 : W₁ 2 = W₂ 2 := by simpa [gramMatrixOfInv4] using congrFun (congrFun h 2) 2
  have h01 : (W₁ 3 - W₁ 0 - W₁ 1) / 2 = (W₂ 3 - W₂ 0 - W₂ 1) / 2 := by
    simpa [gramMatrixOfInv4] using congrFun (congrFun h 0) 1
  have h12 : (W₁ 4 - W₁ 1 - W₁ 2) / 2 = (W₂ 4 - W₂ 1 - W₂ 2) / 2 := by
    simpa [gramMatrixOfInv4] using congrFun (congrFun h 1) 2
  have h02 : (W₁ 5 - W₁ 3 - W₁ 4 + W₁ 1) / 2 = (W₂ 5 - W₂ 3 - W₂ 4 + W₂ 1) / 2 := by
    simpa [gramMatrixOfInv4] using congrFun (congrFun h 0) 2
  have h3 : W₁ 3 = W₂ 3 := by linear_combination 2 * h01 + h00 + h11
  have h4 : W₁ 4 = W₂ 4 := by linear_combination 2 * h12 + h11 + h22
  have h5 : W₁ 5 = W₂ 5 := by linear_combination 2 * h02 + h3 + h4 - h11
  ext k
  rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma m7_complexMinkowskiSq_coeReal (u : Fin 4 → ℝ) :
    complexMinkowskiSq (fun μ => (u μ : ℂ)) = ((minkowskiInner u u : ℝ) : ℂ) := by
  simp only [complexMinkowskiSq_explicit, minkowskiInner_explicit, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

private lemma m7_complexMinkowskiBilin_coeReal (u v : Fin 4 → ℝ) :
    complexMinkowskiBilin (fun μ => (u μ : ℂ)) (fun μ => (v μ : ℂ)) =
      ((minkowskiInner u v : ℝ) : ℂ) := by
  simp only [m7_complexMinkowskiBilin_explicit, minkowskiInner_explicit, Complex.ofReal_sub,
    Complex.ofReal_mul]

private lemma m7_diffs_realCfg_eq (d : Fin 3 → Fin 4 → ℝ) :
    let x : Fin 4 → Fin 4 → ℝ := ![d 0 + d 1 + d 2, d 1 + d 2, d 2, 0]
    (∀ a : Fin 3, diffTuple4 (coeReal 4 x) a = fun μ => (d a μ : ℂ)) := by
  intro x a
  ext μ
  rcases m7_fin3_cases a with rfl | rfl | rfl <;>
    simp [x, diffTuple4, coeReal]

theorem negRealOrthant4_mem_PET4_of_gramDet_le_zero {W : Fin 6 → ℂ}
    (hW : W ∈ negRealOrthant4) (hdet : (gramDet4 W).re ≤ 0) :
    W ∈ invariantPermutedTube4 := by
  let g := m7_gramRe W
  have hg00 : g 0 0 < 0 := by simpa [g, m7_gramRe, gramMatrixOfInv4] using (hW 0).2
  have hg_det : g.det ≤ 0 := by
    rw [← m7_gramDet4_re_eq_det_gramRe (fun k => (hW k).1)]
    exact hdet
  have hschur_nn : 0 ≤ (g 1 1 - g 0 1 ^ 2 / g 0 0) * (g 2 2 - g 0 2 ^ 2 / g 0 0) -
      (g 1 2 - g 0 1 * g 0 2 / g 0 0) ^ 2 := by
    rw [m7_schur_det_eq g (m7_gramRe_symm W) hg00.ne] at hg_det
    nlinarith [hg00]
  by_cases hcase : g 1 1 - g 0 1 ^ 2 / g 0 0 ≤ 0 ∧ g 2 2 - g 0 2 ^ 2 / g 0 0 ≤ 0
  · obtain ⟨d, hd_gram⟩ :=
      m7_spatial_diffs_of_schur_nonpos (m7_gramRe_symm W) hg00 hcase.1 hcase.2 hschur_nn
    let x : Fin 4 → Fin 4 → ℝ := ![d 0 + d 1 + d 2, d 1 + d 2, d 2, 0]
    have hinv_eq : invariantMap4 (coeReal 4 x) = W := by
      refine m7_gramMatrixOfInv4_injective ?_
      rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4,
        m7_gramMatrixOfInv4_eq_ofReal_gramRe (fun k => (hW k).1)]
      ext a b
      change complexMinkowskiBilin (diffTuple4 (coeReal 4 x) a) (diffTuple4 (coeReal 4 x) b) =
        ((g a b : ℝ) : ℂ)
      rw [m7_diffs_realCfg_eq d a, m7_diffs_realCfg_eq d b, m7_complexMinkowskiBilin_coeReal,
        hd_gram a b]
    have hx_sp : x ∈ totallySpacelike4 := by
      intro i j hij
      have him : (invariantMap4 (coeReal 4 x) (pairIdx4 i j)).im = 0 ∧
          (invariantMap4 (coeReal 4 x) (pairIdx4 i j)).re < 0 := by
        rw [hinv_eq]
        exact hW (pairIdx4 i j)
      have hsq : invariantMap4 (coeReal 4 x) (pairIdx4 i j) =
          ((minkowskiInner (x i - x j) (x i - x j) : ℝ) : ℂ) := by
        rw [m7_invariantMap4_pairIdx4 (coeReal 4 x) hij]
        have hsub : coeReal 4 x i - coeReal 4 x j = fun μ => ((x i μ - x j μ : ℝ) : ℂ) := by
          ext μ; simp [coeReal]
        rw [hsub, m7_complexMinkowskiSq_coeReal]; rfl
      rw [hsq, Complex.ofReal_re] at him
      exact him.2
    have hdet_x : (gramDet4 (invariantMap4 (coeReal 4 x))).re ≤ 0 := by
      rw [hinv_eq]; exact hdet
    rw [← hinv_eq]
    exact (totallySpacelike4_gramDet_classification.1 x hx_sp hdet_x).2
  · have hpos : 0 < g 1 1 - g 0 1 ^ 2 / g 0 0 ∨ 0 < g 2 2 - g 0 2 ^ 2 / g 0 0 := by
      by_contra hn
      push Not at hn
      exact hcase hn
    obtain ⟨y, hy_gram⟩ :=
      m7_timelike_diffs_of_schur_nonneg (m7_gramRe_symm W) hg00 hpos hschur_nn
    let p : Fin 4 → Fin 4 → ℝ := ![y 0 + y 1 + y 2, y 1 + y 2, y 2, 0]
    let z0 : Fin 4 → Fin 4 → ℂ := fun i μ => -Complex.I * (p i μ : ℂ)
    have hz0_inv : invariantMap4 z0 = W := by
      refine m7_gramMatrixOfInv4_injective ?_
      rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4,
        m7_gramMatrixOfInv4_eq_ofReal_gramRe (fun k => (hW k).1)]
      ext a b
      have hdiff_z : ∀ c : Fin 3, diffTuple4 z0 c = fun μ => (-Complex.I) * (y c μ : ℂ) := by
        intro c; ext μ
        rcases m7_fin3_cases c with rfl | rfl | rfl
        · simp only [z0, p, diffTuple4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.sub_apply, Pi.add_apply, Complex.ofReal_add]
          ring
        · simp only [z0, p, diffTuple4, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Complex.ofReal_add]
          ring
        · simp [z0, p, diffTuple4]
      change complexMinkowskiBilin (diffTuple4 z0 a) (diffTuple4 z0 b) = ((g a b : ℝ) : ℂ)
      rw [hdiff_z a, hdiff_z b]
      have hlin : complexMinkowskiBilin (fun μ => -Complex.I * (y a μ : ℂ))
          (fun μ => -Complex.I * (y b μ : ℂ)) =
          (-Complex.I) * (-Complex.I) *
            complexMinkowskiBilin (fun μ => (y a μ : ℂ)) (fun μ => (y b μ : ℂ)) := by
        simp only [m7_complexMinkowskiBilin_explicit]; ring
      rw [hlin, m7_complexMinkowskiBilin_coeReal, hy_gram a b]
      have hi2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
        calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq
      rw [hi2]
      push_cast; ring
    have hp_pos : ∀ {i j : Fin 4}, i ≠ j → 0 < minkowskiInner (p i - p j) (p i - p j) := by
      intro i j hij
      have hsq : invariantMap4 z0 (pairIdx4 i j) =
          -((minkowskiInner (p i - p j) (p i - p j) : ℝ) : ℂ) := by
        rw [m7_invariantMap4_pairIdx4 z0 hij]
        have hsub : z0 i - z0 j = fun μ => -Complex.I * ((p i μ - p j μ : ℝ) : ℂ) := by
          ext μ; simp [z0]; ring
        have hsub' : z0 i - z0 j = fun μ => -Complex.I * (((p i - p j) μ : ℝ) : ℂ) := by
          simpa [Pi.sub_apply] using hsub
        rw [hsub']
        have hlin : complexMinkowskiSq (fun μ => -Complex.I * (((p i - p j) μ : ℝ) : ℂ)) =
            (-Complex.I) ^ 2 * complexMinkowskiSq (fun μ => (((p i - p j) μ : ℝ) : ℂ)) := by
          simp only [complexMinkowskiSq_explicit]; ring
        rw [hlin, m7_complexMinkowskiSq_coeReal]
        have hi2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by
          calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
            _ = -1 := Complex.I_sq
        rw [hi2]; ring
      have hre : (invariantMap4 z0 (pairIdx4 i j)).re < 0 := by
        rw [hz0_inv]; exact (hW (pairIdx4 i j)).2
      rw [hsq, Complex.neg_re, Complex.ofReal_re] at hre
      linarith
    have htime_inj : Function.Injective (fun i => p i 0) := by
      intro i j heq
      by_contra hij
      have hpos_ij := hp_pos hij
      rw [minkowskiInner_explicit] at hpos_ij
      have h0 : p i 0 - p j 0 = 0 := by simp [heq]
      simp only [Pi.sub_apply, h0] at hpos_ij
      nlinarith [sq_nonneg (p i 1 - p j 1), sq_nonneg (p i 2 - p j 2), sq_nonneg (p i 3 - p j 3)]
    obtain ⟨π, hπ⟩ := m7_strict_desc_sort_fin4 (fun i => p i 0) htime_inj
    have hz_ft : (z0 ∘ π) ∈ forward_tube_n 4 := by
      intro i hi
      have h_lt : (i : Fin 4) < ⟨i.val + 1, hi⟩ := Nat.lt_succ_self i.val
      have h_time : 0 < (p (π i) - p (π ⟨i.val + 1, hi⟩)) 0 := by
        change 0 < p (π i) 0 - p (π ⟨i.val + 1, hi⟩) 0
        linarith [hπ i ⟨i.val + 1, hi⟩ h_lt]
      have h_ne : π i ≠ π ⟨i.val + 1, hi⟩ := fun heq => h_lt.ne (π.injective heq)
      have h_im : (fun μ => -((z0 (π i) - z0 (π ⟨i.val + 1, hi⟩)) μ).im) =
          p (π i) - p (π ⟨i.val + 1, hi⟩) := by
        ext μ
        simp only [z0, Pi.sub_apply, neg_mul, Complex.sub_im, Complex.neg_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, one_mul, zero_add]
        ring
      change (fun μ => -(((z0 ∘ π) i - (z0 ∘ π) ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
      simp only [Function.comp_apply]
      rw [h_im]
      exact ⟨h_time, hp_pos h_ne⟩
    have hpet_perm : permInv4 π W ∈ invariantExtendedTube4 := by
      rw [← hz0_inv, ← invariantMap4_perm, invariantExtendedTube4_eq_image_forward_tube]
      exact ⟨z0 ∘ π, hz_ft, rfl⟩
    rw [invariantPermutedTube4_eq_union_perm]
    exact Set.mem_iUnion.mpr ⟨π, hpet_perm⟩

theorem negRealOrthant4_subset_m4RealSpacelikeDomain4 :
    negRealOrthant4 ⊆ m4RealSpacelikeDomain4 := by
  intro W hW
  by_cases hdet : 0 < (gramDet4 W).re
  · exact realSpacelikeInv4_subset_m4RealSpacelikeDomain4
      (totallySpacelike4_gramDet_classification.2.1 W hW hdet)
  · exact Or.inl (negRealOrthant4_mem_PET4_of_gramDet_le_zero hW (not_lt.mp hdet))

theorem negRealOrthant4_subset_m4InvExtDomain4 :
    negRealOrthant4 ⊆ m4InvExtDomain4 :=
  negRealOrthant4_subset_m4RealSpacelikeDomain4.trans (fun _ h => Or.inl h)

def s1Phase4 (θ : ℝ) : Fin 6 → ℂ :=
  fun _ => -Complex.exp ((θ : ℂ) * Complex.I)

lemma s1Phase4_permInv4 (π : Equiv.Perm (Fin 4)) (θ : ℝ) :
    permInv4 π (s1Phase4 θ) = s1Phase4 θ := by
  ext k; rfl

lemma s1Phase4_conjInv4 (θ : ℝ) :
    conjInv4 (s1Phase4 θ) = s1Phase4 (-θ) := by
  ext k
  simp only [conjInv4, conjVecC, s1Phase4, map_neg, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

lemma gramDet4_s1Phase4 (θ : ℝ) :
    gramDet4 (s1Phase4 θ) = -(Complex.exp ((3 * θ : ℝ) * Complex.I)) / 2 := by
  dsimp [gramDet4]
  rw [Matrix.det_fin_three]
  simp only [gramMatrixOfInv4, s1Phase4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h3 : Complex.exp ((θ : ℂ) * Complex.I) ^ 3 = Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) :=
    by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← h3]
  ring

lemma gramDet4_s1Phase4_ne_zero (θ : ℝ) : gramDet4 (s1Phase4 θ) ≠ 0 := by
  rw [gramDet4_s1Phase4]
  exact div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) two_ne_zero

lemma s1Phase4_mem_cutDomain_iff {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    s1Phase4 θ ∈ invariantCutDomain4 ↔ θ ≠ Real.pi := by
  constructor
  · intro hcut hpi
    subst hpi
    refine hcut 0 ⟨?_, ?_⟩
    · simp [s1Phase4, Complex.exp_pi_mul_I]
    · simp [s1Phase4, Complex.exp_pi_mul_I]
  · intro hne k ⟨him, hre⟩
    dsimp [s1Phase4] at him hre
    simp only [Complex.exp_ofReal_mul_I_im, neg_eq_zero] at him
    simp only [Complex.exp_ofReal_mul_I_re] at hre
    have hcos_neg : Real.cos θ ≤ 0 := by linarith
    have hsin0 : Real.sin θ = 0 := him
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin0 with hc1 | hc1
    · linarith
    · have hpi : θ = Real.pi := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hsin_sq : Real.cos (θ / 2) = 0 := by
            have hd := Real.cos_two_mul (θ / 2)
            rw [show (2 : ℝ) * (θ / 2) = θ by ring] at hd
            nlinarith
          have hpos_cos : 0 < Real.cos (θ / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          linarith
        · linarith
      exact hne hpi

private def s1G0 : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1
  | 0, 1 => -1 / 2
  | 1, 0 => -1 / 2
  | 1, 1 => 1
  | 1, 2 => -1 / 2
  | 2, 1 => -1 / 2
  | 2, 2 => 1
  | _, _ => 0

private lemma s1Phase4_gramRe_entry (θ : ℝ) (a b : Fin 3) :
    (gramMatrixOfInv4 (s1Phase4 θ) a b).re = -(Real.cos θ * s1G0 a b) ∧
    (gramMatrixOfInv4 (s1Phase4 θ) a b).im = -(Real.sin θ * s1G0 a b) := by
  rcases m7_fin3_cases a with rfl | rfl | rfl <;>
    rcases m7_fin3_cases b with rfl | rfl | rfl <;>
    · simp only [gramMatrixOfInv4, s1Phase4, s1G0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
        Complex.neg_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.add_im,
        Complex.div_ofNat_im, Complex.neg_im, Complex.exp_ofReal_mul_I_im]
      constructor <;> ring

theorem s1Phase4_mem_invariantPermutedTube4_of_cos_gt {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) (hcos : (4 / 5 : ℝ) < Real.cos θ) :
    s1Phase4 θ ∈ invariantPermutedTube4 := by
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_sq_lt : Real.sin (θ / 2) ^ 2 < 1 / 10 := by
    have hd := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at hd
    linarith
  have hcos_sq_gt_9sin : 9 * Real.sin (θ / 2) ^ 2 < Real.cos (θ / 2) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  let s : ℝ := 1 / Real.sqrt 10
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 10 := by
    dsimp [s]; rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let r5 : ℝ := Real.sqrt 5
  have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let A0 : Fin 4 → ℝ := ![0, -2 * s, r5 * s, 0]
  let A1 : Fin 4 → ℝ := ![0, 3 * s, 0, 0]
  let A2 : Fin 4 → ℝ := ![0, -2 * s, -r5 * s, 0]
  let B : Fin 4 → ℝ := ![s, 0, 0, 0]
  let A : Fin 3 → Fin 4 → ℝ := ![A0, A1, A2]
  have hAA : ∀ a b : Fin 3, minkowskiInner (A a) (A b) - minkowskiInner B B = -s1G0 a b := by
    intro a b
    have hs2 : s * s = 1 / 10 := by rw [← sq]; exact hs_sq
    have hrs : r5 * s * (r5 * s) = 1 / 2 := by nlinarith [hr5_sq, hs_sq]
    rcases m7_fin3_cases a with rfl | rfl | rfl <;>
      rcases m7_fin3_cases b with rfl | rfl | rfl <;>
      · simp only [A, A0, A1, A2, B, s1G0, minkowskiInner_explicit,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hs2, hrs]
  have hAB : ∀ a : Fin 3, minkowskiInner (A a) B = 0 := by
    intro a
    rcases m7_fin3_cases a with rfl | rfl | rfl <;>
      simp [A, A0, A1, A2, B, minkowskiInner_explicit]
  have hA_sq_all : ∀ c : Fin 3, minkowskiInner (A c) (A c) = -(9 / 10 : ℝ) := by
    have h2 : s * s = 1 / 10 := by rw [← sq]; exact hs_sq
    have h1 : r5 * s * (r5 * s) = 1 / 2 := by
      rw [show r5 * s * (r5 * s) = r5 ^ 2 * s ^ 2 by ring, hr5_sq, hs_sq]
      norm_num
    intro c
    rcases m7_fin3_cases c with rfl | rfl | rfl
    · simp only [A, A0, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [show (0 : ℝ) * 0 - (-2 * s) * (-2 * s) - (r5 * s) * (r5 * s) - 0 * 0 =
        -(4 * (s * s) + r5 * s * (r5 * s)) by ring, h2, h1]
      norm_num
    · simp only [A, A1, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [show (0 : ℝ) * 0 - (3 * s) * (3 * s) - 0 * 0 - 0 * 0 = -(9 * (s * s)) by ring, h2]
      norm_num
    · simp only [A, A2, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [show (0 : ℝ) * 0 - (-2 * s) * (-2 * s) - (-r5 * s) * (-r5 * s) - 0 * 0 =
        -(4 * (s * s) + r5 * s * (r5 * s)) by ring, h2, h1]
      norm_num
  let e_h : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  let d_c : Fin 3 → Fin 4 → ℂ := fun a μ =>
    e_h * (((A a μ : ℝ) : ℂ) - Complex.I * ((B μ : ℝ) : ℂ))
  let z : Fin 4 → Fin 4 → ℂ := ![d_c 0 + d_c 1 + d_c 2, d_c 1 + d_c 2, d_c 2, 0]
  have hz_ft : z ∈ forward_tube_n 4 := by
    have hz0 : z 0 - z 1 = d_c 0 := by
      ext μ
      simp only [z, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hz1 : z 1 - z 2 = d_c 1 := by
      ext μ
      simp only [z, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hz2 : z 2 - z 3 = d_c 2 := by
      ext μ
      simp [z]
    intro i hi
    have hi_lt3 : i.val < 3 := by omega
    let a : Fin 3 := ⟨i.val, hi_lt3⟩
    have hd_eq : z i - z ⟨i.val + 1, hi⟩ = d_c a := by
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · simpa [a] using hz0
      · simpa [a] using hz1
      · simpa [a] using hz2
    have him_eq : (fun μ => -((z i - z ⟨i.val + 1, hi⟩) μ).im) =
        Real.sin (θ / 2) • (-A a) + Real.cos (θ / 2) • B := by
      have heh_re : e_h.re = Real.cos (θ / 2) := by
        simpa [e_h] using (Complex.exp_ofReal_mul_I_re (θ / 2))
      have heh_im : e_h.im = Real.sin (θ / 2) := by
        simpa [e_h] using (Complex.exp_ofReal_mul_I_im (θ / 2))
      ext μ
      rw [hd_eq]
      simp only [d_c, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        heh_re, heh_im, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    change (fun μ => -((z i - z ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
    rw [him_eq]
    have h0_comp : (Real.sin (θ / 2) • (-A a) + Real.cos (θ / 2) • B) 0 =
        Real.cos (θ / 2) * s := by
      have hA0 : A a 0 = 0 := by
        rcases m7_fin3_cases a with ha | ha | ha <;> rw [ha] <;> simp [A, A0, A1, A2]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, B, hA0,
        Matrix.cons_val_zero]
      ring
    refine ⟨?_, ?_⟩
    · rw [h0_comp]
      exact mul_pos hcos_half_pos hs_pos
    · have hA_sq : minkowskiInner (A a) (A a) = -(9 / 10 : ℝ) := hA_sq_all a
      have hBB : minkowskiInner B B = (1 / 10 : ℝ) := by
        simp only [B, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [show s * s - 0 * 0 - 0 * 0 - 0 * 0 = s * s by ring,
          show s * s = s ^ 2 by ring, hs_sq]
      have hAB0 := hAB a
      have hexp : minkowskiInner (Real.sin (θ / 2) • (-A a) + Real.cos (θ / 2) • B)
          (Real.sin (θ / 2) • (-A a) + Real.cos (θ / 2) • B) =
          Real.sin (θ / 2) ^ 2 * minkowskiInner (A a) (A a) -
          2 * Real.sin (θ / 2) * Real.cos (θ / 2) * minkowskiInner (A a) B +
          Real.cos (θ / 2) ^ 2 * minkowskiInner B B := by
        simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      rw [hexp, hA_sq, hAB0, hBB]
      linarith [hcos_sq_gt_9sin]
  have hz_inv : invariantMap4 z = s1Phase4 θ := by
    refine m7_gramMatrixOfInv4_injective ?_
    rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]
    ext a b
    have hdiff_c : ∀ c : Fin 3, diffTuple4 z c = d_c c := by
      intro c; ext μ
      rcases m7_fin3_cases c with rfl | rfl | rfl <;> simp [z, diffTuple4]
    change complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) =
      gramMatrixOfInv4 (s1Phase4 θ) a b
    rw [hdiff_c a, hdiff_c b]
    have hlin : complexMinkowskiBilin (d_c a) (d_c b) =
        e_h ^ 2 * complexMinkowskiBilin
          (fun μ => ((A a μ : ℝ) : ℂ) - Complex.I * ((B μ : ℝ) : ℂ))
          (fun μ => ((A b μ : ℝ) : ℂ) - Complex.I * ((B μ : ℝ) : ℂ)) := by
      simp only [d_c, m7_complexMinkowskiBilin_explicit]
      ring
    have he2 : e_h ^ 2 = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [e_h]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hbil : complexMinkowskiBilin
        (fun μ => ((A a μ : ℝ) : ℂ) - Complex.I * ((B μ : ℝ) : ℂ))
        (fun μ => ((A b μ : ℝ) : ℂ) - Complex.I * ((B μ : ℝ) : ℂ)) =
        (((minkowskiInner (A a) (A b) - minkowskiInner B B : ℝ) : ℂ) -
          Complex.I * (((minkowskiInner (A a) B + minkowskiInner (A b) B : ℝ) : ℂ))) := by
      simp only [m7_complexMinkowskiBilin_explicit, minkowskiInner_explicit,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      calc (((A a 0 : ℂ) - Complex.I * (B 0 : ℂ)) * ((A b 0 : ℂ) - Complex.I * (B 0 : ℂ)) -
            ((A a 1 : ℂ) - Complex.I * (B 1 : ℂ)) * ((A b 1 : ℂ) - Complex.I * (B 1 : ℂ)) -
            ((A a 2 : ℂ) - Complex.I * (B 2 : ℂ)) * ((A b 2 : ℂ) - Complex.I * (B 2 : ℂ)) -
            ((A a 3 : ℂ) - Complex.I * (B 3 : ℂ)) * ((A b 3 : ℂ) - Complex.I * (B 3 : ℂ)))
          = ((A a 0 : ℂ) * (A b 0 : ℂ) - (A a 1 : ℂ) * (A b 1 : ℂ) -
              (A a 2 : ℂ) * (A b 2 : ℂ) - (A a 3 : ℂ) * (A b 3 : ℂ)) +
            Complex.I ^ 2 * ((B 0 : ℂ) * (B 0 : ℂ) - (B 1 : ℂ) * (B 1 : ℂ) -
              (B 2 : ℂ) * (B 2 : ℂ) - (B 3 : ℂ) * (B 3 : ℂ)) -
            Complex.I * (((A a 0 : ℂ) * (B 0 : ℂ) - (A a 1 : ℂ) * (B 1 : ℂ) -
              (A a 2 : ℂ) * (B 2 : ℂ) - (A a 3 : ℂ) * (B 3 : ℂ)) +
              ((A b 0 : ℂ) * (B 0 : ℂ) - (A b 1 : ℂ) * (B 1 : ℂ) -
              (A b 2 : ℂ) * (B 2 : ℂ) - (A b 3 : ℂ) * (B 3 : ℂ))) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hlin, he2, hbil, hAA a b, hAB a, hAB b]
    simp only [add_zero, Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_neg]
    rcases m7_fin3_cases a with rfl | rfl | rfl <;>
      rcases m7_fin3_cases b with rfl | rfl | rfl <;>
      · simp [gramMatrixOfInv4, s1Phase4, s1G0, div_eq_mul_inv]
  have het : s1Phase4 θ ∈ invariantExtendedTube4 := by
    rw [← hz_inv, invariantExtendedTube4_eq_image_forward_tube]
    exact ⟨z, hz_ft, rfl⟩
  exact m7_invariantExtendedTube4_subset_PET4 het

private structure M7S1NearConeData (θ ε : ℝ) (W : Fin 6 → ℂ) (z : Fin 4 → Fin 4 → ℂ) where
  A : Fin 3 → Fin 4 → ℝ
  B : Fin 3 → Fin 4 → ℝ
  Y : Fin 3 → Fin 4 → ℝ
  hY_ft : ∀ a : Fin 3, Y a ∈ forward_light_cone
  hY_eq : ∀ a μ, Y a μ = Real.cos (θ / 2) * B a μ - Real.sin (θ / 2) * A a μ
  hrel : ∀ a b : Fin 3,
    (minkowskiInner (A a) (A b) - minkowskiInner (B a) (B b) =
      -(s1G0 a b + (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b :
        ℂ)).re)) ∧
    (minkowskiInner (A a) (B b) + minkowskiInner (B a) (A b) =
      (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).im)
  hBB_id : ∀ a b : Fin 3,
    minkowskiInner (B a) (B b) =
      minkowskiInner (Y a) (Y b) + Real.sin (θ / 2) ^ 2 * s1G0 a b +
      Real.sin (θ / 2) ^ 2 * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) -
        (s1G0 a b : ℂ)).re +
      Real.cos (θ / 2) * Real.sin (θ / 2) * (-(Complex.exp (-((θ : ℂ) * Complex.I)) *
        gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).im
  hB_diag : ∀ a : Fin 3, Real.sin (θ / 2) ^ 2 - 2 * ε < minkowskiInner (B a) (B a)
  h_all_same : (∀ a : Fin 3, B a ∈ forward_light_cone) ∨ (∀ a : Fin 3, -B a ∈ forward_light_cone)

private noncomputable def m7_s1_near_build_cone_data {θ ε : ℝ} (hε_nn : 0 ≤ ε)
    (hlam_eps : 8 * ε < Real.sin (θ / 2) ^ 2)
    {W : Fin 6 → ℂ} {z : Fin 4 → Fin 4 → ℂ}
    (hz_ft : z ∈ forward_tube_n 4) (hz_inv : invariantMap4 z = W)
    (hG : ∀ a b : Fin 3,
      |(-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).re| ≤ ε ∧
      |(-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).im| ≤
        ε) :
    M7S1NearConeData θ ε W z := by
  let sθ : ℝ := Real.sin (θ / 2)
  let cθ : ℝ := Real.cos (θ / 2)
  let e_neg_h : ℂ := Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))
  let A : Fin 3 → Fin 4 → ℝ := fun a μ => (e_neg_h * diffTuple4 z a μ).re
  let B : Fin 3 → Fin 4 → ℝ := fun a μ => -(e_neg_h * diffTuple4 z a μ).im
  let Y : Fin 3 → Fin 4 → ℝ := fun a μ => -(diffTuple4 z a μ).im
  have hY_ft : ∀ a : Fin 3, Y a ∈ forward_light_cone := fun a => by
    rcases m7_fin3_cases a with rfl | rfl | rfl
    · exact hz_ft 0 (by decide)
    · exact hz_ft 1 (by decide)
    · exact hz_ft 2 (by decide)
  have hY_eq : ∀ a μ, Y a μ = cθ * B a μ - sθ * A a μ := fun a μ => by
    have hmul : diffTuple4 z a μ =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * (e_neg_h * diffTuple4 z a μ) := by
      rw [← mul_assoc, ← Complex.exp_add]
      simp
    have hAB_c : e_neg_h * diffTuple4 z a μ =
        ((A a μ : ℝ) : ℂ) - Complex.I * ((B a μ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [A, B]
    have him := congrArg Complex.im (hmul.trans (congrArg (Complex.exp (((θ / 2 : ℝ) : ℂ) *
      Complex.I) * ·) hAB_c))
    simp only [Complex.mul_im, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, one_mul, sub_zero] at him
    change -(diffTuple4 z a μ).im = _
    rw [him]
    dsimp [sθ, cθ]
    ring
  have hW_gram : gramMatrixOfInv4 W = gramMatrix4 z := by
    rw [← hz_inv, gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]
  have he_sq : e_neg_h ^ 2 = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    dsimp [e_neg_h]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hrel : ∀ a b : Fin 3,
      (minkowskiInner (A a) (A b) - minkowskiInner (B a) (B b) =
        -(s1G0 a b + (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) -
          (s1G0 a b : ℂ)).re)) ∧
      (minkowskiInner (A a) (B b) + minkowskiInner (B a) (A b) =
        (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).im) :=
          by
    intro a b
    have hbil : Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b =
        complexMinkowskiBilin (fun μ => ((A a μ : ℝ) : ℂ) - Complex.I * ((B a μ : ℝ) : ℂ))
          (fun μ => ((A b μ : ℝ) : ℂ) - Complex.I * ((B b μ : ℝ) : ℂ)) := by
      rw [hW_gram, ← he_sq]
      change e_neg_h ^ 2 * complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) = _
      have h1 : ∀ c : Fin 3, (fun μ => ((A c μ : ℝ) : ℂ) - Complex.I * ((B c μ : ℝ) : ℂ)) =
          fun μ => e_neg_h * diffTuple4 z c μ := by
        intro c; ext μ; apply Complex.ext <;> simp [A, B]
      rw [h1 a, h1 b]
      simp only [m7_complexMinkowskiBilin_explicit]; ring
    have hbil_exp : complexMinkowskiBilin (fun μ => ((A a μ : ℝ) : ℂ) - Complex.I * ((B a μ : ℝ) :
      ℂ))
        (fun μ => ((A b μ : ℝ) : ℂ) - Complex.I * ((B b μ : ℝ) : ℂ)) =
        (((minkowskiInner (A a) (A b) - minkowskiInner (B a) (B b) : ℝ) : ℂ) -
          Complex.I * (((minkowskiInner (A a) (B b) + minkowskiInner (B a) (A b) : ℝ) : ℂ))) := by
      simp only [m7_complexMinkowskiBilin_explicit, minkowskiInner_explicit,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      calc (((A a 0 : ℂ) - Complex.I * (B a 0 : ℂ)) * ((A b 0 : ℂ) - Complex.I * (B b 0 : ℂ)) -
            ((A a 1 : ℂ) - Complex.I * (B a 1 : ℂ)) * ((A b 1 : ℂ) - Complex.I * (B b 1 : ℂ)) -
            ((A a 2 : ℂ) - Complex.I * (B a 2 : ℂ)) * ((A b 2 : ℂ) - Complex.I * (B b 2 : ℂ)) -
            ((A a 3 : ℂ) - Complex.I * (B a 3 : ℂ)) * ((A b 3 : ℂ) - Complex.I * (B b 3 : ℂ)))
          = ((A a 0 : ℂ) * (A b 0 : ℂ) - (A a 1 : ℂ) * (A b 1 : ℂ) -
              (A a 2 : ℂ) * (A b 2 : ℂ) - (A a 3 : ℂ) * (A b 3 : ℂ)) +
            Complex.I ^ 2 * ((B a 0 : ℂ) * (B b 0 : ℂ) - (B a 1 : ℂ) * (B b 1 : ℂ) -
              (B a 2 : ℂ) * (B b 2 : ℂ) - (B a 3 : ℂ) * (B b 3 : ℂ)) -
            Complex.I * (((A a 0 : ℂ) * (B b 0 : ℂ) - (A a 1 : ℂ) * (B b 1 : ℂ) -
              (A a 2 : ℂ) * (B b 2 : ℂ) - (A a 3 : ℂ) * (B b 3 : ℂ)) +
              ((B a 0 : ℂ) * (A b 0 : ℂ) - (B a 1 : ℂ) * (A b 1 : ℂ) -
              (B a 2 : ℂ) * (A b 2 : ℂ) - (B a 3 : ℂ) * (A b 3 : ℂ))) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have hbil_conj : -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) -
      (s1G0 a b : ℂ) =
        ((-(minkowskiInner (A a) (A b) - minkowskiInner (B a) (B b)) - s1G0 a b : ℝ) : ℂ) +
        Complex.I * (((minkowskiInner (A a) (B b) + minkowskiInner (B a) (A b) : ℝ) : ℂ)) := by
      rw [hbil, hbil_exp]
      push_cast; ring
    have hR := congrArg Complex.re hbil_conj
    have hI := congrArg Complex.im hbil_conj
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hR
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at hI
    exact ⟨by linarith, by linarith⟩
  have hBB_id : ∀ a b : Fin 3,
      minkowskiInner (B a) (B b) =
        minkowskiInner (Y a) (Y b) + sθ ^ 2 * s1G0 a b +
        sθ ^ 2 * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b :
          ℂ)).re +
        cθ * sθ * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b :
          ℂ)).im := by
    intro a b
    have hY_exp : minkowskiInner (Y a) (Y b) =
        cθ ^ 2 * minkowskiInner (B a) (B b) -
        cθ * sθ * (minkowskiInner (A a) (B b) + minkowskiInner (B a) (A b)) +
        sθ ^ 2 * minkowskiInner (A a) (A b) := by
      simp only [minkowskiInner_explicit, hY_eq]
      ring
    have h1 := (hrel a b).1
    have h2 := (hrel a b).2
    have hsc : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    have hAA_eq : minkowskiInner (A a) (A b) = minkowskiInner (B a) (B b) - s1G0 a b -
        (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).re := by
      linarith
    symm
    calc minkowskiInner (Y a) (Y b) + sθ ^ 2 * s1G0 a b +
          sθ ^ 2 * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b :
            ℂ)).re +
          cθ * sθ * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) -
            (s1G0 a b : ℂ)).im
        = (cθ ^ 2 + sθ ^ 2) * minkowskiInner (B a) (B b) := by
            rw [hY_exp, hAA_eq, h2]; ring
      _ = minkowskiInner (B a) (B b) := by rw [hsc, one_mul]
  have h_err_bd : ∀ a b : Fin 3,
      |sθ ^ 2 * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b :
        ℂ)).re +
        cθ * sθ * (-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b :
          ℂ)).im| ≤
        2 * ε := by
    intro a b
    obtain ⟨hre, him⟩ := hG a b
    have hs1 : |sθ| ≤ 1 := Real.abs_sin_le_one (θ / 2)
    have hc1 : |cθ| ≤ 1 := Real.abs_cos_le_one (θ / 2)
    have hcs1 : |cθ * sθ| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hs1
    have hs2_1 : |sθ ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs1
    calc |sθ ^ 2 * _ + cθ * sθ * _|
        ≤ |sθ ^ 2 * _| + |cθ * sθ * _| := abs_add_le _ _
      _ = |sθ ^ 2| * |_| + |cθ * sθ| * |_| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ε + 1 * ε := add_le_add (mul_le_mul hs2_1 hre (abs_nonneg _) zero_le_one)
          (mul_le_mul hcs1 him (abs_nonneg _) zero_le_one)
      _ = 2 * ε := by ring
  have hB_diag : ∀ a : Fin 3, sθ ^ 2 - 2 * ε < minkowskiInner (B a) (B a) := by
    intro a
    have hY_pos : 0 < minkowskiInner (Y a) (Y a) := (hY_ft a).2
    have hG1 : s1G0 a a = 1 := by
      rcases m7_fin3_cases a with rfl | rfl | rfl <;> rfl
    have hid := hBB_id a a
    have herr := (abs_le.mp (h_err_bd a a)).1
    rw [hG1, mul_one] at hid
    rw [hG1] at herr
    linarith
  have hB_pos : ∀ a : Fin 3, 0 < minkowskiInner (B a) (B a) :=
    fun a => lt_of_le_of_lt (by linarith) (hB_diag a)
  have h_same_cone : ∀ {a b : Fin 3}, (-1 / 2 : ℝ) ≤ s1G0 a b →
      ((B a ∈ forward_light_cone ∧ B b ∈ forward_light_cone) ∨
       (-B a ∈ forward_light_cone ∧ -B b ∈ forward_light_cone)) := by
    intro a b hGab
    have hBab_lb : -(sθ ^ 2 / 2) - 2 * ε < minkowskiInner (B a) (B b) := by
      have hid := hBB_id a b
      have hYab := forward_light_cone_inner_pos (hY_ft a) (hY_ft b)
      have herr := (abs_le.mp (h_err_bd a b)).1
      have hmul : -(sθ ^ 2 / 2) ≤ sθ ^ 2 * s1G0 a b := by nlinarith [sq_nonneg sθ]
      linarith
    have h_opp_bad : ∀ {u v : Fin 4 → ℝ},
        u ∈ forward_light_cone → (-v) ∈ forward_light_cone →
        sθ ^ 2 - 2 * ε < minkowskiInner u u →
        sθ ^ 2 - 2 * ε < minkowskiInner v v →
        minkowskiInner u v < -(sθ ^ 2 - 2 * ε) := by
      intro u v hu hv hu_lb hv_lb
      have h1 : minkowskiInner u (-v) = -minkowskiInner u v := by
        simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
      have hvv : minkowskiInner (-v) (-v) = minkowskiInner v v := by
        simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
      have hcs := forward_light_cone_inner_ge_sqrt hu hv
      rw [h1, hvv] at hcs
      have hsub_pos : 0 < sθ ^ 2 - 2 * ε := by linarith
      have hrt_gt : sθ ^ 2 - 2 * ε < Real.sqrt (minkowskiInner u u) *
        Real.sqrt (minkowskiInner v v) := by
        have hu_rt : Real.sqrt (sθ ^ 2 - 2 * ε) < Real.sqrt (minkowskiInner u u) :=
          Real.sqrt_lt_sqrt hsub_pos.le hu_lb
        have hv_rt : Real.sqrt (sθ ^ 2 - 2 * ε) < Real.sqrt (minkowskiInner v v) :=
          Real.sqrt_lt_sqrt hsub_pos.le hv_lb
        have heq : Real.sqrt (sθ ^ 2 - 2 * ε) * Real.sqrt (sθ ^ 2 - 2 * ε) = sθ ^ 2 - 2 * ε := by
          rw [← sq, Real.sq_sqrt hsub_pos.le]
        rw [← heq]
        exact mul_lt_mul'' hu_rt hv_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    rcases forward_light_cone_or_neg_of_pos (hB_pos a) with ha | ha <;>
      rcases forward_light_cone_or_neg_of_pos (hB_pos b) with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · exfalso
      have hup := h_opp_bad ha hb (hB_diag a) (hB_diag b)
      linarith
    · exfalso
      have hsymm_ab : minkowskiInner (B b) (B a) = minkowskiInner (B a) (B b) := by
        simp only [minkowskiInner_explicit]; ring
      have hup := h_opp_bad hb ha (hB_diag b) (hB_diag a)
      linarith
    · exact Or.inr ⟨ha, hb⟩
  have h01_G : (-1 / 2 : ℝ) ≤ s1G0 0 1 := by simp [s1G0]
  have h12_G : (-1 / 2 : ℝ) ≤ s1G0 1 2 := by simp [s1G0]
  have h_all_same : (∀ a : Fin 3, B a ∈ forward_light_cone) ∨
      (∀ a : Fin 3, -B a ∈ forward_light_cone) := by
    have hdisj : ∀ a : Fin 3, ¬(B a ∈ forward_light_cone ∧ -B a ∈ forward_light_cone) := by
      intro a ⟨h1, h2⟩
      have h10 : 0 < B a 0 := h1.1
      have h20 : B a 0 < 0 := by simpa [Pi.neg_apply] using h2.1
      linarith
    rcases h_same_cone h01_G with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rcases h_same_cone h12_G with ⟨_, h2⟩ | ⟨h1', h2⟩
      · left; intro a; rcases m7_fin3_cases a with rfl | rfl | rfl <;> assumption
      · exact False.elim (hdisj 1 ⟨h1, h1'⟩)
    · rcases h_same_cone h12_G with ⟨h1', _⟩ | ⟨_, h2⟩
      · exact False.elim (hdisj 1 ⟨h1', h1⟩)
      · right; intro a; rcases m7_fin3_cases a with rfl | rfl | rfl <;> assumption
  exact ⟨A, B, Y, hY_ft, hY_eq, hrel, hBB_id, hB_diag, h_all_same⟩

private lemma m7_s1_near_notMem_ET4 {θ ε : ℝ} (_hθ1 : -Real.pi < θ) (_hθ2 : θ < Real.pi)
    (hε_nn : 0 ≤ ε)
    (hlam_eps : 8 * ε < Real.sin (θ / 2) ^ 2)
    (_hgap_pos : 0 ≤ 10 * Real.sin (θ / 2) ^ 2 - 1 - 30 * ε)
    (hquad : 2500 * ε ^ 2 ≤ (100 * Real.sin (θ / 2) ^ 2 - 200 * ε) *
      (100 * Real.sin (θ / 2) ^ 2 - 10 - 300 * ε))
    {W : Fin 6 → ℂ}
    (hG : ∀ a b : Fin 3,
      |(-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).re| ≤ ε ∧
      |(-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 W a b) - (s1G0 a b : ℂ)).im| ≤
        ε) :
    W ∉ invariantExtendedTube4 := by
  classical
  intro het
  rw [invariantExtendedTube4_eq_image_forward_tube] at het
  rcases het with ⟨z, hz_ft, hz_inv⟩
  let d := m7_s1_near_build_cone_data hε_nn hlam_eps hz_ft hz_inv hG
  let sθ : ℝ := Real.sin (θ / 2)
  let σ : ℝ := if d.B 0 ∈ forward_light_cone then 1 else -1
  have hσ2 : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
  let As : Fin 3 → Fin 4 → ℝ := fun a => σ • d.A a
  let Bs : Fin 3 → Fin 4 → ℝ := fun a => σ • d.B a
  have hBs_ft : ∀ a : Fin 3, Bs a ∈ forward_light_cone := by
    intro a
    dsimp only [Bs, σ]
    split_ifs with h0
    · simp only [one_smul]
      rcases d.h_all_same with hpos | hneg
      · exact hpos a
      · have : d.B 0 0 < 0 := by simpa [Pi.neg_apply] using (hneg 0).1
        linarith [h0.1]
    · simp only [neg_one_smul]
      rcases d.h_all_same with hpos | hneg
      · exact False.elim (h0 (hpos 0))
      · exact hneg a
  have h_inner_scale : ∀ (u v : Fin 3 → Fin 4 → ℝ) (a b : Fin 3),
      minkowskiInner (σ • u a) (σ • v b) = minkowskiInner (u a) (v b) := by
    intro u v a b
    simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
    calc (σ * u a 0) * (σ * v b 0) - (σ * u a 1) * (σ * v b 1) -
          (σ * u a 2) * (σ * v b 2) - (σ * u a 3) * (σ * v b 3)
        = (σ * σ) * (u a 0 * v b 0 - u a 1 * v b 1 - u a 2 * v b 2 - u a 3 * v b 3) := by ring
      _ = _ := by rw [hσ2, one_mul]
  have hBs_lb : ∀ a b : Fin 3, sθ ^ 2 - 2 * ε < minkowskiInner (Bs a) (Bs b) := by
    intro a b
    have ha := d.hB_diag a
    have hb := d.hB_diag b
    have hBa : minkowskiInner (Bs a) (Bs a) = minkowskiInner (d.B a) (d.B a) :=
      h_inner_scale d.B d.B a a
    have hBb : minkowskiInner (Bs b) (Bs b) = minkowskiInner (d.B b) (d.B b) :=
      h_inner_scale d.B d.B b b
    have hcs := forward_light_cone_inner_ge_sqrt (hBs_ft a) (hBs_ft b)
    have hsub_pos : 0 < sθ ^ 2 - 2 * ε := by linarith
    have hrt_gt : sθ ^ 2 - 2 * ε <
        Real.sqrt (minkowskiInner (Bs a) (Bs a)) * Real.sqrt (minkowskiInner (Bs b) (Bs b)) := by
      have ha_rt : Real.sqrt (sθ ^ 2 - 2 * ε) < Real.sqrt (minkowskiInner (Bs a) (Bs a)) :=
        Real.sqrt_lt_sqrt hsub_pos.le (by linarith)
      have hb_rt : Real.sqrt (sθ ^ 2 - 2 * ε) < Real.sqrt (minkowskiInner (Bs b) (Bs b)) :=
        Real.sqrt_lt_sqrt hsub_pos.le (by linarith)
      have heq : Real.sqrt (sθ ^ 2 - 2 * ε) * Real.sqrt (sθ ^ 2 - 2 * ε) = sθ ^ 2 - 2 * ε := by
        rw [← sq, Real.sq_sqrt hsub_pos.le]
      rw [← heq]
      exact mul_lt_mul'' ha_rt hb_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  let Av : Fin 4 → ℝ := (3 : ℝ) • As 0 + (4 : ℝ) • As 1 + (3 : ℝ) • As 2
  let Bv : Fin 4 → ℝ := (3 : ℝ) • Bs 0 + (4 : ℝ) • Bs 1 + (3 : ℝ) • Bs 2
  have hBv_sq : 100 * sθ ^ 2 - 200 * ε < minkowskiInner Bv Bv := by
    have h_exp := m7_minkowskiInner_comb3 3 4 3 Bs Bs
    change minkowskiInner Bv Bv = _ at h_exp
    have hsym : ∀ a b, minkowskiInner (Bs b) (Bs a) = minkowskiInner (Bs a) (Bs b) := fun a b => by
      simp only [minkowskiInner_explicit]; ring
    rw [h_exp, hsym 0 1, hsym 1 2, hsym 0 2]
    linarith [hBs_lb 0 0, hBs_lb 1 1, hBs_lb 2 2, hBs_lb 0 1, hBs_lb 1 2, hBs_lb 0 2]
  have hBv_pos : 0 < minkowskiInner Bv Bv := by linarith
  have hAv_sq : 100 * sθ ^ 2 - 10 - 300 * ε < minkowskiInner Av Av := by
    have hA_exp := m7_minkowskiInner_comb3 3 4 3 As As
    have hB_exp := m7_minkowskiInner_comb3 3 4 3 Bs Bs
    have h_diff_exp : minkowskiInner Av Av - minkowskiInner Bv Bv =
        9 * (minkowskiInner (d.A 0) (d.A 0) - minkowskiInner (d.B 0) (d.B 0)) +
        16 * (minkowskiInner (d.A 1) (d.A 1) - minkowskiInner (d.B 1) (d.B 1)) +
        9 * (minkowskiInner (d.A 2) (d.A 2) - minkowskiInner (d.B 2) (d.B 2)) +
        12 * ((minkowskiInner (d.A 0) (d.A 1) - minkowskiInner (d.B 0) (d.B 1)) +
              (minkowskiInner (d.A 1) (d.A 0) - minkowskiInner (d.B 1) (d.B 0))) +
        12 * ((minkowskiInner (d.A 1) (d.A 2) - minkowskiInner (d.B 1) (d.B 2)) +
              (minkowskiInner (d.A 2) (d.A 1) - minkowskiInner (d.B 2) (d.B 1))) +
        9 * ((minkowskiInner (d.A 0) (d.A 2) - minkowskiInner (d.B 0) (d.B 2)) +
             (minkowskiInner (d.A 2) (d.A 0) - minkowskiInner (d.B 2) (d.B 0))) := by
      change minkowskiInner Av Av = _ at hA_exp
      change minkowskiInner Bv Bv = _ at hB_exp
      rw [hA_exp, hB_exp]
      simp only [As, Bs, h_inner_scale]
      ring
    have h_entry_lb : ∀ a b : Fin 3, -(s1G0 a b + ε) ≤
        minkowskiInner (d.A a) (d.A b) - minkowskiInner (d.B a) (d.B b) := by
      intro a b
      rw [(d.hrel a b).1]
      have hre := (hG a b).1
      linarith [(abs_le.mp hre).2]
    have h_tot : -(10 + 100 * ε) ≤ minkowskiInner Av Av - minkowskiInner Bv Bv := by
      rw [h_diff_exp]
      have h00 := h_entry_lb 0 0; have h11 := h_entry_lb 1 1; have h22 := h_entry_lb 2 2
      have h01 := h_entry_lb 0 1; have h10 := h_entry_lb 1 0
      have h12 := h_entry_lb 1 2; have h21 := h_entry_lb 2 1
      have h02 := h_entry_lb 0 2; have h20 := h_entry_lb 2 0
      simp only [s1G0] at h00 h11 h22 h01 h10 h12 h21 h02 h20
      linarith
    linarith
  have hAvBv_bd : |minkowskiInner Av Bv| ≤ 50 * ε := by
    have hAB_exp := m7_minkowskiInner_comb3 3 4 3 As Bs
    change minkowskiInner Av Bv = _ at hAB_exp
    have h_exp : minkowskiInner Av Bv =
        (9 : ℝ) / 2 * (minkowskiInner (d.A 0) (d.B 0) + minkowskiInner (d.B 0) (d.A 0)) +
        (16 : ℝ) / 2 * (minkowskiInner (d.A 1) (d.B 1) + minkowskiInner (d.B 1) (d.A 1)) +
        (9 : ℝ) / 2 * (minkowskiInner (d.A 2) (d.B 2) + minkowskiInner (d.B 2) (d.A 2)) +
        (12 : ℝ) * (minkowskiInner (d.A 0) (d.B 1) + minkowskiInner (d.B 0) (d.A 1)) +
        (12 : ℝ) * (minkowskiInner (d.A 1) (d.B 2) + minkowskiInner (d.B 1) (d.A 2)) +
        (9 : ℝ) * (minkowskiInner (d.A 0) (d.B 2) + minkowskiInner (d.B 0) (d.A 2)) := by
      have hsym : ∀ u v : Fin 4 → ℝ, minkowskiInner u v = minkowskiInner v u := fun u v => by
        simp only [minkowskiInner_explicit]; ring
      rw [hAB_exp]
      simp only [As, Bs, h_inner_scale]
      rw [hsym (d.B 0) (d.A 0), hsym (d.B 1) (d.A 1), hsym (d.B 2) (d.A 2),
        hsym (d.B 0) (d.A 1), hsym (d.B 1) (d.A 2), hsym (d.B 0) (d.A 2)]
      ring
    rw [h_exp, (d.hrel 0 0).2, (d.hrel 1 1).2, (d.hrel 2 2).2,
      (d.hrel 0 1).2, (d.hrel 1 2).2, (d.hrel 0 2).2]
    have h00 := (hG 0 0).2; have h11 := (hG 1 1).2; have h22 := (hG 2 2).2
    have h01 := (hG 0 1).2; have h12 := (hG 1 2).2; have h02 := (hG 0 2).2
    rw [abs_le] at h00 h11 h22 h01 h12 h02 ⊢
    constructor <;> linarith
  have hcs := minkowskiInner_sq_ge_of_pos (x := Bv) (y := Av) hBv_pos
  have hsym_ab : minkowskiInner Bv Av = minkowskiInner Av Bv := by
    simp only [minkowskiInner_explicit]; ring
  rw [hsym_ab] at hcs
  have hsq_le : minkowskiInner Av Bv ^ 2 ≤ 2500 * ε ^ 2 := by
    have h_abs2 : minkowskiInner Av Bv ^ 2 = |minkowskiInner Av Bv| ^ 2 := (sq_abs _).symm
    rw [h_abs2]
    nlinarith [abs_nonneg (minkowskiInner Av Bv)]
  have hAv_pos : 0 < minkowskiInner Av Av := by linarith
  have hprod_lt : (100 * sθ ^ 2 - 200 * ε) * (100 * sθ ^ 2 - 10 - 300 * ε) <
      minkowskiInner Bv Bv * minkowskiInner Av Av := by
    nlinarith
  linarith

theorem cos_gt_four_fifths_of_s1Phase4_mem_PET4 {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi)
    (hpet : s1Phase4 θ ∈ invariantPermutedTube4) :
    (4 / 5 : ℝ) < Real.cos θ := by
  by_contra hle
  push Not at hle
  have hcos_eq : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hd := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show (2 : ℝ) * (θ / 2) = θ by ring] at hd
    linarith
  have hsin_ge : 1 / 10 ≤ Real.sin (θ / 2) ^ 2 := by linarith
  have het : s1Phase4 θ ∈ invariantExtendedTube4 := by
    rw [invariantPermutedTube4_eq_union_perm] at hpet
    rcases Set.mem_iUnion.mp hpet with ⟨π, hπ⟩
    rwa [Set.mem_preimage, s1Phase4_permInv4] at hπ
  refine m7_s1_near_notMem_ET4 hθ1 hθ2 le_rfl (by linarith) (by linarith) (by nlinarith) ?_ het
  intro a b
  have hG_eq : -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (s1Phase4 θ) a b) -
      (s1G0 a b : ℂ) = 0 := by
    have hre_im := s1Phase4_gramRe_entry θ a b
    have hmat : gramMatrixOfInv4 (s1Phase4 θ) a b =
        -((Complex.exp ((θ : ℂ) * Complex.I)) * (s1G0 a b : ℂ)) := by
      apply Complex.ext
      · rw [hre_im.1]
        simp [Complex.exp_ofReal_mul_I_re]
      · rw [hre_im.2]
        simp [Complex.exp_ofReal_mul_I_im]
    rw [hmat]
    have hexp_mul : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) =
      1 := by
      rw [← Complex.exp_add]; simp
    calc -(Complex.exp (-((θ : ℂ) * Complex.I)) *
          -(Complex.exp ((θ : ℂ) * Complex.I) * (s1G0 a b : ℂ))) - (s1G0 a b : ℂ)
        = (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (s1G0 a b : ℂ) - (s1G0 a b : ℂ) := by ring
      _ = 0 := by rw [hexp_mul, one_mul, sub_self]
  rw [hG_eq]
  simp

theorem s1Phase4_mem_invariantPermutedTube4_iff_cos {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    s1Phase4 θ ∈ invariantPermutedTube4 ↔ (4 / 5 : ℝ) < Real.cos θ :=
  ⟨cos_gt_four_fifths_of_s1Phase4_mem_PET4 hθ1 hθ2,
   s1Phase4_mem_invariantPermutedTube4_of_cos_gt hθ1 hθ2⟩

theorem s1Phase4_mem_invariantPermutedTube4_iff {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    s1Phase4 θ ∈ invariantPermutedTube4 ↔ |θ| < 2 * Real.arctan (1 / 3) := by
  rw [s1Phase4_mem_invariantPermutedTube4_iff_cos hθ1 hθ2]
  have hcos_eq : Real.cos θ = (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) := by
    have hc : Real.cos (θ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hd := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show (2 : ℝ) * (θ / 2) = θ by ring] at hd
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]
    nlinarith
  have hdenom : 0 < 1 + Real.tan (θ / 2) ^ 2 := by positivity
  rw [hcos_eq, lt_div_iff₀ hdenom]
  have htan_iff : Real.tan (θ / 2) ^ 2 < (1 / 3 : ℝ) ^ 2 ↔ |θ| < 2 * Real.arctan (1 / 3) := by
    have htan_abs : |Real.tan (θ / 2)| < 1 / 3 ↔ Real.tan (θ / 2) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      have h := sq_lt_sq (a := Real.tan (θ / 2)) (b := (1 / 3 : ℝ))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
      exact h.symm
    rw [← htan_abs, abs_lt, abs_lt]
    have h_l : -(Real.pi / 2) < θ / 2 := by linarith
    have h_u : θ / 2 < Real.pi / 2 := by linarith
    have hat1 := Real.neg_pi_div_two_lt_arctan (1 / 3)
    have hat2 := Real.arctan_lt_pi_div_two (1 / 3)
    have hat_neg1 : -(Real.pi / 2) < -Real.arctan (1 / 3) := by linarith [Real.pi_pos]
    have hat_neg2 : -Real.arctan (1 / 3) < Real.pi / 2 := by linarith [Real.pi_pos]
    have h_lt1 : -(1 / 3 : ℝ) < Real.tan (θ / 2) ↔ -Real.arctan (1 / 3) < θ / 2 := by
      nth_rw 1 [← Real.tan_arctan (1 / 3)]
      rw [← Real.tan_neg]
      exact Real.strictMonoOn_tan.lt_iff_lt ⟨hat_neg1, hat_neg2⟩ ⟨h_l, h_u⟩
    have h_lt2 : Real.tan (θ / 2) < 1 / 3 ↔ θ / 2 < Real.arctan (1 / 3) := by
      nth_rw 1 [← Real.tan_arctan (1 / 3)]
      exact Real.strictMonoOn_tan.lt_iff_lt ⟨h_l, h_u⟩ ⟨hat1, hat2⟩
    rw [h_lt1, h_lt2]
    constructor <;> intro h <;> constructor <;> linarith
  rw [← htan_iff]
  constructor <;> intro h <;> linarith

theorem s1Phase4_notMem_closure_PET4_of_cos_lt {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) (hcos : Real.cos θ < 4 / 5) :
    s1Phase4 θ ∉ closure invariantPermutedTube4 := by
  have hcos_eq : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hd := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show (2 : ℝ) * (θ / 2) = θ by ring] at hd
    linarith
  have hsin_gt : (1 / 10 : ℝ) < Real.sin (θ / 2) ^ 2 := by linarith
  let Δ : ℝ := Real.sin (θ / 2) ^ 2 - 1 / 10
  have hΔ_pos : 0 < Δ := sub_pos.mpr hsin_gt
  let ε : ℝ := min (1 / 200 : ℝ) (Δ / 200)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 200 := min_le_left _ _
  have hε_le2 : ε ≤ Δ / 200 := min_le_right _ _
  have hlam_eps : 8 * ε < Real.sin (θ / 2) ^ 2 := by linarith
  have hgap_pos : 0 ≤ 10 * Real.sin (θ / 2) ^ 2 - 1 - 30 * ε := by
    have h1 : 10 * Real.sin (θ / 2) ^ 2 - 1 = 10 * Δ := by dsimp [Δ]; ring
    linarith
  have hquad : 2500 * ε ^ 2 ≤ (100 * Real.sin (θ / 2) ^ 2 - 200 * ε) *
      (100 * Real.sin (θ / 2) ^ 2 - 10 - 300 * ε) := by
    have h1 : 100 * Real.sin (θ / 2) ^ 2 - 200 * ε ≥ 9 := by linarith
    have h2 : 100 * Real.sin (θ / 2) ^ 2 - 10 - 300 * ε ≥ 100 * Δ - 300 * (Δ / 200) := by
      have : 100 * Real.sin (θ / 2) ^ 2 - 10 = 100 * Δ := by dsimp [Δ]; ring
      linarith
    have h2' : 100 * Δ - 300 * (Δ / 200) = 197 / 2 * Δ := by ring
    have h3 : (2500 : ℝ) * ε ^ 2 ≤ 2500 * (1 / 200) * (Δ / 200) := by nlinarith
    nlinarith
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by positivity
  have h_ball_disj : Disjoint (Metric.ball (s1Phase4 θ) δ) invariantPermutedTube4 := by
    rw [Set.disjoint_left]
    intro W hW_ball hW_pet
    rw [invariantPermutedTube4_eq_union_perm] at hW_pet
    rcases Set.mem_iUnion.mp hW_pet with ⟨π, hπ⟩
    change permInv4 π W ∈ invariantExtendedTube4 at hπ
    have hperm_ball : permInv4 π W ∈ Metric.ball (s1Phase4 θ) δ := by
      rw [Metric.mem_ball] at hW_ball ⊢
      have hle_dist : dist (permInv4 π W) (s1Phase4 θ) ≤ dist W (s1Phase4 θ) := by
        conv_lhs => rhs; rw [← s1Phase4_permInv4 π θ]
        rw [dist_eq_norm, dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
        simpa [permInv4] using norm_le_pi_norm (W - s1Phase4 θ) (permPairIdx4 π k)
      linarith
    refine m7_s1_near_notMem_ET4 hθ1 hθ2 hε_pos.le hlam_eps hgap_pos hquad ?_ hπ
    intro a b
    have h_entry : ∀ k : Fin 6, ‖permInv4 π W k - s1Phase4 θ k‖ < δ := fun k =>
      (norm_le_pi_norm (permInv4 π W -
        s1Phase4 θ) k).trans_lt (by simpa [dist_eq_norm] using hperm_ball)
    have hG_diff : ‖gramMatrixOfInv4 (permInv4 π W) a b - gramMatrixOfInv4 (s1Phase4 θ) a b‖ ≤
        2 * δ := by
      have h0 := (h_entry 0).le; have h1 := (h_entry 1).le; have h2 := (h_entry 2).le
      have h3 := (h_entry 3).le; have h4 := (h_entry 4).le; have h5 := (h_entry 5).le
      rcases m7_fin3_cases a with rfl | rfl | rfl <;>
        rcases m7_fin3_cases b with rfl | rfl | rfl
      · change ‖permInv4 π W 0 - s1Phase4 θ 0‖ ≤ 2 * δ; linarith
      · change ‖(permInv4 π W 3 - permInv4 π W 0 - permInv4 π W 1) / 2 -
              (s1Phase4 θ 3 - s1Phase4 θ 0 - s1Phase4 θ 1) / 2‖ ≤ 2 * δ
        calc ‖(permInv4 π W 3 - permInv4 π W 0 - permInv4 π W 1) / 2 -
              (s1Phase4 θ 3 - s1Phase4 θ 0 - s1Phase4 θ 1) / 2‖
            = ‖((permInv4 π W 3 - s1Phase4 θ 3) - (permInv4 π W 0 - s1Phase4 θ 0) -
                (permInv4 π W 1 - s1Phase4 θ 1)) / 2‖ := by ring_nf
          _ = ‖(permInv4 π W 3 - s1Phase4 θ 3) - (permInv4 π W 0 - s1Phase4 θ 0) -
                (permInv4 π W 1 - s1Phase4 θ 1)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
          _ ≤ (‖permInv4 π W 3 - s1Phase4 θ 3‖ + ‖permInv4 π W 0 - s1Phase4 θ 0‖ +
                ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 2 * δ := by linarith
      · change ‖(permInv4 π W 5 - permInv4 π W 3 - permInv4 π W 4 + permInv4 π W 1) / 2 -
              (s1Phase4 θ 5 - s1Phase4 θ 3 - s1Phase4 θ 4 + s1Phase4 θ 1) / 2‖ ≤ 2 * δ
        calc ‖(permInv4 π W 5 - permInv4 π W 3 - permInv4 π W 4 + permInv4 π W 1) / 2 -
              (s1Phase4 θ 5 - s1Phase4 θ 3 - s1Phase4 θ 4 + s1Phase4 θ 1) / 2‖
            = ‖((permInv4 π W 5 - s1Phase4 θ 5) - (permInv4 π W 3 - s1Phase4 θ 3) -
                (permInv4 π W 4 - s1Phase4 θ 4) + (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 5 - s1Phase4 θ 5‖ + ‖permInv4 π W 3 - s1Phase4 θ 3‖ +
                ‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
                (norm_sub_le _ _) le_rfl)) le_rfl)
          _ ≤ 2 * δ := by linarith
      · change ‖(permInv4 π W 3 - permInv4 π W 0 - permInv4 π W 1) / 2 -
              (s1Phase4 θ 3 - s1Phase4 θ 0 - s1Phase4 θ 1) / 2‖ ≤ 2 * δ
        calc ‖(permInv4 π W 3 - permInv4 π W 0 - permInv4 π W 1) / 2 -
              (s1Phase4 θ 3 - s1Phase4 θ 0 - s1Phase4 θ 1) / 2‖
            = ‖((permInv4 π W 3 - s1Phase4 θ 3) - (permInv4 π W 0 - s1Phase4 θ 0) -
                (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 3 - s1Phase4 θ 3‖ + ‖permInv4 π W 0 - s1Phase4 θ 0‖ +
                ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 2 * δ := by linarith
      · change ‖permInv4 π W 1 - s1Phase4 θ 1‖ ≤ 2 * δ; linarith
      · change ‖(permInv4 π W 4 - permInv4 π W 1 - permInv4 π W 2) / 2 -
              (s1Phase4 θ 4 - s1Phase4 θ 1 - s1Phase4 θ 2) / 2‖ ≤ 2 * δ
        calc ‖(permInv4 π W 4 - permInv4 π W 1 - permInv4 π W 2) / 2 -
              (s1Phase4 θ 4 - s1Phase4 θ 1 - s1Phase4 θ 2) / 2‖
            = ‖((permInv4 π W 4 - s1Phase4 θ 4) - (permInv4 π W 1 - s1Phase4 θ 1) -
                (permInv4 π W 2 - s1Phase4 θ 2))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖ +
                ‖permInv4 π W 2 - s1Phase4 θ 2‖) / 2 := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 2 * δ := by linarith
      · change ‖(permInv4 π W 5 - permInv4 π W 3 - permInv4 π W 4 + permInv4 π W 1) / 2 -
              (s1Phase4 θ 5 - s1Phase4 θ 3 - s1Phase4 θ 4 + s1Phase4 θ 1) / 2‖ ≤ 2 * δ
        calc ‖(permInv4 π W 5 - permInv4 π W 3 - permInv4 π W 4 + permInv4 π W 1) / 2 -
              (s1Phase4 θ 5 - s1Phase4 θ 3 - s1Phase4 θ 4 + s1Phase4 θ 1) / 2‖
            = ‖((permInv4 π W 5 - s1Phase4 θ 5) - (permInv4 π W 3 - s1Phase4 θ 3) -
                (permInv4 π W 4 - s1Phase4 θ 4) + (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 5 - s1Phase4 θ 5‖ + ‖permInv4 π W 3 - s1Phase4 θ 3‖ +
                ‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
                (norm_sub_le _ _) le_rfl)) le_rfl)
          _ ≤ 2 * δ := by linarith
      · change ‖(permInv4 π W 4 - permInv4 π W 1 - permInv4 π W 2) / 2 -
              (s1Phase4 θ 4 - s1Phase4 θ 1 - s1Phase4 θ 2) / 2‖ ≤ 2 * δ
        calc ‖(permInv4 π W 4 - permInv4 π W 1 - permInv4 π W 2) / 2 -
              (s1Phase4 θ 4 - s1Phase4 θ 1 - s1Phase4 θ 2) / 2‖
            = ‖((permInv4 π W 4 - s1Phase4 θ 4) - (permInv4 π W 1 - s1Phase4 θ 1) -
                (permInv4 π W 2 - s1Phase4 θ 2))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖ +
                ‖permInv4 π W 2 - s1Phase4 θ 2‖) / 2 := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 2 * δ := by linarith
      · change ‖permInv4 π W 2 - s1Phase4 θ 2‖ ≤ 2 * δ; linarith
    have hs1_id : -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (s1Phase4 θ) a b) =
        (s1G0 a b : ℂ) := by
      have hre_im := s1Phase4_gramRe_entry θ a b
      have hmat : gramMatrixOfInv4 (s1Phase4 θ) a b =
          -((Complex.exp ((θ : ℂ) * Complex.I)) * (s1G0 a b : ℂ)) := by
        apply Complex.ext
        · rw [hre_im.1]; simp [Complex.exp_ofReal_mul_I_re]
        · rw [hre_im.2]; simp [Complex.exp_ofReal_mul_I_im]
      rw [hmat]
      have hexp_mul : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) =
        1 := by
        rw [← Complex.exp_add]; simp
      calc -(Complex.exp (-((θ : ℂ) * Complex.I)) *
            -(Complex.exp ((θ : ℂ) * Complex.I) * (s1G0 a b : ℂ)))
          = (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (s1G0 a b : ℂ) := by ring
        _ = (s1G0 a b : ℂ) := by rw [hexp_mul, one_mul]
    have hR_eq : -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (permInv4 π W) a b) -
        (s1G0 a b : ℂ) =
        -(Complex.exp (-((θ : ℂ) * Complex.I)) *
          (gramMatrixOfInv4 (permInv4 π W) a b - gramMatrixOfInv4 (s1Phase4 θ) a b)) := by
      rw [← hs1_id]
      ring
    have hR_norm : ‖-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (permInv4 π W) a b) -
        (s1G0 a b : ℂ)‖ ≤ ε := by
      rw [hR_eq, norm_neg, norm_mul, show (-((θ : ℂ) * Complex.I)) = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h2d : 2 * δ ≤ ε := by dsimp [δ]; linarith
      exact hG_diff.trans h2d
    exact ⟨(Complex.abs_re_le_norm _).trans hR_norm, (Complex.abs_im_le_norm _).trans hR_norm⟩
  intro hcl
  obtain ⟨W, hW_pet, hW_ball⟩ := Metric.mem_closure_iff.mp hcl δ hδ_pos
  have hW_mem : W ∈ Metric.ball (s1Phase4 θ) δ := by
    rw [Metric.mem_ball, dist_comm]; exact hW_ball
  exact Set.disjoint_left.mp h_ball_disj hW_mem hW_pet

lemma m7_one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun x => Real.cos x + x ^ 2 / 2 - 1
  have hderiv : ∀ x : ℝ, HasDerivAt f (-Real.sin x + x) x := fun x => by
    have hpow := (hasDerivAt_pow 2 x).div_const 2
    have hsum := ((Real.hasDerivAt_cos x).add hpow).sub_const 1
    have hderiv_eq : -Real.sin x + ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = -Real.sin x + x := by
      norm_num
    rw [← hderiv_eq]
    exact hsum
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        linarith [Real.sin_le hx.le]
  have hf0 : f 0 ≤ f t := hmono (by simp) ht ht
  dsimp [f] at hf0
  rw [Real.cos_zero] at hf0
  linarith

lemma m7_sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - x + x ^ 3 / 6
  have hderiv : ∀ x : ℝ, HasDerivAt g (Real.cos x - 1 + x ^ 2 / 2) x := fun x => by
    have hpow := (hasDerivAt_pow 3 x).div_const 6
    have hsum := ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add hpow
    have hderiv_eq : Real.cos x - 1 + ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 =
        Real.cos x - 1 + x ^ 2 / 2 := by
      norm_num; ring
    rw [← hderiv_eq]
    exact hsum
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        linarith [m7_one_sub_sq_div_two_le_cos hx.le]
  have hg0 : g 0 ≤ g t := hmono (by simp) ht ht
  dsimp [g] at hg0
  rw [Real.sin_zero] at hg0
  linarith

lemma cos_21pi100_lt_four_fifths :
    Real.cos (21 * Real.pi / 100) < 4 / 5 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let t : ℝ := 21 * Real.pi / 200
  have ht_pos : 0 ≤ t := by dsimp [t]; positivity
  have ht_lo : (0.3298 : ℝ) ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ (0.33 : ℝ) := by dsimp [t]; linarith
  have hsin_lb : t - t ^ 3 / 6 ≤ Real.sin t := m7_sub_cube_div_six_le_sin ht_pos
  have hnum_lb : (0.323 : ℝ) < t - t ^ 3 / 6 := by
    have ht3 : t ^ 3 ≤ (0.33 : ℝ) ^ 3 := pow_le_pow_left₀ ht_pos ht_hi 3
    linarith
  have hsin_gt : (0.323 : ℝ) < Real.sin t := lt_of_lt_of_le hnum_lb hsin_lb
  have hsin_sq : (1 / 10 : ℝ) < Real.sin (21 * Real.pi / 100 / 2) ^ 2 := by
    have ht_eq : 21 * Real.pi / 100 / 2 = t := by ring
    rw [ht_eq]
    nlinarith
  have hcos_eq : Real.cos (21 * Real.pi / 100) =
      1 - 2 * Real.sin (21 * Real.pi / 100 / 2) ^ 2 := by
    have hd := Real.cos_two_mul (21 * Real.pi / 100 / 2)
    have hsc := Real.sin_sq_add_cos_sq (21 * Real.pi / 100 / 2)
    rw [show (2 : ℝ) * (21 * Real.pi / 100 / 2) = 21 * Real.pi / 100 by ring] at hd
    linarith
  linarith

theorem s1Phase4_21pi100_notMem_closure_PET4 :
    s1Phase4 (21 * Real.pi / 100) ∉ closure invariantPermutedTube4 :=
  s1Phase4_notMem_closure_PET4_of_cos_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) cos_21pi100_lt_four_fifths

theorem s1Phase4_21pi100_notMem_PET4 :
    s1Phase4 (21 * Real.pi / 100) ∉ invariantPermutedTube4 :=
  fun h => s1Phase4_21pi100_notMem_closure_PET4 (subset_closure h)

theorem s1Phase4_ball_phase_retract_mem_PET4_wide {θ : ℝ}
    (hθ1 : 3 * Real.pi / 20 ≤ θ) (hθ2 : θ ≤ Real.pi / 3)
    {W : Fin 6 → ℂ} (hW_ball : dist W (s1Phase4 θ) < (1 / 500 : ℝ))
    (hW_pet : W ∈ invariantPermutedTube4) :
    ∀ s ∈ Set.Icc (0 : ℝ) θ,
      Complex.exp (-((s : ℂ) * Complex.I)) • W ∈ invariantPermutedTube4 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let ε : ℝ := 1 / 250
  have hε_nn : 0 ≤ ε := by norm_num
  have ht_pos : 0 < θ / 2 := by linarith [Real.pi_pos]
  have ht_lo : (0.2356 : ℝ) ≤ θ / 2 := by linarith
  have ht_hi : θ / 2 ≤ (0.5236 : ℝ) := by linarith
  have hsin_lb : (0.228 : ℝ) < Real.sin (θ / 2) := by
    have h1 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ (0.2356 : ℝ) by norm_num)
    have h2 : Real.sin (0.2356 : ℝ) ≤ Real.sin (θ / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith
        [Real.pi_pos]) ht_lo
    linarith
  have hcos_lb : (0.86 : ℝ) < Real.cos (θ / 2) := by
    have h1 := m7_one_sub_sq_div_two_le_cos ht_pos.le
    have h2 : (θ / 2) ^ 2 ≤ (0.5236 : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_hi 2
    linarith
  have hsin_sq_lb : (0.0519 : ℝ) < Real.sin (θ / 2) ^ 2 := by nlinarith
  have hlam_eps : 8 * ε < Real.sin (θ / 2) ^ 2 := by dsimp [ε]; linarith
  have hpos_YB : ε / 2 < Real.cos (θ / 2) * (Real.sin (θ / 2) ^ 2 - 2 * ε) := by
    dsimp [ε]
    have hsub : (0.0439 : ℝ) < Real.sin (θ / 2) ^ 2 - 2 * (1 / 250 : ℝ) := by linarith
    nlinarith
  rw [invariantPermutedTube4_eq_union_perm] at hW_pet
  rcases Set.mem_iUnion.mp hW_pet with ⟨π, hπ⟩
  change permInv4 π W ∈ invariantExtendedTube4 at hπ
  have hG : ∀ a b : Fin 3,
      let R := -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (permInv4 π W) a b) -
        (s1G0 a b : ℂ)
      |R.re| ≤ ε ∧ |R.im| ≤ ε := by
    intro a b
    dsimp
    have hle_dist : dist (permInv4 π W) (s1Phase4 θ) < (1 / 500 : ℝ) := by
      have h1 : dist (permInv4 π W) (s1Phase4 θ) ≤ dist W (s1Phase4 θ) := by
        conv_lhs => rhs; rw [← s1Phase4_permInv4 π θ]
        rw [dist_eq_norm, dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
        simpa [permInv4] using norm_le_pi_norm (W - s1Phase4 θ) (permPairIdx4 π k)
      linarith
    have h_entry : ∀ k : Fin 6, ‖permInv4 π W k - s1Phase4 θ k‖ < (1 / 500 : ℝ) := fun k =>
      (norm_le_pi_norm (permInv4 π W -
        s1Phase4 θ) k).trans_lt (by simpa [dist_eq_norm] using hle_dist)
    have h0 := (h_entry 0).le; have h1 := (h_entry 1).le; have h2 := (h_entry 2).le
    have h3 := (h_entry 3).le; have h4 := (h_entry 4).le; have h5 := (h_entry 5).le
    have hG_diff : ‖gramMatrixOfInv4 (permInv4 π W) a b - gramMatrixOfInv4 (s1Phase4 θ) a b‖ ≤
      ε := by
      dsimp [ε]
      rcases m7_fin3_cases a with rfl | rfl | rfl <;>
        rcases m7_fin3_cases b with rfl | rfl | rfl
      · change ‖permInv4 π W 0 - s1Phase4 θ 0‖ ≤ 1 / 250; linarith
      · change ‖(permInv4 π W 3 - permInv4 π W 0 - permInv4 π W 1) / 2 -
              (s1Phase4 θ 3 - s1Phase4 θ 0 - s1Phase4 θ 1) / 2‖ ≤ 1 / 250
        calc _ = ‖((permInv4 π W 3 - s1Phase4 θ 3) - (permInv4 π W 0 - s1Phase4 θ 0) -
              (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 3 - s1Phase4 θ 3‖ + ‖permInv4 π W 0 - s1Phase4 θ 0‖ +
              ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 1 / 250 := by linarith
      · change ‖(permInv4 π W 5 - permInv4 π W 3 - permInv4 π W 4 + permInv4 π W 1) / 2 -
              (s1Phase4 θ 5 - s1Phase4 θ 3 - s1Phase4 θ 4 + s1Phase4 θ 1) / 2‖ ≤ 1 / 250
        calc _ = ‖((permInv4 π W 5 - s1Phase4 θ 5) - (permInv4 π W 3 - s1Phase4 θ 3) -
              (permInv4 π W 4 - s1Phase4 θ 4) + (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 5 - s1Phase4 θ 5‖ + ‖permInv4 π W 3 - s1Phase4 θ 3‖ +
              ‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr;
              exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
                (norm_sub_le _ _) le_rfl)) le_rfl)
          _ ≤ 1 / 250 := by linarith
      · change ‖(permInv4 π W 3 - permInv4 π W 0 - permInv4 π W 1) / 2 -
              (s1Phase4 θ 3 - s1Phase4 θ 0 - s1Phase4 θ 1) / 2‖ ≤ 1 / 250
        calc _ = ‖((permInv4 π W 3 - s1Phase4 θ 3) - (permInv4 π W 0 - s1Phase4 θ 0) -
              (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 3 - s1Phase4 θ 3‖ + ‖permInv4 π W 0 - s1Phase4 θ 0‖ +
              ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 1 / 250 := by linarith
      · change ‖permInv4 π W 1 - s1Phase4 θ 1‖ ≤ 1 / 250; linarith
      · change ‖(permInv4 π W 4 - permInv4 π W 1 - permInv4 π W 2) / 2 -
              (s1Phase4 θ 4 - s1Phase4 θ 1 - s1Phase4 θ 2) / 2‖ ≤ 1 / 250
        calc _ = ‖((permInv4 π W 4 - s1Phase4 θ 4) - (permInv4 π W 1 - s1Phase4 θ 1) -
              (permInv4 π W 2 - s1Phase4 θ 2))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖ +
              ‖permInv4 π W 2 - s1Phase4 θ 2‖) / 2 := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 1 / 250 := by linarith
      · change ‖(permInv4 π W 5 - permInv4 π W 3 - permInv4 π W 4 + permInv4 π W 1) / 2 -
              (s1Phase4 θ 5 - s1Phase4 θ 3 - s1Phase4 θ 4 + s1Phase4 θ 1) / 2‖ ≤ 1 / 250
        calc _ = ‖((permInv4 π W 5 - s1Phase4 θ 5) - (permInv4 π W 3 - s1Phase4 θ 3) -
              (permInv4 π W 4 - s1Phase4 θ 4) + (permInv4 π W 1 - s1Phase4 θ 1))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 5 - s1Phase4 θ 5‖ + ‖permInv4 π W 3 - s1Phase4 θ 3‖ +
              ‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖) / 2 := by
              gcongr;
              exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
                (norm_sub_le _ _) le_rfl)) le_rfl)
          _ ≤ 1 / 250 := by linarith
      · change ‖(permInv4 π W 4 - permInv4 π W 1 - permInv4 π W 2) / 2 -
              (s1Phase4 θ 4 - s1Phase4 θ 1 - s1Phase4 θ 2) / 2‖ ≤ 1 / 250
        calc _ = ‖((permInv4 π W 4 - s1Phase4 θ 4) - (permInv4 π W 1 - s1Phase4 θ 1) -
              (permInv4 π W 2 - s1Phase4 θ 2))‖ / 2 := by
              rw [← Complex.norm_ofNat, ← norm_div]; ring_nf
          _ ≤ (‖permInv4 π W 4 - s1Phase4 θ 4‖ + ‖permInv4 π W 1 - s1Phase4 θ 1‖ +
              ‖permInv4 π W 2 - s1Phase4 θ 2‖) / 2 := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ 1 / 250 := by linarith
      · change ‖permInv4 π W 2 - s1Phase4 θ 2‖ ≤ 1 / 250; linarith
    have hs1_id : -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (s1Phase4 θ) a b) =
        (s1G0 a b : ℂ) := by
      have hre_im := s1Phase4_gramRe_entry θ a b
      have hmat : gramMatrixOfInv4 (s1Phase4 θ) a b =
          -((Complex.exp ((θ : ℂ) * Complex.I)) * (s1G0 a b : ℂ)) := by
        apply Complex.ext
        · rw [hre_im.1]; simp [Complex.exp_ofReal_mul_I_re]
        · rw [hre_im.2]; simp [Complex.exp_ofReal_mul_I_im]
      rw [hmat]
      have hexp_mul : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) =
        1 := by
        rw [← Complex.exp_add]; simp
      calc -(Complex.exp (-((θ : ℂ) * Complex.I)) *
            -(Complex.exp ((θ : ℂ) * Complex.I) * (s1G0 a b : ℂ)))
          = (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (s1G0 a b : ℂ) := by ring
        _ = (s1G0 a b : ℂ) := by rw [hexp_mul, one_mul]
    have hR_norm : ‖-(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (permInv4 π W) a b) -
        (s1G0 a b : ℂ)‖ ≤ ε := by
      rw [show -(Complex.exp (-((θ : ℂ) * Complex.I)) * gramMatrixOfInv4 (permInv4 π W) a b) -
            (s1G0 a b : ℂ) = -(Complex.exp (-((θ : ℂ) * Complex.I)) *
            (gramMatrixOfInv4 (permInv4 π W) a b - gramMatrixOfInv4 (s1Phase4 θ) a b)) by
          rw [← hs1_id]; ring,
        norm_neg, norm_mul, show (-((θ : ℂ) * Complex.I)) = ((-θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hG_diff
    exact ⟨(Complex.abs_re_le_norm _).trans hR_norm, (Complex.abs_im_le_norm _).trans hR_norm⟩
  rw [invariantExtendedTube4_eq_image_forward_tube] at hπ
  rcases hπ with ⟨z, hz_ft, hz_inv⟩
  let d := m7_s1_near_build_cone_data hε_nn hlam_eps hz_ft hz_inv hG
  have hYB_pos : ∀ a : Fin 3, 0 < minkowskiInner (d.Y a) (d.B a) := by
    intro a
    have hsym : minkowskiInner (d.B a) (d.A a) = minkowskiInner (d.A a) (d.B a) := by
      simp only [minkowskiInner_explicit]; ring
    have h2 := (d.hrel a a).2
    rw [hsym] at h2
    have him_bd : |(-(Complex.exp (-((θ : ℂ) * Complex.I)) *
      gramMatrixOfInv4 (permInv4 π W) a a) - (s1G0 a a : ℂ)).im| ≤ ε :=
      (hG a a).2
    rw [← h2] at him_bd
    have hAB_bd : |minkowskiInner (d.A a) (d.B a)| ≤ ε / 2 := by
      have h1 : -ε ≤ minkowskiInner (d.A a) (d.B a) + minkowskiInner (d.A a) (d.B a) :=
        (abs_le.mp him_bd).1
      have h2' : minkowskiInner (d.A a) (d.B a) + minkowskiInner (d.A a) (d.B a) ≤ ε :=
        (abs_le.mp him_bd).2
      rw [abs_le]
      dsimp [ε] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hexp : minkowskiInner (d.Y a) (d.B a) =
        Real.cos (θ / 2) * minkowskiInner (d.B a) (d.B a) -
        Real.sin (θ / 2) * minkowskiInner (d.A a) (d.B a) := by
      simp only [minkowskiInner_explicit, d.hY_eq]
      ring
    have hsin_le1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one (θ / 2)
    have hsAB : |Real.sin (θ / 2) * minkowskiInner (d.A a) (d.B a)| ≤ ε / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hsin_le1 hAB_bd (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have hsAB' := (abs_le.mp hsAB).2
    have hB_diag := d.hB_diag a
    nlinarith
  have hB_cone : ∀ a : Fin 3, d.B a ∈ forward_light_cone := by
    rcases d.h_all_same with hpos | hneg
    · exact hpos
    · exfalso
      have hpos0 := forward_light_cone_inner_pos (d.hY_ft 0) (hneg 0)
      have hneg0 : minkowskiInner (d.Y 0) (-d.B 0) = -minkowskiInner (d.Y 0) (d.B 0) := by
        simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
      linarith [hYB_pos 0]
  intro s hs
  let θ' : ℝ := θ - s
  have hθ'_nonneg : 0 ≤ θ' := sub_nonneg.mpr hs.2
  have hθ'_le : θ' ≤ θ := sub_le_self θ hs.1
  let e_s : ℂ := Complex.exp (-(((s / 2 : ℝ) : ℂ) * Complex.I))
  let z' : Fin 4 → Fin 4 → ℂ := e_s • z
  have hz'_ft : z' ∈ forward_tube_n 4 := by
    intro i hi
    have hi_lt3 : i.val < 3 := by omega
    let a : Fin 3 := ⟨i.val, hi_lt3⟩
    have hdiff_c : ∀ μ, (z' i - z' ⟨i.val + 1, hi⟩) μ =
        Complex.exp (((θ' / 2 : ℝ) : ℂ) * Complex.I) *
          (((d.A a μ : ℝ) : ℂ) - Complex.I * ((d.B a μ : ℝ) : ℂ)) := by
      intro μ
      have hAB_c : Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) * diffTuple4 z a μ =
          ((d.A a μ : ℝ) : ℂ) - Complex.I * ((d.B a μ : ℝ) : ℂ) := by
        dsimp [d, m7_s1_near_build_cone_data]
        apply Complex.ext <;> simp
      have hz_d : z i μ - z ⟨i.val + 1, hi⟩ μ = diffTuple4 z a μ := by
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi_cases with rfl | rfl | rfl <;> rfl
      have hlhs : (z' i - z' ⟨i.val + 1, hi⟩) μ = e_s * (z i μ - z ⟨i.val + 1, hi⟩ μ) := by
        change e_s * z i μ - e_s * z ⟨i.val + 1, hi⟩ μ = e_s * (z i μ - z ⟨i.val + 1, hi⟩ μ)
        ring
      have he_mul : e_s * diffTuple4 z a μ =
          Complex.exp (((θ' / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) * diffTuple4 z a μ) := by
        rw [← mul_assoc, ← Complex.exp_add]
        refine congrArg (· * diffTuple4 z a μ) (congrArg Complex.exp ?_)
        dsimp [e_s, θ']
        push_cast; ring
      rw [hlhs, hz_d, he_mul, hAB_c]
    have him_eq : (fun μ => -((z' i - z' ⟨i.val + 1, hi⟩) μ).im) =
        (Real.sin ((θ - θ') / 2) / Real.sin (θ / 2)) • d.B a +
        (Real.sin (θ' / 2) / Real.sin (θ / 2)) • d.Y a := by
      ext μ
      rw [hdiff_c μ]
      simp only [Complex.mul_im, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, sub_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, d.hY_eq a μ]
      have hsin_sub : Real.sin ((θ - θ') / 2) =
          Real.sin (θ / 2) * Real.cos (θ' / 2) - Real.cos (θ / 2) * Real.sin (θ' / 2) := by
        rw [show (θ - θ') / 2 = θ / 2 - θ' / 2 by ring, Real.sin_sub]
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := by linarith
      field_simp [hsin_ne]
      rw [hsin_sub]
      ring
    change (fun μ => -((z' i - z' ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
    rw [him_eq]
    have hc1_nn : 0 ≤ Real.sin ((θ - θ') / 2) / Real.sin (θ / 2) := by
      apply div_nonneg
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · linarith
    have hc2_nn : 0 ≤ Real.sin (θ' / 2) / Real.sin (θ / 2) := by
      apply div_nonneg
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · linarith
    have hsum_pos : 0 < Real.sin ((θ - θ') / 2) / Real.sin (θ / 2) +
        Real.sin (θ' / 2) / Real.sin (θ / 2) := by
      by_cases hzero : θ' = 0
      · have h1 : Real.sin ((θ - θ') / 2) / Real.sin (θ / 2) = 1 := by
          rw [hzero, sub_zero, div_self (by linarith)]
        linarith
      · have hpos2 : 0 < Real.sin (θ' / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
        have hpos_d : 0 < Real.sin (θ' / 2) / Real.sin (θ / 2) := div_pos hpos2 (by linarith)
        linarith
    exact m7_forward_light_cone_linear_comb (hB_cone a) (d.hY_ft a) hc1_nn hc2_nn hsum_pos
  have hz'_inv : invariantMap4 z' =
      Complex.exp (-((s : ℂ) * Complex.I)) • permInv4 π W := by
    rw [← hz_inv]
    ext k
    have he2 : e_s ^ 2 = Complex.exp (-((s : ℂ) * Complex.I)) := by
      dsimp [e_s]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hsq : ∀ ζ : Fin 4 → ℂ, complexMinkowskiSq (e_s • ζ) = e_s ^ 2 * complexMinkowskiSq ζ := by
      intro ζ
      simp only [complexMinkowskiSq_explicit, Pi.smul_apply, smul_eq_mul]
      ring
    rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [invariantMap4, z', Pi.smul_apply, smul_eq_mul, ← smul_sub]
        simpa [Pi.smul_apply, smul_eq_mul, he2] using hsq _
  rw [invariantPermutedTube4_eq_union_perm]
  refine Set.mem_iUnion.mpr ⟨π, ?_⟩
  change permInv4 π (Complex.exp (-((s : ℂ) * Complex.I)) • W) ∈ invariantExtendedTube4
  have hcomm : permInv4 π (Complex.exp (-((s : ℂ) * Complex.I)) • W) =
      Complex.exp (-((s : ℂ) * Complex.I)) • permInv4 π W := by
    ext k; rfl
  rw [hcomm, ← hz'_inv, invariantExtendedTube4_eq_image_forward_tube]
  exact ⟨z', hz'_ft, rfl⟩

theorem s1Phase4_ball_phase_retract_mem_PET4 {θ : ℝ}
    (hθ1 : 3 * Real.pi / 20 ≤ θ) (hθ2 : θ ≤ 11 * Real.pi / 50)
    {W : Fin 6 → ℂ} (hW_ball : dist W (s1Phase4 θ) < (1 / 500 : ℝ))
    (hW_pet : W ∈ invariantPermutedTube4) :
    ∀ s ∈ Set.Icc (0 : ℝ) θ,
      Complex.exp (-((s : ℂ) * Complex.I)) • W ∈ invariantPermutedTube4 :=
  s1Phase4_ball_phase_retract_mem_PET4_wide hθ1 (hθ2.trans (by linarith [Real.pi_pos])) hW_ball
    hW_pet

end

end QFT
