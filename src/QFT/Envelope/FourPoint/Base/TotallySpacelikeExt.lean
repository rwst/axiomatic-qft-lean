import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.ConvexNegOrthant

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p57_two_tie_convex_neg {d1 d2 : Fin 4 → ℝ}
    (ha : minkowskiInner d1 d1 < 0) (hb : minkowskiInner d2 d2 < 0)
    (hm : minkowskiInner d1 d2 ≤ 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    minkowskiInner ((1 - α) • d1 + α • d2) ((1 - α) • d1 + α • d2) < 0 := by
  have hquad : minkowskiInner ((1 - α) • d1 + α • d2) ((1 - α) • d1 + α • d2) =
      (1 - α) ^ 2 * minkowskiInner d1 d1 +
      2 * α * (1 - α) * minkowskiInner d1 d2 +
      α ^ 2 * minkowskiInner d2 d2 := by
    rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_right, p57_minkowskiInner_add_right]
    simp only [p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right]
    rw [p57_minkowskiInner_symm d2 d1]
    ring
  rw [hquad]
  have hm_term : 2 * α * (1 - α) * minkowskiInner d1 d2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hm
  by_cases h0 : α = 0
  · subst h0; linarith
  · have t2 : α ^ 2 * minkowskiInner d2 d2 < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos (lt_of_le_of_ne hα0 (Ne.symm h0))) hb
    have t1 : (1 - α) ^ 2 * minkowskiInner d1 d1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ha.le
    linarith

private lemma p57_exists_perm_spacelike_tied_hull {x : Fin 4 → Fin 4 → ℝ}
    (hx : x ∈ totallySpacelike4) (φ₀ : ℝ) :
    ∃ π : Equiv.Perm (Fin 4),
      (∀ j : Fin 3, 0 ≤ p57_cylT φ₀ (π j.succ) - p57_cylT φ₀ (π j.castSucc)) ∧
      ∀ w ∈ convexHull ℝ
          { v : Fin 4 → ℝ | ∃ j : Fin 3,
            p57_cylT φ₀ (π j.succ) - p57_cylT φ₀ (π j.castSucc) = 0 ∧
            v = x (π j.castSucc) - x (π j.succ) },
        is_spacelike w := by
  let t := p57_cylT φ₀
  obtain ⟨π₀, hle01, hle12, hle23⟩ := p57_exists_mono_perm t
  have ht_nc : ¬ (t (π₀ 0) = t (π₀ 1) ∧ t (π₀ 1) = t (π₀ 2) ∧ t (π₀ 2) = t (π₀ 3)) := by
    intro ⟨e01, e12, e23⟩
    apply p57_cylT_not_const φ₀
    have hconst : ∀ a b : Fin 4, t a = t b := fun a b => by
      have ha : t a = t (π₀ 0) := by
        rcases p57_fin4_cases (π₀.symm a) with h | h | h | h
        · have := congrArg π₀ h; simp only [Equiv.apply_symm_apply] at this; rw [this]
        · have := congrArg π₀ h; simp only [Equiv.apply_symm_apply] at this; rw [this, ← e01]
        · have := congrArg π₀ h
          simp only [Equiv.apply_symm_apply] at this; rw [this, ← e12, ← e01]
        · have := congrArg π₀ h
          simp only [Equiv.apply_symm_apply] at this; rw [this, ← e23, ← e12, ← e01]
      have hb : t b = t (π₀ 0) := by
        rcases p57_fin4_cases (π₀.symm b) with h | h | h | h
        · have := congrArg π₀ h; simp only [Equiv.apply_symm_apply] at this; rw [this]
        · have := congrArg π₀ h; simp only [Equiv.apply_symm_apply] at this; rw [this, ← e01]
        · have := congrArg π₀ h
          simp only [Equiv.apply_symm_apply] at this; rw [this, ← e12, ← e01]
        · have := congrArg π₀ h
          simp only [Equiv.apply_symm_apply] at this; rw [this, ← e23, ← e12, ← e01]
      exact ha.trans hb.symm
    exact ⟨hconst 0 1, hconst 1 2, hconst 2 3⟩
  let Δ0 := t (π₀ 1) - t (π₀ 0)
  let Δ1 := t (π₀ 2) - t (π₀ 1)
  let Δ2 := t (π₀ 3) - t (π₀ 2)
  have hmono_of : ∀ (π : Equiv.Perm (Fin 4)),
      t (π 0) ≤ t (π 1) → t (π 1) ≤ t (π 2) → t (π 2) ≤ t (π 3) →
      ∀ j : Fin 3, 0 ≤ t (π j.succ) - t (π j.castSucc) := fun π a b c j => by
    rcases p57_fin3_cases j with rfl | rfl | rfl <;> exact sub_nonneg.mpr (by assumption)
  have hsp_pair : ∀ (a b : Fin 4), a ≠ b →
      minkowskiInner (x a - x b) (x a - x b) < 0 := fun a b h => hx a b h
  have hneg_inner : ∀ (u v : Fin 4 → ℝ),
      minkowskiInner (-u) v = -minkowskiInner u v := fun u v => by
    simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
  have hneg_self : ∀ (u : Fin 4 → ℝ),
      minkowskiInner (-u) (-u) = minkowskiInner u u := fun u => by
    simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
  by_cases e0 : Δ0 = 0 <;> by_cases e1 : Δ1 = 0 <;> by_cases e2 : Δ2 = 0
  · exact False.elim (ht_nc ⟨by linarith only [e0], by linarith only [e1], by linarith only [e2]⟩)
  · have ht01 : t (π₀ 0) = t (π₀ 1) := by linarith only [e0]
    have ht12 : t (π₀ 1) = t (π₀ 2) := by linarith only [e1]
    have ht23 : t (π₀ 2) < t (π₀ 3) := lt_of_le_of_ne hle23 (fun h => e2 (by linarith))
    let y0 := x (π₀ 0); let y1 := x (π₀ 1); let y2 := x (π₀ 2)
    let p01 := minkowskiInner (y0 - y1) (y0 - y1)
    let p12 := minkowskiInner (y1 - y2) (y1 - y2)
    let p02 := minkowskiInner (y0 - y2) (y0 - y2)
    have htie_hull : ∀ (π : Equiv.Perm (Fin 4)),
        t (π 0) = t (π 1) → t (π 1) = t (π 2) → t (π 2) < t (π 3) →
        minkowskiInner (x (π 0) - x (π 2)) (x (π 0) - x (π 2)) ≤
          minkowskiInner (x (π 0) - x (π 1)) (x (π 0) - x (π 1)) →
        minkowskiInner (x (π 0) - x (π 2)) (x (π 0) - x (π 2)) ≤
          minkowskiInner (x (π 1) - x (π 2)) (x (π 1) - x (π 2)) →
        (∀ j : Fin 3, 0 ≤ t (π j.succ) - t (π j.castSucc)) ∧
        ∀ w ∈ convexHull ℝ { v | ∃ j : Fin 3,
            t (π j.succ) - t (π j.castSucc) = 0 ∧
            v = x (π j.castSucc) - x (π j.succ) }, is_spacelike w :=
      fun π q01 q12 q23 hca hcb => by
        refine ⟨hmono_of π q01.le q12.le q23.le, fun w hw => ?_⟩
        have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
            t (π j.succ) - t (π j.castSucc) = 0 ∧ v = x (π j.castSucc) - x (π j.succ) } =
            { x (π 0) - x (π 1), x (π 1) - x (π 2) } := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases p57_fin3_cases j with rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exfalso; change t (π 3) - t (π 2) = 0 at hj; linarith
          · rintro (rfl | rfl)
            · exact ⟨0, by simp [q01], rfl⟩
            · exact ⟨1, by simp [q12], rfl⟩
        rw [hS] at hw
        obtain ⟨α, hα, rfl⟩ := p57_mem_convexHull_pair hw
        change minkowskiInner ((1 - α) • (x (π 0) - x (π 1)) + α • (x (π 1) - x (π 2)))
          ((1 - α) • (x (π 0) - x (π 1)) + α • (x (π 1) - x (π 2))) < 0
        have hsum : (x (π 0) - x (π 1)) + (x (π 1) - x (π 2)) = x (π 0) - x (π 2) := by abel
        have ha : minkowskiInner (x (π 0) - x (π 1)) (x (π 0) - x (π 1)) < 0 :=
          hsp_pair _ _ (π.injective.ne (by decide))
        have hb : minkowskiInner (x (π 1) - x (π 2)) (x (π 1) - x (π 2)) < 0 :=
          hsp_pair _ _ (π.injective.ne (by decide))
        rw [← hsum] at hca hcb
        exact p57_three_tie_convex_neg ha hb hca hcb hα.1 hα.2
    by_cases hc1 : p02 ≤ p01 ∧ p02 ≤ p12
    · exact ⟨π₀, htie_hull π₀ ht01 ht12 ht23 hc1.1 hc1.2⟩
    · by_cases hc2 : p01 ≤ p02 ∧ p01 ≤ p12
      · let π₁ := π₀ * Equiv.swap (1 : Fin 4) 2
        have hp0 : π₁ 0 = π₀ 0 := rfl
        have hp1 : π₁ 1 = π₀ 2 := rfl
        have hp2 : π₁ 2 = π₀ 1 := rfl
        have hp3 : π₁ 3 = π₀ 3 := rfl
        refine ⟨π₁, htie_hull π₁ (by rw [hp0, hp1, ht01, ht12])
          (by rw [hp1, hp2, ht12]) (by rw [hp2, hp3]; linarith only [ht12, ht23]) ?_ ?_⟩
        · rw [hp0, hp1, hp2]; exact hc2.1
        · have hrev : y2 - y1 = -(y1 - y2) := by abel
          rw [hp0, hp1, hp2]; change minkowskiInner (y0 - y1) (y0 - y1) ≤
            minkowskiInner (y2 - y1) (y2 - y1)
          rw [hrev, hneg_self]; exact hc2.2
      · have hp12 : p12 ≤ p01 ∧ p12 ≤ p02 := by
          rcases not_and_or.mp hc1 with h | h <;> rcases not_and_or.mp hc2 with g | g <;>
            exact ⟨by linarith, by linarith⟩
        let π₁ := π₀ * Equiv.swap (0 : Fin 4) 1
        have hp0 : π₁ 0 = π₀ 1 := rfl
        have hp1 : π₁ 1 = π₀ 0 := rfl
        have hp2 : π₁ 2 = π₀ 2 := rfl
        have hp3 : π₁ 3 = π₀ 3 := rfl
        refine ⟨π₁, htie_hull π₁ (by rw [hp0, hp1, ht01])
          (by rw [hp1, hp2, ht01, ht12]) (by rw [hp2, hp3]; exact ht23) ?_ ?_⟩
        · have hrev : y1 - y0 = -(y0 - y1) := by abel
          rw [hp0, hp1, hp2]; change minkowskiInner (y1 - y2) (y1 - y2) ≤
            minkowskiInner (y1 - y0) (y1 - y0)
          rw [hrev, hneg_self]; exact hp12.1
        · rw [hp0, hp1, hp2]; exact hp12.2
  · have ht01 : t (π₀ 0) = t (π₀ 1) := by linarith only [e0]
    have ht12 : t (π₀ 1) < t (π₀ 2) := lt_of_le_of_ne hle12 (fun h => e1 (by linarith))
    have ht23 : t (π₀ 2) = t (π₀ 3) := by linarith only [e2]
    let d0 := x (π₀ 0) - x (π₀ 1); let d2 := x (π₀ 2) - x (π₀ 3)
    have h22 : ∀ (π : Equiv.Perm (Fin 4)),
        t (π 0) = t (π 1) → t (π 1) < t (π 2) → t (π 2) = t (π 3) →
        minkowskiInner (x (π 0) - x (π 1)) (x (π 2) - x (π 3)) ≤ 0 →
        (∀ j : Fin 3, 0 ≤ t (π j.succ) - t (π j.castSucc)) ∧
        ∀ w ∈ convexHull ℝ { v | ∃ j : Fin 3,
            t (π j.succ) - t (π j.castSucc) = 0 ∧
            v = x (π j.castSucc) - x (π j.succ) }, is_spacelike w :=
      fun π q01 q12 q23 hm => by
        refine ⟨hmono_of π q01.le q12.le q23.le, fun w hw => ?_⟩
        have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
            t (π j.succ) - t (π j.castSucc) = 0 ∧ v = x (π j.castSucc) - x (π j.succ) } =
            { x (π 0) - x (π 1), x (π 2) - x (π 3) } := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases p57_fin3_cases j with rfl | rfl | rfl
            · left; rfl
            · exfalso; change t (π 2) - t (π 1) = 0 at hj; linarith
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨0, by simp [q01], rfl⟩
            · exact ⟨2, by simp [q23], rfl⟩
        rw [hS] at hw
        obtain ⟨α, hα, rfl⟩ := p57_mem_convexHull_pair hw
        exact p57_two_tie_convex_neg (hsp_pair _ _ (π.injective.ne (by decide)))
          (hsp_pair _ _ (π.injective.ne (by decide))) hm hα.1 hα.2
    by_cases hm : minkowskiInner d0 d2 ≤ 0
    · exact ⟨π₀, h22 π₀ ht01 ht12 ht23 hm⟩
    · push Not at hm
      let π₁ := π₀ * Equiv.swap (2 : Fin 4) 3
      have hp0 : π₁ 0 = π₀ 0 := rfl
      have hp1 : π₁ 1 = π₀ 1 := rfl
      have hp2 : π₁ 2 = π₀ 3 := rfl
      have hp3 : π₁ 3 = π₀ 2 := rfl
      refine ⟨π₁, h22 π₁ (by rw [hp0, hp1, ht01])
        (by rw [hp1, hp2]; linarith only [ht12, ht23]) (by rw [hp2, hp3, ht23]) ?_⟩
      have hrev : x (π₁ 2) - x (π₁ 3) = -d2 := by rw [hp2, hp3]; dsimp [d2]; abel
      have hid0 : x (π₁ 0) - x (π₁ 1) = d0 := by rw [hp0, hp1]
      rw [hid0, hrev, p57_minkowskiInner_symm d0 (-d2), hneg_inner, p57_minkowskiInner_symm d2 d0]
      linarith
  · have ht01 : t (π₀ 0) = t (π₀ 1) := by linarith only [e0]
    have ht12 : t (π₀ 1) < t (π₀ 2) := lt_of_le_of_ne hle12 (fun h => e1 (by linarith))
    have ht23 : t (π₀ 2) < t (π₀ 3) := lt_of_le_of_ne hle23 (fun h => e2 (by linarith))
    refine ⟨π₀, hmono_of π₀ hle01 hle12 hle23, fun w hw => ?_⟩
    have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
        t (π₀ j.succ) - t (π₀ j.castSucc) = 0 ∧ v = x (π₀ j.castSucc) - x (π₀ j.succ) } =
        { x (π₀ 0) - x (π₀ 1) } := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases p57_fin3_cases j with rfl | rfl | rfl
        · rfl
        · exfalso; change t (π₀ 2) - t (π₀ 1) = 0 at hj; linarith
        · exfalso; change t (π₀ 3) - t (π₀ 2) = 0 at hj; linarith
      · rintro rfl; exact ⟨0, e0, rfl⟩
    rw [hS, convexHull_singleton, Set.mem_singleton_iff] at hw
    rw [hw]; exact hsp_pair _ _ (π₀.injective.ne (by decide))
  · have ht01 : t (π₀ 0) < t (π₀ 1) := lt_of_le_of_ne hle01 (fun h => e0 (by linarith))
    have ht12 : t (π₀ 1) = t (π₀ 2) := by linarith only [e1]
    have ht23 : t (π₀ 2) = t (π₀ 3) := by linarith only [e2]
    let y1 := x (π₀ 1); let y2 := x (π₀ 2); let y3 := x (π₀ 3)
    let p12 := minkowskiInner (y1 - y2) (y1 - y2)
    let p23 := minkowskiInner (y2 - y3) (y2 - y3)
    let p13 := minkowskiInner (y1 - y3) (y1 - y3)
    have htie_hull : ∀ (π : Equiv.Perm (Fin 4)),
        t (π 0) < t (π 1) → t (π 1) = t (π 2) → t (π 2) = t (π 3) →
        minkowskiInner (x (π 1) - x (π 3)) (x (π 1) - x (π 3)) ≤
          minkowskiInner (x (π 1) - x (π 2)) (x (π 1) - x (π 2)) →
        minkowskiInner (x (π 1) - x (π 3)) (x (π 1) - x (π 3)) ≤
          minkowskiInner (x (π 2) - x (π 3)) (x (π 2) - x (π 3)) →
        (∀ j : Fin 3, 0 ≤ t (π j.succ) - t (π j.castSucc)) ∧
        ∀ w ∈ convexHull ℝ { v | ∃ j : Fin 3,
            t (π j.succ) - t (π j.castSucc) = 0 ∧
            v = x (π j.castSucc) - x (π j.succ) }, is_spacelike w :=
      fun π q01 q12 q23 hca hcb => by
        refine ⟨hmono_of π q01.le q12.le q23.le, fun w hw => ?_⟩
        have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
            t (π j.succ) - t (π j.castSucc) = 0 ∧ v = x (π j.castSucc) - x (π j.succ) } =
            { x (π 1) - x (π 2), x (π 2) - x (π 3) } := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases p57_fin3_cases j with rfl | rfl | rfl
            · exfalso; change t (π 1) - t (π 0) = 0 at hj; linarith
            · left; rfl
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨1, by simp [q12], rfl⟩
            · exact ⟨2, by simp [q23], rfl⟩
        rw [hS] at hw
        obtain ⟨α, hα, rfl⟩ := p57_mem_convexHull_pair hw
        change minkowskiInner ((1 - α) • (x (π 1) - x (π 2)) + α • (x (π 2) - x (π 3)))
          ((1 - α) • (x (π 1) - x (π 2)) + α • (x (π 2) - x (π 3))) < 0
        have hsum : (x (π 1) - x (π 2)) + (x (π 2) - x (π 3)) = x (π 1) - x (π 3) := by abel
        have ha : minkowskiInner (x (π 1) - x (π 2)) (x (π 1) - x (π 2)) < 0 :=
          hsp_pair _ _ (π.injective.ne (by decide))
        have hb : minkowskiInner (x (π 2) - x (π 3)) (x (π 2) - x (π 3)) < 0 :=
          hsp_pair _ _ (π.injective.ne (by decide))
        rw [← hsum] at hca hcb
        exact p57_three_tie_convex_neg ha hb hca hcb hα.1 hα.2
    by_cases hc1 : p13 ≤ p12 ∧ p13 ≤ p23
    · exact ⟨π₀, htie_hull π₀ ht01 ht12 ht23 hc1.1 hc1.2⟩
    · by_cases hc2 : p12 ≤ p13 ∧ p12 ≤ p23
      · let π₁ := π₀ * Equiv.swap (2 : Fin 4) 3
        have hp0 : π₁ 0 = π₀ 0 := rfl
        have hp1 : π₁ 1 = π₀ 1 := rfl
        have hp2 : π₁ 2 = π₀ 3 := rfl
        have hp3 : π₁ 3 = π₀ 2 := rfl
        refine ⟨π₁, htie_hull π₁ (by rw [hp0, hp1]; exact ht01)
          (by rw [hp1, hp2, ht12, ht23]) (by rw [hp2, hp3, ht23]) ?_ ?_⟩
        · rw [hp1, hp2, hp3]; exact hc2.1
        · have hrev : y3 - y2 = -(y2 - y3) := by abel
          rw [hp1, hp2, hp3]; change minkowskiInner (y1 - y2) (y1 - y2) ≤
            minkowskiInner (y3 - y2) (y3 - y2)
          rw [hrev, hneg_self]; exact hc2.2
      · have hp23 : p23 ≤ p12 ∧ p23 ≤ p13 := by
          rcases not_and_or.mp hc1 with h | h <;> rcases not_and_or.mp hc2 with g | g <;>
            exact ⟨by linarith, by linarith⟩
        let π₁ := π₀ * Equiv.swap (1 : Fin 4) 2
        have hp0 : π₁ 0 = π₀ 0 := rfl
        have hp1 : π₁ 1 = π₀ 2 := rfl
        have hp2 : π₁ 2 = π₀ 1 := rfl
        have hp3 : π₁ 3 = π₀ 3 := rfl
        refine ⟨π₁, htie_hull π₁ (by rw [hp0, hp1]; linarith only [ht01, ht12])
          (by rw [hp1, hp2, ht12]) (by rw [hp2, hp3, ht12, ht23]) ?_ ?_⟩
        · have hrev : y2 - y1 = -(y1 - y2) := by abel
          rw [hp1, hp2, hp3]; change minkowskiInner (y2 - y3) (y2 - y3) ≤
            minkowskiInner (y2 - y1) (y2 - y1)
          rw [hrev, hneg_self]; exact hp23.1
        · rw [hp1, hp2, hp3]; exact hp23.2
  · have ht01 : t (π₀ 0) < t (π₀ 1) := lt_of_le_of_ne hle01 (fun h => e0 (by linarith))
    have ht12 : t (π₀ 1) = t (π₀ 2) := by linarith only [e1]
    have ht23 : t (π₀ 2) < t (π₀ 3) := lt_of_le_of_ne hle23 (fun h => e2 (by linarith))
    refine ⟨π₀, hmono_of π₀ hle01 hle12 hle23, fun w hw => ?_⟩
    have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
        t (π₀ j.succ) - t (π₀ j.castSucc) = 0 ∧ v = x (π₀ j.castSucc) - x (π₀ j.succ) } =
        { x (π₀ 1) - x (π₀ 2) } := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases p57_fin3_cases j with rfl | rfl | rfl
        · exfalso; change t (π₀ 1) - t (π₀ 0) = 0 at hj; linarith
        · rfl
        · exfalso; change t (π₀ 3) - t (π₀ 2) = 0 at hj; linarith
      · rintro rfl; exact ⟨1, e1, rfl⟩
    rw [hS, convexHull_singleton, Set.mem_singleton_iff] at hw
    rw [hw]; exact hsp_pair _ _ (π₀.injective.ne (by decide))
  · have ht01 : t (π₀ 0) < t (π₀ 1) := lt_of_le_of_ne hle01 (fun h => e0 (by linarith))
    have ht12 : t (π₀ 1) < t (π₀ 2) := lt_of_le_of_ne hle12 (fun h => e1 (by linarith))
    have ht23 : t (π₀ 2) = t (π₀ 3) := by linarith only [e2]
    refine ⟨π₀, hmono_of π₀ hle01 hle12 hle23, fun w hw => ?_⟩
    have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
        t (π₀ j.succ) - t (π₀ j.castSucc) = 0 ∧ v = x (π₀ j.castSucc) - x (π₀ j.succ) } =
        { x (π₀ 2) - x (π₀ 3) } := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases p57_fin3_cases j with rfl | rfl | rfl
        · exfalso; change t (π₀ 1) - t (π₀ 0) = 0 at hj; linarith
        · exfalso; change t (π₀ 2) - t (π₀ 1) = 0 at hj; linarith
        · rfl
      · rintro rfl; exact ⟨2, e2, rfl⟩
    rw [hS, convexHull_singleton, Set.mem_singleton_iff] at hw
    rw [hw]; exact hsp_pair _ _ (π₀.injective.ne (by decide))
  · refine ⟨π₀, hmono_of π₀ hle01 hle12 hle23, fun w hw => ?_⟩
    have hS : { v : Fin 4 → ℝ | ∃ j : Fin 3,
        t (π₀ j.succ) - t (π₀ j.castSucc) = 0 ∧ v = x (π₀ j.castSucc) - x (π₀ j.succ) } = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, _⟩
      rcases p57_fin3_cases j with rfl | rfl | rfl <;> contradiction
    rw [hS, convexHull_empty] at hw; exact False.elim hw

private lemma p57_complex_lorentz_inv (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : Aᵀ * minkowskiMetric * A = minkowskiMetric) :
    A * (minkowskiMetric * Aᵀ * minkowskiMetric) = 1 ∧
    (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
  have hsq : minkowskiMetric * minkowskiMetric = 1 := by
    ext i j; rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases p57_fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]
  have hL : (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
    have h1 : (minkowskiMetric * Aᵀ * minkowskiMetric) * A =
        minkowskiMetric * (Aᵀ * minkowskiMetric * A) := by simp [Matrix.mul_assoc]
    rw [h1, hA, hsq]
  exact ⟨mul_eq_one_comm.mpr hL, hL⟩

private noncomputable def p57_cBoostZ (θ : ℝ) : SpecialSpecialComplexLorentzGroup :=
  let M := complex_boost_z θ
  have hL := complex_boost_z_is_lorentz θ
  ⟨{ val := M, inv := minkowskiMetric * Mᵀ * minkowskiMetric,
     val_inv := (p57_complex_lorentz_inv M hL).1,
     inv_val := (p57_complex_lorentz_inv M hL).2 }, hL, complex_boost_z_det θ⟩

private noncomputable def p57_realLorentzC (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM_lor : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal)
    (hM_det : M.det = 1) : SpecialSpecialComplexLorentzGroup :=
  let MC : Matrix (Fin 4) (Fin 4) ℂ := M.map Complex.ofReal
  have hMC_lor : MCᵀ * minkowskiMetric * MC = minkowskiMetric := by
    have hm : minkowskiMetricReal.map Complex.ofReal = minkowskiMetric := by
      ext i j; rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases p57_fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [minkowskiMetricReal, minkowskiMetric]
    have h1 := congrArg (fun X => X.map Complex.ofReal) hM_lor
    have hmt : (Mᵀ).map Complex.ofReal = MCᵀ := rfl
    have hmul : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B => by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [hmul, hmul, hmt, hm] at h1
    exact h1
  have hMC_det : MC.det = 1 := by
    have h1 : MC = (algebraMap ℝ ℂ).mapMatrix M := rfl
    rw [h1, ← RingHom.map_det (algebraMap ℝ ℂ) M, hM_det]; simp
  ⟨{ val := MC, inv := minkowskiMetric * MCᵀ * minkowskiMetric,
     val_inv := (p57_complex_lorentz_inv MC hMC_lor).1,
     inv_val := (p57_complex_lorentz_inv MC hMC_lor).2 }, hMC_lor, hMC_det⟩

private noncomputable def p57_cylCfg (x₀ : Fin 4 → Fin 4 → ℝ) (lam φ r : ℝ) :
    Fin 4 → Fin 4 → ℂ := fun i μ =>
  if μ = 0 then
    (lam * x₀ i 0 : ℂ) +
      (r : ℂ) * (p57_cylReShift φ i : ℂ) +
      Complex.I * ((r * p57_cylT φ i : ℝ) : ℂ)
  else (x₀ i μ : ℂ)

private lemma p57_cylCfg_eq_affine (x₀ : Fin 4 → Fin 4 → ℝ) (lam φ r : ℝ) :
    p57_cylCfg x₀ lam φ r = fun i μ =>
      coeReal 4 (p57_xDamp x₀ lam) i μ +
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * p57_w0 i μ := by
  ext i μ
  rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
  · have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
        (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [p57_cylCfg, p57_cylReShift, p57_cylT, coeReal, p57_xDamp, p57_w0]
    simp only [hexp]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · dsimp [p57_cylCfg, coeReal, p57_xDamp, p57_w0]; simp
  · dsimp [p57_cylCfg, coeReal, p57_xDamp, p57_w0]; simp
  · dsimp [p57_cylCfg, coeReal, p57_xDamp, p57_w0]; simp

private lemma p57_realLorentzC_mulVec_sub (M : Matrix (Fin 4) (Fin 4) ℝ)
    (reV : Fin 4 → ℝ) (c : ℝ) :
    (M.map Complex.ofReal) *ᵥ
        (fun μ => (reV μ : ℂ) - Complex.I * (c : ℂ) * (if μ = 0 then 1 else 0)) =
      fun μ => (((M *ᵥ reV) μ : ℝ) : ℂ) -
        Complex.I * ((c * (M *ᵥ ![1, 0, 0, 0]) μ : ℝ) : ℂ) := by
  ext μ
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_four]
  ring

private lemma p57_cBoostZ_neg_im (θ : ℝ) (reV imV : Fin 4 → ℝ) :
    (fun μ => -((complex_boost_z θ *ᵥ
        fun ν => (reV ν : ℂ) - Complex.I * (imV ν : ℂ)) μ).im) =
      fun μ => match μ with
        | 0 => Real.sin θ * reV 3 + Real.cos θ * imV 0
        | 1 => imV 1
        | 2 => imV 2
        | 3 => Real.sin θ * reV 0 + Real.cos θ * imV 3 := by
  ext μ
  rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [complex_boost_z, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  ring

private lemma p57_xDamp_cyl_open_nbhd {x₀ : Fin 4 → Fin 4 → ℝ} (hx₀ : x₀ ∈ totallySpacelike4)
    {lam₀ φ₀ : ℝ} (hlam₀ : |lam₀| ≤ 1) :
    ∃ (U : Set (ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (lam₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p57_cylCfg x₀ p.1 p.2 r ∈ permutedExtendedTube 4 := by
  obtain ⟨π, hΔ_nn, hK_sp⟩ := p57_exists_perm_spacelike_tied_hull hx₀ φ₀
  let xd₀ := p57_xDamp x₀ lam₀
  let S : Set (Fin 4 → ℝ) := { v | ∃ j : Fin 3,
    p57_cylT φ₀ (π j.succ) - p57_cylT φ₀ (π j.castSucc) = 0 ∧
    v = xd₀ (π j.castSucc) - xd₀ (π j.succ) }
  have hS_fin : S.Finite :=
    (Set.finite_range fun j : Fin 3 => xd₀ (π j.castSucc) - xd₀ (π j.succ)).subset fun v hv => by
      rcases hv with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  let K : Set (Fin 4 → ℝ) := convexHull ℝ S
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS_fin
  have hK_conv : Convex ℝ K := convex_convexHull ℝ S
  have hK_sp_xd : ∀ w ∈ K, is_spacelike w := by
    let S₀ : Set (Fin 4 → ℝ) := { v | ∃ j : Fin 3,
      p57_cylT φ₀ (π j.succ) - p57_cylT φ₀ (π j.castSucc) = 0 ∧
      v = x₀ (π j.castSucc) - x₀ (π j.succ) }
    let dampMap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun v μ => if μ = 0 then lam₀ * v 0 else v μ
        map_add' := fun u v => by ext μ; by_cases hμ : μ = 0 <;> simp [hμ]; ring
        map_smul' := fun c u => by ext μ; by_cases hμ : μ = 0 <;> simp [hμ]; ring }
    have hS_im : S = dampMap '' S₀ := by
      ext w; constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨x₀ (π j.castSucc) - x₀ (π j.succ), ⟨j, hj, rfl⟩, ?_⟩
        ext μ; by_cases hμ : μ = 0
        · subst hμ; simp [dampMap, xd₀, p57_xDamp]; ring
        · simp [dampMap, xd₀, p57_xDamp, hμ]
      · rintro ⟨v, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨j, hj, ?_⟩
        ext μ; by_cases hμ : μ = 0
        · subst hμ; simp [dampMap, xd₀, p57_xDamp]; ring
        · simp [dampMap, xd₀, p57_xDamp, hμ]
    intro w hw
    have hKeq : K = convexHull ℝ (dampMap '' S₀) := by dsimp [K]; rw [hS_im]
    rw [hKeq, ← dampMap.image_convexHull] at hw
    rcases hw with ⟨u, hu, rfl⟩
    have hu_sp := hK_sp u hu
    change minkowskiInner u u < 0 at hu_sp
    change minkowskiInner (dampMap u) (dampMap u) < 0
    rw [minkowskiInner_explicit] at hu_sp ⊢
    simp only [dampMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fin.reduceEq]
    have hsq : lam₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam₀]
    have hle : (lam₀ * u 0) * (lam₀ * u 0) ≤ u 0 * u 0 := by
      have := sq_nonneg (u 0); nlinarith
    linarith
  obtain ⟨M, hM_lor, hM_det, _, hMe0, hM_wedge⟩ :=
    p57_exists_orthochronous_z_wedge K hK_comp hK_conv hK_sp_xd
  let uM : Fin 4 → ℝ := M *ᵥ ![1, 0, 0, 0]
  let wVec : Fin 3 → Fin 4 → ℝ := fun j => M *ᵥ (xd₀ (π j.castSucc) - xd₀ (π j.succ))
  let Δ₀ : Fin 3 → ℝ := fun j => p57_cylT φ₀ (π j.succ) - p57_cylT φ₀ (π j.castSucc)
  have hκ_step : ∀ j : Fin 3, ∃ κj : ℝ, 0 < κj ∧ ∀ κ : ℝ, 0 < κ → κ < κj →
      (fun μ => match μ with
        | 0 => κ * wVec j 3 + Δ₀ j * uM 0
        | 1 => Δ₀ j * uM 1
        | 2 => Δ₀ j * uM 2
        | 3 => κ * wVec j 0 + Δ₀ j * uM 3) ∈ forward_light_cone := fun j => by
    rcases eq_or_lt_of_le (hΔ_nn j) with hj0 | hjpos
    · have hjS : xd₀ (π j.castSucc) - xd₀ (π j.succ) ∈ K :=
        subset_convexHull ℝ S ⟨j, hj0.symm, rfl⟩
      have hwj := hM_wedge _ hjS
      change |(wVec j) 0| < (wVec j) 3 at hwj
      refine ⟨1, zero_lt_one, fun κ hκ _ => ?_⟩
      have hΔz : Δ₀ j = 0 := hj0.symm
      have hw3 : 0 < wVec j 3 := (abs_nonneg _).trans_lt hwj
      have hw_sq : wVec j 0 ^ 2 < wVec j 3 ^ 2 := by
        rw [← sq_abs (wVec j 0)]
        exact sq_lt_sq' (by linarith [abs_nonneg (wVec j 0)]) hwj
      refine ⟨by simp [hΔz, mul_pos hκ hw3], ?_⟩
      rw [minkowskiInner_explicit]
      dsimp only
      rw [hΔz]
      simp only [zero_mul, add_zero, sub_zero]
      have hid : κ * wVec j 3 * (κ * wVec j 3) - κ * wVec j 0 * (κ * wVec j 0) =
          κ ^ 2 * (wVec j 3 ^ 2 - wVec j 0 ^ 2) := by ring
      rw [hid]; exact mul_pos (sq_pos_of_pos hκ) (sub_pos.mpr hw_sq)
    · let g : ℝ → (Fin 4 → ℝ) := fun κ μ => match μ with
        | 0 => κ * wVec j 3 + Δ₀ j * uM 0
        | 1 => Δ₀ j * uM 1
        | 2 => Δ₀ j * uM 2
        | 3 => κ * wVec j 0 + Δ₀ j * uM 3
      have hg_cont : Continuous g := by
        refine continuous_pi fun μ => ?_
        rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
        · exact (continuous_id.mul continuous_const).add continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_id.mul continuous_const).add continuous_const
      have hg0 : g 0 ∈ forward_light_cone := by
        have hgeq : g 0 = Δ₀ j • uM := by
          ext μ; rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [g]
        rw [hgeq]
        refine ⟨mul_pos hjpos hMe0.1, ?_⟩
        have hsm : minkowskiInner (Δ₀ j • uM) (Δ₀ j • uM) = Δ₀ j ^ 2 * minkowskiInner uM uM := by
          simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsm]; exact mul_pos (sq_pos_of_pos hjpos) hMe0.2
      obtain ⟨κj, hκj_pos, hκj_sub⟩ :=
        Metric.isOpen_iff.mp (forward_light_cone_isOpen.preimage hg_cont) 0 hg0
      refine ⟨κj, hκj_pos, fun κ hκ hlt => hκj_sub ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hκ.le]; exact hlt
  choose κf hκf_pos hκf_mem using hκ_step
  let κ : ℝ := min (κf 0) (min (κf 1) (κf 2)) / 2
  have hκ_pos : 0 < κ := half_pos (lt_min (hκf_pos 0) (lt_min (hκf_pos 1) (hκf_pos 2)))
  have hκ_lt : ∀ j : Fin 3, κ < κf j := fun j => by
    have hle : min (κf 0) (min (κf 1) (κf 2)) ≤ κf j := by
      rcases p57_fin3_cases j with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact (half_lt_self (lt_min (hκf_pos 0) (lt_min (hκf_pos 1) (hκf_pos 2)))).trans_le hle
  let cylReDiff : Fin 3 → ((ℝ × ℝ) × ℝ) → Fin 4 → ℝ := fun j q μ =>
    if μ = 0 then
      q.1.1 * (x₀ (π j.castSucc) 0 - x₀ (π j.succ) 0) +
        q.2 * (p57_cylReShift q.1.2 (π j.castSucc) - p57_cylReShift q.1.2 (π j.succ))
    else x₀ (π j.castSucc) μ - x₀ (π j.succ) μ
  let cylΔ : Fin 3 → (ℝ × ℝ) → ℝ := fun j p =>
    p57_cylT p.2 (π j.succ) - p57_cylT p.2 (π j.castSucc)
  let F : Fin 3 → ((ℝ × ℝ) × ℝ) → Fin 4 → ℝ := fun j q μ =>
    let mv := M *ᵥ cylReDiff j q
    let Δ := cylΔ j q.1
    match μ with
    | 0 => κ * p57_sincFun (κ * q.2) * mv 3 + Real.cos (κ * q.2) * Δ * uM 0
    | 1 => Δ * uM 1
    | 2 => Δ * uM 2
    | 3 => κ * p57_sincFun (κ * q.2) * mv 0 + Real.cos (κ * q.2) * Δ * uM 3
  have h_re_cont : ∀ j : Fin 3, Continuous (cylReDiff j) := fun j => by
    refine continuous_pi fun μ => ?_
    by_cases hμ : μ = 0
    · subst hμ; simp only [cylReDiff, ↓reduceIte]
      have hc1 : Continuous fun q : (ℝ × ℝ) × ℝ =>
          q.1.1 * (x₀ (π j.castSucc) 0 - x₀ (π j.succ) 0) :=
        (continuous_fst.comp continuous_fst).mul continuous_const
      have hsh : ∀ i : Fin 4, Continuous fun q : (ℝ × ℝ) × ℝ => p57_cylReShift q.1.2 i := fun i =>
        ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).mul continuous_const).sub
          ((Real.continuous_sin.comp (continuous_snd.comp continuous_fst)).mul continuous_const)
      exact hc1.add (continuous_snd.mul ((hsh _).sub (hsh _)))
    · simp only [cylReDiff, ite_eq_right hμ]; exact continuous_const
  have hΔ_cont : ∀ j : Fin 3, Continuous (cylΔ j) := fun j => by
    have ht : ∀ i : Fin 4, Continuous fun p : ℝ × ℝ => p57_cylT p.2 i := fun i =>
      ((Real.continuous_sin.comp continuous_snd).mul continuous_const).add
        ((Real.continuous_cos.comp continuous_snd).mul continuous_const)
    exact (ht _).sub (ht _)
  have hF_cont : ∀ j : Fin 3, Continuous (F j) := fun j => by
    have hmv : ∀ μ : Fin 4, Continuous fun q : (ℝ × ℝ) × ℝ => (M *ᵥ cylReDiff j q) μ := fun μ => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      exact (((continuous_const.mul ((continuous_apply 0).comp (h_re_cont j))).add
        (continuous_const.mul ((continuous_apply 1).comp (h_re_cont j)))).add
        (continuous_const.mul ((continuous_apply 2).comp (h_re_cont j)))).add
        (continuous_const.mul ((continuous_apply 3).comp (h_re_cont j)))
    have hΔq : Continuous fun q : (ℝ × ℝ) × ℝ => cylΔ j q.1 :=
      (hΔ_cont j).comp continuous_fst
    have hsinc : Continuous fun q : (ℝ × ℝ) × ℝ => p57_sincFun (κ * q.2) :=
      p57_continuous_sincFun.comp (continuous_const.mul continuous_snd)
    have hcos : Continuous fun q : (ℝ × ℝ) × ℝ => Real.cos (κ * q.2) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_snd)
    refine continuous_pi fun μ => ?_
    rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact ((continuous_const.mul hsinc).mul (hmv 3)).add ((hcos.mul hΔq).mul continuous_const)
    · exact hΔq.mul continuous_const
    · exact hΔq.mul continuous_const
    · exact ((continuous_const.mul hsinc).mul (hmv 0)).add ((hcos.mul hΔq).mul continuous_const)
  have hF0 : ∀ j : Fin 3, F j ((lam₀, φ₀), 0) ∈ forward_light_cone := fun j => by
    have hre0 : cylReDiff j ((lam₀, φ₀), 0) = xd₀ (π j.castSucc) - xd₀ (π j.succ) := by
      ext μ; by_cases hμ : μ = 0
      · subst hμ; simp [cylReDiff, xd₀, p57_xDamp]; ring
      · simp [cylReDiff, xd₀, p57_xDamp, hμ]
    have hΔ0' : cylΔ j (lam₀, φ₀) = Δ₀ j := rfl
    have h0eq : F j ((lam₀, φ₀), 0) = fun μ => match μ with
        | 0 => κ * wVec j 3 + Δ₀ j * uM 0
        | 1 => Δ₀ j * uM 1
        | 2 => Δ₀ j * uM 2
        | 3 => κ * wVec j 0 + Δ₀ j * uM 3 := by
      ext μ
      rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;>
        simp [F, hre0, hΔ0', wVec, p57_sincFun]
    rw [h0eq]; exact hκf_mem j κ hκ_pos (hκ_lt j)
  let S_open : Set ((ℝ × ℝ) × ℝ) := ⋂ j : Fin 3, (F j) ⁻¹' forward_light_cone
  have hS_open : IsOpen S_open :=
    isOpen_iInter_of_finite fun j => forward_light_cone_isOpen.preimage (hF_cont j)
  rcases isOpen_prod_iff.mp hS_open (lam₀, φ₀) 0 (Set.mem_iInter.mpr hF0) with
    ⟨U₁, V₁, hU₁_open, hV₁_open, hU₁_mem, hV₁_mem, hUV⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV₁_open 0 hV₁_mem
  refine ⟨U₁, δ, hU₁_open, hU₁_mem, hδ_pos, fun p hp r hr => ?_⟩
  have hqS : (p, r) ∈ S_open := hUV (Set.mk_mem_prod hp (hδ_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le]; exact hr.2)))
  let MC := p57_realLorentzC M hM_lor hM_det
  let Λ := p57_cBoostZ (κ * r) * MC
  rw [mem_permutedExtendedTube_iff]
  refine ⟨π, Set.mem_iUnion.mpr ⟨Λ⁻¹, Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π), ?_, inv_smul_smul _ _⟩⟩
  intro j hj
  have hj_lt3 : j.val < 3 := by omega
  let j3 : Fin 3 := ⟨j.val, hj_lt3⟩
  have hFj : F j3 (p, r) ∈ forward_light_cone := Set.mem_iInter.mp hqS j3
  have hdiff_eq : (p57_cylCfg x₀ p.1 p.2 r ∘ π) j -
      (p57_cylCfg x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩ =
      fun μ => (cylReDiff j3 (p, r) μ : ℂ) -
        Complex.I * ((r * cylΔ j3 p : ℝ) : ℂ) * (if μ = 0 then 1 else 0) := by
    ext μ
    rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
    · change p57_cylCfg x₀ p.1 p.2 r (π j) 0 -
          p57_cylCfg x₀ p.1 p.2 r (π ⟨j.val + 1, hj⟩) 0 =
        (cylReDiff j3 (p, r) 0 : ℂ) - Complex.I * ((r * cylΔ j3 p : ℝ) : ℂ) * 1
      dsimp [p57_cylCfg, cylReDiff, cylΔ, j3]; push_cast; ring
    · simp [p57_cylCfg, cylReDiff, j3]
    · simp [p57_cylCfg, cylReDiff, j3]
    · simp [p57_cylCfg, cylReDiff, j3]
  have hMC_diff : MC.val.val *ᵥ (fun μ => (cylReDiff j3 (p, r) μ : ℂ) -
        Complex.I * ((r * cylΔ j3 p : ℝ) : ℂ) * (if μ = 0 then 1 else 0)) =
      fun μ => (((M *ᵥ cylReDiff j3 (p, r)) μ : ℝ) : ℂ) -
        Complex.I * (((r * cylΔ j3 p) * uM μ : ℝ) : ℂ) := by
    simpa [MC, p57_realLorentzC, uM, Complex.ofReal_mul] using
      p57_realLorentzC_mulVec_sub M (cylReDiff j3 (p, r)) (r * cylΔ j3 p)
  have him_eq : (fun μ => -((Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π) j -
      Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩) μ).im) = r • F j3 (p, r) := by
    have hmv : Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π) j -
        Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩ =
        complex_boost_z (κ * r) *ᵥ (MC.val.val *ᵥ
          ((p57_cylCfg x₀ p.1 p.2 r ∘ π) j -
            (p57_cylCfg x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩)) := by
      change (p57_cBoostZ (κ * r) * MC).val.val *ᵥ (p57_cylCfg x₀ p.1 p.2 r ∘ π) j -
          (p57_cBoostZ (κ * r) * MC).val.val *ᵥ
            (p57_cylCfg x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩ = _
      rw [← Matrix.mulVec_sub]
      change (complex_boost_z (κ * r) * MC.val.val) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec]
    rw [hmv, hdiff_eq, hMC_diff,
      p57_cBoostZ_neg_im (κ * r) (M *ᵥ cylReDiff j3 (p, r)) (fun ν => (r * cylΔ j3 p) * uM ν)]
    have hsin : Real.sin (κ * r) = r * (κ * p57_sincFun (κ * r)) :=
      p57_mul_sincFun_of_ne hr.1.ne'
    ext μ
    rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, F]
    · linear_combination ((M *ᵥ cylReDiff j3 (p, r)) 3) * hsin
    · ring
    · ring
    · linear_combination ((M *ᵥ cylReDiff j3 (p, r)) 0) * hsin
  change (fun μ => -((Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π) j -
      Λ • (p57_cylCfg x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩) μ).im) ∈ forward_light_cone
  rw [him_eq]
  refine ⟨mul_pos hr.1 hFj.1, ?_⟩
  have hsm : minkowskiInner (r • F j3 (p, r)) (r • F j3 (p, r)) =
      r ^ 2 * minkowskiInner (F j3 (p, r)) (F j3 (p, r)) := by
    simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsm]; exact mul_pos (sq_pos_of_pos hr.1) hFj.2

private lemma p57_exists_uniform_cyl_radius {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      ∀ lam ∈ Set.Icc lam₀ 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        p57_cylCfg x₀ lam φ r ∈ permutedExtendedTube 4 := by
  classical
  let K : Set (ℝ × ℝ) := Set.Icc lam₀ 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let hnb := fun (p : ℝ × ℝ) (hp : |p.1| ≤ 1) =>
    p57_xDamp_cyl_open_nbhd hx₀ (lam₀ := p.1) (φ₀ := p.2) hp
  let Ufn : (ℝ × ℝ) → Set (ℝ × ℝ) := fun p =>
    if hp : |p.1| ≤ 1 then (hnb p hp).choose else ∅
  let δfn : (ℝ × ℝ) → ℝ := fun p =>
    if hp : |p.1| ≤ 1 then (hnb p hp).choose_spec.choose else 1
  have hU_open : ∀ p, IsOpen (Ufn p) := fun p => by
    dsimp [Ufn]; split_ifs with hp
    · exact (hnb p hp).choose_spec.choose_spec.1
    · exact isOpen_empty
  have hδ_pos : ∀ p, 0 < δfn p := fun p => by
    dsimp [δfn]; split_ifs with hp
    · exact (hnb p hp).choose_spec.choose_spec.2.2.1
    · exact zero_lt_one
  have hcover : K ⊆ ⋃ p, Ufn p := fun p hp => by
    have hlab : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1, hlam₀.1], hp.1.2⟩
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    dsimp [Ufn]; rw [dite_eq_left hlab]
    exact (hnb p hlab).choose_spec.choose_spec.2.1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Ufn hU_open hcover
  have hmem0 : (lam₀, (0 : ℝ)) ∈ K :=
    ⟨⟨le_rfl, hlam₀.2.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  have hne : t.Nonempty := by
    rcases Set.mem_iUnion₂.mp (ht hmem0) with ⟨q, hqt, _⟩
    exact ⟨q, hqt⟩
  let r₁ : ℝ := (t.image δfn).min' (hne.image _)
  have hr₁_pos : 0 < r₁ := by
    rw [Finset.lt_min'_iff]; rintro _ hq; rcases Finset.mem_image.mp hq with ⟨q, _, rfl⟩
    exact hδ_pos q
  refine ⟨r₁, hr₁_pos, fun r hr lam hlam φ hφ => ?_⟩
  have hmemK : ((lam, φ) : ℝ × ℝ) ∈ K := ⟨hlam, hφ⟩
  rcases Set.mem_iUnion₂.mp (ht hmemK) with ⟨q, hqt, hmem⟩
  have hqab : |q.1| ≤ 1 := by
    by_contra hnq; dsimp [Ufn] at hmem; rw [dite_eq_right hnq] at hmem; exact hmem
  have hr_lt : r < δfn q :=
    hr.2.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqt))
  dsimp [Ufn] at hmem; rw [dite_eq_left hqab] at hmem
  dsimp [δfn] at hr_lt; rw [dite_eq_left hqab] at hr_lt
  exact (hnb q hqab).choose_spec.choose_spec.2.2.2 (lam, φ) hmem r ⟨hr.1, hr_lt⟩

private lemma p57_exists_uniform_ball_of_compact_subset_open {α : Type*} [PseudoMetricSpace α]
    {K O : Set α} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ K, Metric.ball q ρ ⊆ O := by
  by_cases hKne : K.Nonempty
  · have hpt : ∀ p : K, ∃ r : ℝ, 0 < r ∧ Metric.ball p.1 r ⊆ O := fun p =>
      Metric.isOpen_iff.mp hO p.1 (hKO p.2)
    choose r hr_pos hr_sub using hpt
    have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (r p / 2) := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨q, hq⟩))⟩
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      rcases hKne with ⟨q₀, hq₀⟩
      rcases Set.mem_iUnion₂.mp (hF hq₀) with ⟨p, hpF, _⟩
      exact ⟨p, hpF⟩
    let ρ : ℝ := F.inf' hFne (fun p => r p / 2)
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hFne).mpr fun p _ => half_pos (hr_pos p)
    refine ⟨ρ, hρ_pos, fun q hq x hx => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF hq) with ⟨p, hpF, hqp⟩
    have hρ_le : ρ ≤ r p / 2 := Finset.inf'_le (fun p : K => r p / 2) hpF
    have hxp : dist x p.1 < r p := by
      have h1 : dist x q < ρ := Metric.mem_ball.mp hx
      have h2 : dist q p.1 < r p / 2 := Metric.mem_ball.mp hqp
      linarith [dist_triangle x q p.1]
    exact hr_sub p (Metric.mem_ball.mpr hxp)
  · refine ⟨1, zero_lt_one, fun q hq => False.elim (hKne ⟨q, hq⟩)⟩

private def p57_hartogsγ (r₀ : ℝ) (z : Fin 4 → Fin 4 → ℂ) (u : ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i μ => z i μ + ((r₀ : ℂ) * u) * p57_w0 i μ

private lemma p57_contDiff_hartogsγ (r₀ : ℝ) :
    ContDiff ℂ 1 (Function.uncurry (p57_hartogsγ r₀)) := by
  have h_eq : Function.uncurry (p57_hartogsγ r₀) =
      fun q : (Fin 4 → Fin 4 → ℂ) × ℂ =>
        q.1 + fun i μ => ((r₀ : ℂ) * q.2) * p57_w0 i μ := rfl
  rw [h_eq]
  refine contDiff_fst.add (contDiff_pi.mpr fun i => contDiff_pi.mpr fun μ => ?_)
  exact (contDiff_const.mul contDiff_snd).mul contDiff_const

private lemma p57_hartogs_sphere_mem {x₀ : Fin 4 → Fin 4 → ℝ} {r₀ lam : ℝ} {u : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (hcyl : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      p57_cylCfg x₀ lam φ r₀ ∈ permutedExtendedTube 4) :
    p57_hartogsγ r₀ (coeReal 4 (p57_xDamp x₀ lam)) u ∈ permutedExtendedTube 4 := by
  let θ : ℝ := Complex.arg u
  let φ : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [φ]; split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) = u := by
    have hnorm : (‖u‖ : ℂ) = 1 := by simp [mem_sphere_zero_iff_norm.mp hu]
    have harg := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm, one_mul] at harg
    dsimp [φ]; split_ifs with h0
    · exact harg
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, harg]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I]; simp
      rw [h2pi, mul_one]
  have hcfg : p57_hartogsγ r₀ (coeReal 4 (p57_xDamp x₀ lam)) u = p57_cylCfg x₀ lam φ r₀ := by
    rw [p57_cylCfg_eq_affine]; ext i μ; dsimp [p57_hartogsγ]; rw [hexp]
  rw [hcfg]; exact hcyl φ hφ_mem

private lemma p57_exists_hartogs_cfg_extension {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) :
    ∃ lam₀ : ℝ, lam₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ W_cfg : Set (Fin 4 → Fin 4 → ℂ),
        IsOpen W_cfg ∧
        (∀ lam ∈ Set.Icc lam₀ 1, coeReal 4 (p57_xDamp x₀ lam) ∈ W_cfg) ∧
        Metric.ball (coeReal 4 (p57_xDamp x₀ lam₀)) ρ₀ ⊆ W_cfg ∩ permutedExtendedTube 4 ∧
        ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
          ∃ G_cfg : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ G_cfg W_cfg ∧
            Set.EqOn G_cfg (f ∘ invariantMap4)
              (Metric.ball (coeReal 4 (p57_xDamp x₀ lam₀)) ρ₀) := by
  classical
  obtain ⟨lam₀, hlam₀, hbase_pet⟩ := p57_exists_lam0_mem_permutedExtendedTube hx₀
  have hlam₀_01 : lam₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hlam₀.1, by linarith [hlam₀.2]⟩
  obtain ⟨r₁, hr₁_pos, hcyl_r1⟩ := p57_exists_uniform_cyl_radius hx₀ hlam₀_01
  let p_base : Fin 4 → Fin 4 → ℂ := coeReal 4 (p57_xDamp x₀ lam₀)
  let Φ : (ℝ × ℂ) → Fin 4 → Fin 4 → ℂ := fun q i μ =>
    p_base i μ + ((q.1 : ℂ) * q.2) * p57_w0 i μ
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i => continuous_pi fun μ => continuous_const.add ?_
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).mul continuous_const
  have hK0_sub : ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆
      Φ ⁻¹' permutedExtendedTube 4 := by
    rintro ⟨r, u⟩ ⟨hr0, _⟩
    change r = 0 at hr0; subst hr0
    have heq : Φ (0, u) = p_base := by ext i μ; simp [Φ]
    change Φ (0, u) ∈ permutedExtendedTube 4
    rw [heq]; exact hbase_pet
  obtain ⟨ρ₂r, hρ₂r_pos, hρ₂r_sub⟩ := p57_exists_uniform_ball_of_compact_subset_open
    (α := ℝ × ℂ)
    (isCompact_singleton.prod (isCompact_closedBall 0 1))
    ((isOpen_permutedExtendedTube 4).preimage hΦ_cont) hK0_sub
  let r₀ : ℝ := min (r₁ / 2) (ρ₂r / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (half_pos hρ₂r_pos)
  have hr₀_r1 : r₀ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hr₀_r2 : r₀ < ρ₂r := (min_le_right _ _).trans_lt (half_lt_self hρ₂r_pos)
  have hcyl_r0 : ∀ lam ∈ Set.Icc lam₀ 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      p57_cylCfg x₀ lam φ r₀ ∈ permutedExtendedTube 4 :=
    hcyl_r1 r₀ ⟨hr₀_pos, hr₀_r1⟩
  let γ := p57_hartogsγ r₀
  let p_seg : ℝ → Fin 4 → Fin 4 → ℂ := fun lam => coeReal 4 (p57_xDamp x₀ lam)
  let L_seg : Set (Fin 4 → Fin 4 → ℂ) := p_seg '' Set.Icc lam₀ 1
  have hp_seg_cont : Continuous p_seg := continuous_pi fun i => continuous_pi fun μ =>
    Complex.continuous_ofReal.comp (by
      simpa only [Function.comp_def] using
        (continuous_apply μ).comp ((continuous_apply i).comp (p57_continuous_xDamp x₀)))
  have hL_comp : IsCompact L_seg := isCompact_Icc.image hp_seg_cont
  let O_tube : Set ((Fin 4 → Fin 4 → ℂ) × ℂ) := {q | γ q.1 q.2 ∈ permutedExtendedTube 4}
  have hO_open : IsOpen O_tube :=
    (isOpen_permutedExtendedTube 4).preimage (p57_contDiff_hartogsγ r₀).continuous
  let K_prod : Set ((Fin 4 → Fin 4 → ℂ) × ℂ) := L_seg ×ˢ Metric.sphere (0 : ℂ) 1
  have hKO1 : K_prod ⊆ O_tube := by
    rintro ⟨_, u⟩ ⟨⟨lam, hlam, rfl⟩, hu⟩
    exact p57_hartogs_sphere_mem hu (hcyl_r0 lam hlam)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    p57_exists_uniform_ball_of_compact_subset_open
      (α := (Fin 4 → Fin 4 → ℂ) × ℂ)
      (hL_comp.prod (isCompact_sphere 0 1)) hO_open hKO1
  let W_cfg : Set (Fin 4 → Fin 4 → ℂ) := ⋃ z₀ ∈ L_seg, Metric.ball z₀ ρ₁
  have hW_open : IsOpen W_cfg := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW_sphere : ∀ z ∈ W_cfg, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      γ z u ∈ permutedExtendedTube 4 := fun z hz u hu => by
    rcases Set.mem_iUnion₂.mp hz with ⟨z₀, hz₀_L, hz_ball⟩
    have hmem : (z, u) ∈ Metric.ball (z₀, u) ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hz_ball) (by rw [dist_self]; exact hρ₁_pos)
    have h_tube : (z, u) ∈ O_tube := hρ₁_sub (z₀, u) ⟨hz₀_L, hu⟩ hmem
    exact h_tube
  have hp_base_L : p_base ∈ L_seg := ⟨lam₀, ⟨le_rfl, hlam₀_01.2.le⟩, rfl⟩
  let K_top : Set ((Fin 4 → Fin 4 → ℂ) × ℂ) := ({p_base} : Set _) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKO2 : K_top ⊆ O_tube := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    change z = p_base at hz; subst hz
    have hmem : (r₀, u) ∈ Metric.ball ((0 : ℝ), u) ρ₂r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by rw [dist_self]; exact hρ₂r_pos)
      rw [dist_zero_right, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_r2
    have hpet := hρ₂r_sub (0, u) ⟨rfl, hu⟩ hmem
    have hgam : γ p_base u = Φ (r₀, u) := by ext i μ; rfl
    change γ p_base u ∈ permutedExtendedTube 4
    rw [hgam]; exact hpet
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    p57_exists_uniform_ball_of_compact_subset_open
      (α := (Fin 4 → Fin 4 → ℂ) × ℂ)
      (isCompact_singleton.prod (isCompact_closedBall 0 1)) hO_open hKO2
  let ρ₀ : ℝ := min ρ₁ ρ₂
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ₁_pos hρ₂_pos
  have hBtop_sub_W : Metric.ball p_base ρ₀ ⊆ W_cfg := fun z hz =>
    Set.mem_iUnion₂.mpr ⟨p_base, hp_base_L, Metric.ball_subset_ball (min_le_left _ _) hz⟩
  have hBtop_closed : ∀ z ∈ Metric.ball p_base ρ₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      γ z u ∈ permutedExtendedTube 4 := fun z hz u hu => by
    have hmem : (z, u) ∈ Metric.ball (p_base, u) ρ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
        (by rw [dist_self]; exact hρ₂_pos)
    have h_tube : (z, u) ∈ O_tube := hρ₂_sub (p_base, u) ⟨rfl, hu⟩ hmem
    exact h_tube
  have hBtop_sub_pet : Metric.ball p_base ρ₀ ⊆ permutedExtendedTube 4 := fun z hz => by
    have hγ0 : γ z 0 = z := by ext i μ; simp [γ, p57_hartogsγ]
    rw [← hγ0]
    exact hBtop_closed z hz 0 (by simp)
  refine ⟨lam₀, hlam₀, ρ₀, hρ₀_pos, W_cfg, hW_open, fun lam hlam => ?_,
    fun z hz => ⟨hBtop_sub_W hz, hBtop_sub_pet hz⟩, fun f hf => ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨p_seg lam, ⟨lam, hlam, rfl⟩, Metric.mem_ball_self hρ₁_pos⟩
  · let f_cfg : (Fin 4 → Fin 4 → ℂ) → ℂ := f ∘ invariantMap4
    have hf_cfg : DifferentiableOn ℂ f_cfg (permutedExtendedTube 4) :=
      hf.comp differentiable_invariantMap4.differentiableOn fun z hz =>
        (mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz
    let G_cfg : (Fin 4 → Fin 4 → ℂ) → ℂ := hartogsDiscIntegral f_cfg γ
    have hG_diff : DifferentiableOn ℂ G_cfg W_cfg :=
      differentiableOn_hartogsDiscIntegral (isOpen_permutedExtendedTube 4) hW_open hf_cfg
        (p57_contDiff_hartogsγ r₀) hW_sphere
    have hG_Btop : Set.EqOn G_cfg f_cfg (Metric.ball p_base ρ₀) := fun z hz => by
      have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) :=
        (((p57_contDiff_hartogsγ r₀).differentiable one_ne_zero).comp
          ((differentiable_const z).prodMk differentiable_id)).differentiableOn
      have hγ0 : γ z 0 = z := by ext i μ; simp [γ, p57_hartogsγ]
      exact hartogsDiscIntegral_eq_self hf_cfg hγz_diff hγ0 (hBtop_closed z hz)
    exact ⟨G_cfg, hG_diff, hG_Btop⟩


private def p57_sqrt (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z / 2)

private lemma p57_sqrt_sq {z : ℂ} (hz : z ≠ 0) : p57_sqrt z ^ 2 = z := by
  dsimp [p57_sqrt]
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
  rw [h, Complex.exp_log hz]

private lemma p57_sqrt_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (p57_sqrt z).re := by
  have harg : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlog : (Complex.log z / 2).im = Complex.arg z / 2 := by simp [Complex.log_im]
  have him_abs : |(Complex.log z / 2).im| < Real.pi / 2 := by
    rw [hlog, abs_div, abs_two]; linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Complex.log z / 2).im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp him_abs], by linarith [abs_lt.mp him_abs]⟩
  dsimp [p57_sqrt]; rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) hcos

private lemma p57_sqrt_ofReal {x : ℝ} (hx : 0 < x) : p57_sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hz_pos : 0 < (x : ℂ).re := by simpa using hx
  have h1 : (p57_sqrt (x : ℂ)) ^ 2 = (Real.sqrt x : ℂ) ^ 2 := by
    rw [p57_sqrt_sq (Complex.ofReal_ne_zero.mpr hx.ne')]
    exact_mod_cast (Real.sq_sqrt hx.le).symm
  have hmul : (p57_sqrt (x : ℂ) - (Real.sqrt x : ℂ)) *
      (p57_sqrt (x : ℂ) + (Real.sqrt x : ℂ)) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hre_sum : (p57_sqrt (x : ℂ) + (Real.sqrt x : ℂ)).re = 0 := by rw [h]; simp
    have h1re : 0 < (p57_sqrt (x : ℂ)).re := p57_sqrt_re_pos hz_pos
    have h2re : 0 < ((Real.sqrt x : ℂ)).re := by simpa using Real.sqrt_pos.mpr hx
    rw [Complex.add_re] at hre_sum; linarith

private lemma p57_differentiableAt_sqrt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ p57_sqrt z :=
  ((Complex.differentiableAt_log (Or.inl hz)).div_const 2).cexp

private noncomputable def p57_Dmat (x₀ : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => p57_realDiffs x₀ a ⟨b.val, by omega⟩

private lemma p57_gramRe_xDamp_eq_mul_diag (x₀ : Fin 4 → Fin 4 → ℝ)
    (hx3 : ∀ i : Fin 4, x₀ i 3 = 0) (lam : ℝ) :
    p57_gramRe (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) =
      p57_Dmat x₀ * Matrix.diagonal ![lam ^ 2, -1, -1] * (p57_Dmat x₀)ᵀ := by
  ext a b
  rw [p57_gramRe_coeRealCfg, minkowskiInner_explicit]
  have hd3 : ∀ c : Fin 3, (p57_realDiffs (p57_xDamp x₀ lam) c) 3 = 0 := fun c => by
    rcases p57_fin3_cases c with rfl | rfl | rfl <;> simp [p57_realDiffs, p57_xDamp, hx3]
  have hd0 : ∀ c : Fin 3, (p57_realDiffs (p57_xDamp x₀ lam) c) 0 = lam * p57_Dmat x₀ c 0 :=
    fun c => by
      rcases p57_fin3_cases c with rfl | rfl | rfl <;>
      · simp [p57_realDiffs, p57_Dmat, p57_xDamp]; ring
  have hd1 : ∀ c : Fin 3, (p57_realDiffs (p57_xDamp x₀ lam) c) 1 = p57_Dmat x₀ c 1 := fun c => by
    rcases p57_fin3_cases c with rfl | rfl | rfl <;> rfl
  have hd2 : ∀ c : Fin 3, (p57_realDiffs (p57_xDamp x₀ lam) c) 2 = p57_Dmat x₀ c 2 := fun c => by
    rcases p57_fin3_cases c with rfl | rfl | rfl <;> rfl
  rw [hd0 a, hd0 b, hd1 a, hd1 b, hd2 a, hd2 b, hd3 a, hd3 b]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma p57_Dmat_det_sq {x₀ : Fin 4 → Fin 4 → ℝ} (hx3 : ∀ i : Fin 4, x₀ i 3 = 0) :
    (gramDet4 (invariantMap4 (coeReal 4 x₀))).re = (p57_Dmat x₀).det ^ 2 := by
  have hx1 : p57_xDamp x₀ 1 = x₀ := by
    ext i μ; by_cases hμ : μ = 0
    · subst hμ; simp [p57_xDamp]
    · simp [p57_xDamp, hμ]
  have hinv1 : invariantMap4 (coeReal 4 x₀) = invariantMap4 (coeReal 4 (p57_xDamp x₀ 1)) := by
    rw [hx1]
  rw [hinv1, p57_gramDet4_re_eq_det_gramRe (p57_invariantMap4_coeReal_im _),
    p57_gramRe_xDamp_eq_mul_diag x₀ hx3 1]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]; ring

private noncomputable def p57_H (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  C.map Complex.ofReal * gramMatrixOfInv4 W * (C.map Complex.ofReal)ᵀ

private lemma p57_H_transpose (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) :
    (p57_H C W)ᵀ = p57_H C W := by
  dsimp [p57_H]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    gramMatrixOfInv4_transpose, Matrix.mul_assoc]

private lemma p57_differentiable_H (C : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    Differentiable ℂ (fun W => p57_H C W a b) := by
  have hda : ∀ k : Fin 6, Differentiable ℂ (fun W : Fin 6 → ℂ => W k) := differentiable_apply
  have hgram : ∀ c e : Fin 3, Differentiable ℂ (fun W : Fin 6 → ℂ => gramMatrixOfInv4 W c e) := by
    intro c e
    rcases p57_fin3_cases c with rfl | rfl | rfl <;>
      rcases p57_fin3_cases e with rfl | rfl | rfl <;>
      simp only [gramMatrixOfInv4, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, div_eq_mul_inv]
    · exact hda 0
    · exact (((hda 3).sub (hda 0)).sub (hda 1)).mul (differentiable_const _)
    · exact ((((hda 5).sub (hda 3)).sub (hda 4)).add (hda 1)).mul (differentiable_const _)
    · exact (((hda 3).sub (hda 0)).sub (hda 1)).mul (differentiable_const _)
    · exact hda 1
    · exact (((hda 4).sub (hda 1)).sub (hda 2)).mul (differentiable_const _)
    · exact ((((hda 5).sub (hda 3)).sub (hda 4)).add (hda 1)).mul (differentiable_const _)
    · exact (((hda 4).sub (hda 1)).sub (hda 2)).mul (differentiable_const _)
    · exact hda 2
  simp only [p57_H, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
  refine Differentiable.fun_sum fun e _ => ?_
  exact (Differentiable.fun_sum fun c _ => (differentiable_const _).mul (hgram c e)).mul
    (differentiable_const _)

private noncomputable def p57_s0 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_sqrt (p57_H C W 0 0)

private noncomputable def p57_u0 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_H C W 0 1 / p57_s0 C W

private noncomputable def p57_D1 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_u0 C W ^ 2 - p57_H C W 1 1

private noncomputable def p57_u1 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_sqrt (p57_D1 C W)

private noncomputable def p57_v0 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_H C W 0 2 / p57_s0 C W

private noncomputable def p57_v1 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  (p57_u0 C W * p57_v0 C W - p57_H C W 1 2) / p57_u1 C W

private noncomputable def p57_D2 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_v0 C W ^ 2 - p57_v1 C W ^ 2 - p57_H C W 2 2

private noncomputable def p57_v2 (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) : ℂ :=
  p57_sqrt (p57_D2 C W)

private noncomputable def p57_zetaTilde (C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) :
    Fin 3 → Fin 4 → ℂ :=
  ![![p57_s0 C W, 0, 0, 0],
    ![p57_u0 C W, p57_u1 C W, 0, 0],
    ![p57_v0 C W, p57_v1 C W, p57_v2 C W, 0]]

private noncomputable def p57_zeta (D C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) :
    Fin 3 → Fin 4 → ℂ := fun a μ =>
  ∑ c : Fin 3, (D a c : ℂ) * p57_zetaTilde C W c μ

private noncomputable def p57_sigmaChol (D C : Matrix (Fin 3) (Fin 3) ℝ) (W : Fin 6 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  let z := p57_zeta D C W
  ![z 0 + z 1 + z 2, z 1 + z 2, z 2, 0]

private def p57_cholDom (C : Matrix (Fin 3) (Fin 3) ℝ) : Set (Fin 6 → ℂ) :=
  {W | 0 < (p57_H C W 0 0).re ∧ 0 < (p57_D1 C W).re ∧ 0 < (p57_D2 C W).re}

private lemma p57_diffAt_div {f g : (Fin 6 → ℂ) → ℂ} {W : Fin 6 → ℂ}
    (hf : DifferentiableAt ℂ f W) (hg : DifferentiableAt ℂ g W) (hg0 : g W ≠ 0) :
    DifferentiableAt ℂ (fun V => f V / g V) W := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((differentiableAt_inv hg0).comp W hg)

private lemma p57_complexMinkowskiBilin_explicit (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
  simp [complexMinkowskiBilin, dotProduct, mulVec, minkowskiMetric, Fin.sum_univ_four]; ring

private lemma p57_sigmaChol_scalars_reg {C : Matrix (Fin 3) (Fin 3) ℝ} {W : Fin 6 → ℂ}
    (hW : W ∈ p57_cholDom C) :
    DifferentiableAt ℂ (p57_s0 C) W ∧ DifferentiableAt ℂ (p57_u0 C) W ∧
    DifferentiableAt ℂ (p57_D1 C) W ∧ DifferentiableAt ℂ (p57_u1 C) W ∧
    DifferentiableAt ℂ (p57_v0 C) W ∧ DifferentiableAt ℂ (p57_v1 C) W ∧
    DifferentiableAt ℂ (p57_D2 C) W ∧ DifferentiableAt ℂ (p57_v2 C) W := by
  have hs0_re : 0 < (p57_s0 C W).re := p57_sqrt_re_pos hW.1
  have hs0_ne : p57_s0 C W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs0_re; exact lt_irrefl _ hs0_re
  have hs0 : DifferentiableAt ℂ (p57_s0 C) W :=
    (p57_differentiableAt_sqrt hW.1).comp W (p57_differentiable_H C 0 0 W)
  have hu0 : DifferentiableAt ℂ (p57_u0 C) W :=
    p57_diffAt_div (p57_differentiable_H C 0 1 W) hs0 hs0_ne
  have hD1 : DifferentiableAt ℂ (p57_D1 C) W := (hu0.pow 2).sub (p57_differentiable_H C 1 1 W)
  have hu1_re : 0 < (p57_u1 C W).re := p57_sqrt_re_pos hW.2.1
  have hu1_ne : p57_u1 C W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hu1_re; exact lt_irrefl _ hu1_re
  have hu1 : DifferentiableAt ℂ (p57_u1 C) W := (p57_differentiableAt_sqrt hW.2.1).comp W hD1
  have hv0 : DifferentiableAt ℂ (p57_v0 C) W :=
    p57_diffAt_div (p57_differentiable_H C 0 2 W) hs0 hs0_ne
  have hv1 : DifferentiableAt ℂ (p57_v1 C) W :=
    p57_diffAt_div ((hu0.mul hv0).sub (p57_differentiable_H C 1 2 W)) hu1 hu1_ne
  have hD2 : DifferentiableAt ℂ (p57_D2 C) W :=
    ((hv0.pow 2).sub (hv1.pow 2)).sub (p57_differentiable_H C 2 2 W)
  have hv2 : DifferentiableAt ℂ (p57_v2 C) W := (p57_differentiableAt_sqrt hW.2.2).comp W hD2
  exact ⟨hs0, hu0, hD1, hu1, hv0, hv1, hD2, hv2⟩

private lemma p57_isOpen_triple_re_pos {X : Type*} [TopologicalSpace X]
    (f0 f1 f2 : X → ℂ)
    (hcont : ∀ x ∈ { x : X | 0 < (f0 x).re ∧ 0 < (f1 x).re ∧ 0 < (f2 x).re },
      ContinuousAt f0 x ∧ ContinuousAt f1 x ∧ ContinuousAt f2 x) :
    IsOpen { x : X | 0 < (f0 x).re ∧ 0 < (f1 x).re ∧ 0 < (f2 x).re } := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨c0, c1, c2⟩ := hcont x hx
  refine Filter.mem_of_superset
    (Filter.inter_mem
      ((Complex.continuous_re.continuousAt.comp c0).preimage_mem_nhds
        ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hx.1))
      (Filter.inter_mem
        ((Complex.continuous_re.continuousAt.comp c1).preimage_mem_nhds
          ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hx.2.1))
        ((Complex.continuous_re.continuousAt.comp c2).preimage_mem_nhds
          ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hx.2.2))))
    fun _ hV => ⟨hV.1, hV.2.1, hV.2.2⟩

private lemma p57_isOpen_cholDom (C : Matrix (Fin 3) (Fin 3) ℝ) : IsOpen (p57_cholDom C) :=
  p57_isOpen_triple_re_pos (fun W => p57_H C W 0 0) (p57_D1 C) (p57_D2 C) fun W hW => by
    obtain ⟨_, _, hD1, _, _, _, hD2, _⟩ := p57_sigmaChol_scalars_reg hW
    exact ⟨(p57_differentiable_H C 0 0).continuous.continuousAt,
      hD1.continuousAt, hD2.continuousAt⟩

private lemma p57_differentiableAt_sigmaChol (D C : Matrix (Fin 3) (Fin 3) ℝ) {W : Fin 6 → ℂ}
    (hW : W ∈ p57_cholDom C) : DifferentiableAt ℂ (p57_sigmaChol D C) W := by
  obtain ⟨hs0, hu0, _, hu1, hv0, hv1, _, hv2⟩ := p57_sigmaChol_scalars_reg hW
  have hzt : ∀ c : Fin 3, ∀ μ : Fin 4,
      DifferentiableAt ℂ (fun V => p57_zetaTilde C V c μ) W := fun c μ => by
    rcases p57_fin3_cases c with rfl | rfl | rfl <;>
      rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      simp only [p57_zetaTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hs0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact hu0
    · exact hu1
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact hv0
    · exact hv1
    · exact hv2
    · exact differentiableAt_const 0
  have hz : ∀ a : Fin 3, ∀ μ : Fin 4, DifferentiableAt ℂ (fun V => p57_zeta D C V a μ) W :=
    fun a μ => by
      simp only [p57_zeta]
      exact DifferentiableAt.fun_sum fun c _ => (differentiableAt_const _).mul (hzt c μ)
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun μ => ?_
  rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [p57_sigmaChol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact ((hz 0 μ).add (hz 1 μ)).add (hz 2 μ)
  · exact (hz 1 μ).add (hz 2 μ)
  · exact hz 2 μ
  · exact differentiableAt_const 0

private lemma p57_differentiableOn_sigmaChol (D C : Matrix (Fin 3) (Fin 3) ℝ) :
    DifferentiableOn ℂ (p57_sigmaChol D C) (p57_cholDom C) :=
  fun _ hW => (p57_differentiableAt_sigmaChol D C hW).differentiableWithinAt

private lemma p57_zetaTilde_gram (C : Matrix (Fin 3) (Fin 3) ℝ) {W : Fin 6 → ℂ}
    (hW : W ∈ p57_cholDom C) (a b : Fin 3) :
    complexMinkowskiBilin (p57_zetaTilde C W a) (p57_zetaTilde C W b) = p57_H C W a b := by
  have hH00_ne : p57_H C W 0 0 ≠ 0 := fun h => by
    have h1 := hW.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hD1_ne : p57_D1 C W ≠ 0 := fun h => by
    have h1 := hW.2.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hD2_ne : p57_D2 C W ≠ 0 := fun h => by
    have h1 := hW.2.2; rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hs0_re : 0 < (p57_s0 C W).re := p57_sqrt_re_pos hW.1
  have hs0_ne : p57_s0 C W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs0_re; exact lt_irrefl _ hs0_re
  have hu1_re : 0 < (p57_u1 C W).re := p57_sqrt_re_pos hW.2.1
  have hu1_ne : p57_u1 C W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hu1_re; exact lt_irrefl _ hu1_re
  have hss : p57_s0 C W ^ 2 = p57_H C W 0 0 := p57_sqrt_sq hH00_ne
  have hsu : p57_s0 C W * p57_u0 C W = p57_H C W 0 1 := mul_div_cancel₀ _ hs0_ne
  have hsv : p57_s0 C W * p57_v0 C W = p57_H C W 0 2 := mul_div_cancel₀ _ hs0_ne
  have huu : p57_u1 C W ^ 2 = p57_u0 C W ^ 2 - p57_H C W 1 1 := p57_sqrt_sq hD1_ne
  have huv : p57_u1 C W * p57_v1 C W = p57_u0 C W * p57_v0 C W - p57_H C W 1 2 :=
    mul_div_cancel₀ _ hu1_ne
  have hvv : p57_v2 C W ^ 2 = p57_v0 C W ^ 2 - p57_v1 C W ^ 2 - p57_H C W 2 2 :=
    p57_sqrt_sq hD2_ne
  have ht10 : p57_H C W 1 0 = p57_H C W 0 1 := congrFun (congrFun (p57_H_transpose C W) 0) 1
  have ht20 : p57_H C W 2 0 = p57_H C W 0 2 := congrFun (congrFun (p57_H_transpose C W) 0) 2
  have ht21 : p57_H C W 2 1 = p57_H C W 1 2 := congrFun (congrFun (p57_H_transpose C W) 1) 2
  rcases p57_fin3_cases a with rfl | rfl | rfl <;>
    rcases p57_fin3_cases b with rfl | rfl | rfl <;>
    simp only [p57_complexMinkowskiBilin_explicit, p57_zetaTilde, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · linear_combination hss
  · linear_combination hsu
  · linear_combination hsv
  · linear_combination hsu - ht10
  · linear_combination -huu
  · linear_combination -huv
  · linear_combination hsv - ht20
  · linear_combination -huv - ht21
  · linear_combination -hvv

private lemma p57_invariantMap4_sigmaChol (D C : Matrix (Fin 3) (Fin 3) ℝ) (hDC : D * C = 1)
    {W : Fin 6 → ℂ} (hW : W ∈ p57_cholDom C) :
    invariantMap4 (p57_sigmaChol D C W) = W := by
  refine p57_gramMatrixOfInv4_injective ?_
  rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]
  have hdiff : ∀ a : Fin 3, diffTuple4 (p57_sigmaChol D C W) a = p57_zeta D C W a := fun a => by
    ext μ
    rcases p57_fin3_cases a with rfl | rfl | rfl <;>
      simp [diffTuple4, p57_sigmaChol]
  have hg4 : gramMatrix4 (p57_sigmaChol D C W) =
      D.map Complex.ofReal * p57_H C W * (D.map Complex.ofReal)ᵀ := by
    ext a b
    change complexMinkowskiBilin (diffTuple4 (p57_sigmaChol D C W) a)
      (diffTuple4 (p57_sigmaChol D C W) b) = _
    rw [hdiff a, hdiff b]
    have hbilin : complexMinkowskiBilin (p57_zeta D C W a) (p57_zeta D C W b) =
        ∑ c : Fin 3, ∑ e : Fin 3,
          (D a c : ℂ) * p57_H C W c e * (D b e : ℂ) := by
      have h1 : complexMinkowskiBilin (p57_zeta D C W a) (p57_zeta D C W b) =
          (∑ c : Fin 3, (D a c : ℂ) * p57_zetaTilde C W c 0) *
            (∑ e : Fin 3, (D b e : ℂ) * p57_zetaTilde C W e 0) -
          (∑ c : Fin 3, (D a c : ℂ) * p57_zetaTilde C W c 1) *
            (∑ e : Fin 3, (D b e : ℂ) * p57_zetaTilde C W e 1) -
          (∑ c : Fin 3, (D a c : ℂ) * p57_zetaTilde C W c 2) *
            (∑ e : Fin 3, (D b e : ℂ) * p57_zetaTilde C W e 2) -
          (∑ c : Fin 3, (D a c : ℂ) * p57_zetaTilde C W c 3) *
            (∑ e : Fin 3, (D b e : ℂ) * p57_zetaTilde C W e 3) := by
        rw [p57_complexMinkowskiBilin_explicit]; rfl
      rw [h1]
      have hzt := fun c e => p57_zetaTilde_gram C hW c e
      simp only [p57_complexMinkowskiBilin_explicit] at hzt
      simp_rw [← hzt]
      simp only [Fin.sum_univ_three]
      ring
    rw [hbilin]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  rw [hg4]
  have hDC_C : D.map Complex.ofReal * C.map Complex.ofReal = 1 := by
    have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B => by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [← hmul, hDC]
    ext i j; rcases p57_fin3_cases i with rfl | rfl | rfl <;>
      rcases p57_fin3_cases j with rfl | rfl | rfl <;> simp
  have hCTDT : (C.map Complex.ofReal)ᵀ * (D.map Complex.ofReal)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hDC_C, Matrix.transpose_one]
  dsimp [p57_H]
  calc D.map Complex.ofReal *
        (C.map Complex.ofReal * gramMatrixOfInv4 W * (C.map Complex.ofReal)ᵀ) *
        (D.map Complex.ofReal)ᵀ
      = (D.map Complex.ofReal * C.map Complex.ofReal) * gramMatrixOfInv4 W *
          ((C.map Complex.ofReal)ᵀ * (D.map Complex.ofReal)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = gramMatrixOfInv4 W := by rw [hDC_C, hCTDT, Matrix.one_mul, Matrix.mul_one]

private lemma p57_H_xDamp_diag (x₀ : Fin 4 → Fin 4 → ℝ) (hx3 : ∀ i : Fin 4, x₀ i 3 = 0)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (hCD : C * p57_Dmat x₀ = 1) (lam : ℝ) :
    p57_H C (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) =
      Matrix.diagonal ![(lam ^ 2 : ℂ), -1, -1] := by
  let W := invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))
  have hgm : gramMatrixOfInv4 W = (p57_gramRe W).map Complex.ofReal :=
    p57_gramMatrixOfInv4_eq_ofReal_gramRe (p57_invariantMap4_coeReal_im _)
  have hre : p57_gramRe W = p57_Dmat x₀ * Matrix.diagonal ![lam ^ 2, -1, -1] * (p57_Dmat x₀)ᵀ :=
    p57_gramRe_xDamp_eq_mul_diag x₀ hx3 lam
  have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B => by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hCD_C : C.map Complex.ofReal * (p57_Dmat x₀).map Complex.ofReal = 1 := by
    rw [← hmul, hCD]
    ext i j; rcases p57_fin3_cases i with rfl | rfl | rfl <;>
      rcases p57_fin3_cases j with rfl | rfl | rfl <;> simp
  have hDTCT : ((p57_Dmat x₀).map Complex.ofReal)ᵀ * (C.map Complex.ofReal)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hCD_C, Matrix.transpose_one]
  dsimp [p57_H]
  rw [hgm, hre, hmul, hmul]
  have hmt : ((p57_Dmat x₀)ᵀ).map Complex.ofReal = ((p57_Dmat x₀).map Complex.ofReal)ᵀ := rfl
  rw [hmt]
  calc C.map Complex.ofReal * ((p57_Dmat x₀).map Complex.ofReal *
        (Matrix.diagonal ![lam ^ 2, -1, -1]).map Complex.ofReal *
        ((p57_Dmat x₀).map Complex.ofReal)ᵀ) * (C.map Complex.ofReal)ᵀ
      = (C.map Complex.ofReal * (p57_Dmat x₀).map Complex.ofReal) *
          (Matrix.diagonal ![lam ^ 2, -1, -1]).map Complex.ofReal *
          (((p57_Dmat x₀).map Complex.ofReal)ᵀ * (C.map Complex.ofReal)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal ![lam ^ 2, -1, -1]).map Complex.ofReal := by
        rw [hCD_C, hDTCT, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal ![(lam ^ 2 : ℂ), -1, -1] := by
        ext i j; rcases p57_fin3_cases i with rfl | rfl | rfl <;>
          rcases p57_fin3_cases j with rfl | rfl | rfl <;> simp

private lemma p57_xDamp_mem_cholDom_and_sigma (x₀ : Fin 4 → Fin 4 → ℝ)
    (hx3 : ∀ i : Fin 4, x₀ i 3 = 0) (hx_base : x₀ 3 = 0)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (hCD : C * p57_Dmat x₀ = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    invariantMap4 (coeReal 4 (p57_xDamp x₀ lam)) ∈ p57_cholDom C ∧
      p57_sigmaChol (p57_Dmat x₀) C (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) =
        coeReal 4 (p57_xDamp x₀ lam) := by
  let W := invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))
  have hH : p57_H C W = Matrix.diagonal ![(lam ^ 2 : ℂ), -1, -1] :=
    p57_H_xDamp_diag x₀ hx3 C hCD lam
  have h00 : p57_H C W 0 0 = ((lam ^ 2 : ℝ) : ℂ) := by rw [hH]; simp
  have h01 : p57_H C W 0 1 = 0 := by rw [hH]; simp
  have h02 : p57_H C W 0 2 = 0 := by rw [hH]; simp
  have h11 : p57_H C W 1 1 = -1 := by rw [hH]; simp
  have h12 : p57_H C W 1 2 = 0 := by rw [hH]; simp
  have h22 : p57_H C W 2 2 = -1 := by rw [hH]; simp
  have hs0 : p57_s0 C W = (lam : ℂ) := by
    dsimp [p57_s0]; rw [h00, p57_sqrt_ofReal (sq_pos_of_pos hlam), Real.sqrt_sq hlam.le]
  have hu0 : p57_u0 C W = 0 := by dsimp [p57_u0]; rw [h01, zero_div]
  have hD1 : p57_D1 C W = 1 := by dsimp [p57_D1]; rw [hu0, h11]; ring
  have hu1 : p57_u1 C W = 1 := by
    dsimp [p57_u1]; rw [hD1]; simpa using p57_sqrt_ofReal zero_lt_one
  have hv0 : p57_v0 C W = 0 := by dsimp [p57_v0]; rw [h02, zero_div]
  have hv1 : p57_v1 C W = 0 := by dsimp [p57_v1]; rw [hu0, hv0, h12]; simp
  have hD2 : p57_D2 C W = 1 := by dsimp [p57_D2]; rw [hv0, hv1, h22]; ring
  have hv2 : p57_v2 C W = 1 := by
    dsimp [p57_v2]; rw [hD2]; simpa using p57_sqrt_ofReal zero_lt_one
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h00, Complex.ofReal_re]; exact sq_pos_of_pos hlam
  · rw [hD1]; norm_num
  · rw [hD2]; norm_num
  · have hzt : p57_zetaTilde C W =
        ![![(lam : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]] := by
      ext c μ
      rcases p57_fin3_cases c with rfl | rfl | rfl <;>
        rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;>
        simp [p57_zetaTilde, hs0, hu0, hu1, hv0, hv1, hv2]
    have hz : ∀ a : Fin 3, p57_zeta (p57_Dmat x₀) C W a =
        fun μ => ((p57_realDiffs (p57_xDamp x₀ lam) a μ : ℝ) : ℂ) := fun a => by
      ext μ
      rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
      · simp only [p57_zeta, hzt, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        rcases p57_fin3_cases a with rfl | rfl | rfl <;>
        · simp [p57_Dmat, p57_realDiffs, p57_xDamp]; ring
      · simp only [p57_zeta, hzt, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, add_zero, mul_one]
        rcases p57_fin3_cases a with rfl | rfl | rfl <;> rfl
      · simp only [p57_zeta, hzt, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, mul_one]
        rcases p57_fin3_cases a with rfl | rfl | rfl <;> rfl
      · rcases p57_fin3_cases a with rfl | rfl | rfl <;>
          simp [p57_zeta, hzt, Fin.sum_univ_three, p57_realDiffs, p57_xDamp, hx3]
    have h3z : p57_xDamp x₀ lam 3 = 0 := by
      ext ν; by_cases hν : ν = 0 <;> simp [p57_xDamp, hx_base, hν]
    ext i μ
    rcases p57_fin4_cases i with rfl | rfl | rfl | rfl
    · change (p57_zeta (p57_Dmat x₀) C W 0 + p57_zeta (p57_Dmat x₀) C W 1 +
          p57_zeta (p57_Dmat x₀) C W 2) μ = coeReal 4 (p57_xDamp x₀ lam) 0 μ
      simp only [Pi.add_apply, hz 0, hz 1, hz 2, coeReal]
      simp [p57_realDiffs, h3z]
    · change (p57_zeta (p57_Dmat x₀) C W 1 + p57_zeta (p57_Dmat x₀) C W 2) μ =
          coeReal 4 (p57_xDamp x₀ lam) 1 μ
      simp only [Pi.add_apply, hz 1, hz 2, coeReal]
      simp [p57_realDiffs, h3z]
    · change p57_zeta (p57_Dmat x₀) C W 2 μ = coeReal 4 (p57_xDamp x₀ lam) 2 μ
      rw [hz 2]
      simp [coeReal, p57_realDiffs, h3z]
    · simp [p57_sigmaChol, coeReal, h3z]

private lemma p57_continuous_xDamp_inv (x₀ : Fin 4 → Fin 4 → ℝ) :
    Continuous fun lam : ℝ => invariantMap4 (coeReal 4 (p57_xDamp x₀ lam)) :=
  continuous_invariantMap4.comp (continuous_pi fun i => continuous_pi fun μ =>
    Complex.continuous_ofReal.comp
      ((continuous_apply μ).comp ((continuous_apply i).comp (p57_continuous_xDamp x₀))))

private lemma p57_xDamp_one (x₀ : Fin 4 → Fin 4 → ℝ) : p57_xDamp x₀ 1 = x₀ := by
  ext i μ; by_cases hμ : μ = 0
  · subst hμ; simp [p57_xDamp]
  · simp [p57_xDamp, hμ]

private lemma p57_Dmat_det_ne_zero_of_eq {x₀ : Fin 4 → Fin 4 → ℝ} {W₀ : Fin 6 → ℂ}
    (hx3 : ∀ i : Fin 4, x₀ i 3 = 0) (hinv : invariantMap4 (coeReal 4 x₀) = W₀)
    (hdet : 0 < (gramDet4 W₀).re) : (p57_Dmat x₀).det ≠ 0 := by
  intro h0
  have hsq : (gramDet4 W₀).re = (p57_Dmat x₀).det ^ 2 := by
    rw [← hinv]; exact p57_Dmat_det_sq hx3
  rw [h0, zero_pow two_ne_zero] at hsq
  linarith

private lemma p57_exists_section_package_of_real {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) (hx3 : ∀ i : Fin 4, x₀ i 3 = 0) (hx_base : x₀ 3 = 0)
    (hx0_det : (p57_Dmat x₀).det ≠ 0) :
    ∃ lam₀ : ℝ, lam₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      ∃ R_seg R_int : ℝ, 0 < R_seg ∧ 0 < R_int ∧ R_int ≤ R_seg ∧
        Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam₀))) R_int ⊆
          (⋃ lam ∈ Set.Icc lam₀ 1,
            Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) R_seg) ∩
            invariantPermutedTube4 ∧
        ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
          ∃ G_loc : (Fin 6 → ℂ) → ℂ,
            DifferentiableOn ℂ G_loc
              (⋃ lam ∈ Set.Icc lam₀ 1,
                Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) R_seg) ∧
            Set.EqOn G_loc f
              (Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam₀))) R_int) := by
  let D := p57_Dmat x₀
  have hD_det_ne : D.det ≠ 0 := hx0_det
  have hD_unit : IsUnit D.det := isUnit_iff_ne_zero.mpr hD_det_ne
  let C : Matrix (Fin 3) (Fin 3) ℝ := D⁻¹
  have hDC : D * C = 1 := Matrix.mul_nonsing_inv D hD_unit
  have hCD : C * D = 1 := Matrix.nonsing_inv_mul D hD_unit
  obtain ⟨lam₀, hlam₀, ρ₀, hρ₀_pos, W_cfg, hW_open, hW_seg, hB0_sub, hExt_cfg⟩ :=
    p57_exists_hartogs_cfg_extension hx₀
  let W_damp : ℝ → Fin 6 → ℂ := fun lam => invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))
  let U_inv : Set (Fin 6 → ℂ) := p57_cholDom C ∩ p57_sigmaChol D C ⁻¹' W_cfg
  have hU_open : IsOpen U_inv := by
    rw [isOpen_iff_mem_nhds]
    intro W ⟨hWd, hWw⟩
    exact Filter.inter_mem ((p57_isOpen_cholDom C).mem_nhds hWd)
      ((p57_differentiableAt_sigmaChol D C hWd).continuousAt.preimage_mem_nhds
        (hW_open.mem_nhds hWw))
  let K_ray : Set (Fin 6 → ℂ) := W_damp '' Set.Icc lam₀ 1
  have hK_comp : IsCompact K_ray := isCompact_Icc.image (p57_continuous_xDamp_inv x₀)
  have hKU : K_ray ⊆ U_inv := by
    rintro _ ⟨lam, hlam, rfl⟩
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀.1 hlam.1
    have hms := p57_xDamp_mem_cholDom_and_sigma x₀ hx3 hx_base C hCD hlam_pos
    refine ⟨hms.1, ?_⟩
    change p57_sigmaChol D C (W_damp lam) ∈ W_cfg
    rw [hms.2]
    exact hW_seg lam hlam
  obtain ⟨R_seg, hRseg_pos, hRseg_sub⟩ :=
    p57_exists_uniform_ball_of_compact_subset_open hK_comp hU_open hKU
  have hbase_ms := p57_xDamp_mem_cholDom_and_sigma x₀ hx3 hx_base C hCD hlam₀.1
  have hball_cfg :
      p57_sigmaChol D C ⁻¹' Metric.ball (coeReal 4 (p57_xDamp x₀ lam₀)) ρ₀ ∈
        𝓝 (W_damp lam₀) := by
    refine (p57_differentiableAt_sigmaChol D C hbase_ms.1).continuousAt.preimage_mem_nhds ?_
    change Metric.ball (coeReal 4 (p57_xDamp x₀ lam₀)) ρ₀ ∈ 𝓝 (p57_sigmaChol D C (W_damp lam₀))
    rw [hbase_ms.2]
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀_pos)
  obtain ⟨R₁, hR1_pos, hR1_sub⟩ := Metric.mem_nhds_iff.mp hball_cfg
  have hbase_pet : W_damp lam₀ ∈ invariantPermutedTube4 := by
    rw [← mem_permutedExtendedTube_four_iff_invariantMap4]
    exact (hB0_sub (Metric.mem_ball_self hρ₀_pos)).2
  obtain ⟨R₂, hR2_pos, hR2_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_invariantPermutedTube4 (W_damp lam₀) hbase_pet
  let R_int : ℝ := min R_seg (min R₁ R₂)
  have hRint_pos : 0 < R_int := lt_min hRseg_pos (lt_min hR1_pos hR2_pos)
  refine ⟨lam₀, hlam₀, R_seg, R_int, hRseg_pos, hRint_pos, min_le_left _ _, fun W hW => ?_,
    fun f hf => ?_⟩
  · refine ⟨Set.mem_iUnion₂.mpr ⟨lam₀, ⟨le_rfl, by linarith [hlam₀.2]⟩,
      Metric.ball_subset_ball (min_le_left _ _) hW⟩, ?_⟩
    exact hR2_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hW)
  · obtain ⟨G_cfg, hG_diff, hG_eq⟩ := hExt_cfg f hf
    have hUseg_sub : (⋃ lam ∈ Set.Icc lam₀ 1, Metric.ball (W_damp lam) R_seg) ⊆ U_inv := by
      intro W hW
      rcases Set.mem_iUnion₂.mp hW with ⟨lam, hlam, hWlam⟩
      exact hRseg_sub (W_damp lam) ⟨lam, hlam, rfl⟩ hWlam
    refine ⟨G_cfg ∘ p57_sigmaChol D C, ?_, fun W hW => ?_⟩
    · exact hG_diff.comp
        ((p57_differentiableOn_sigmaChol D C).mono (hUseg_sub.trans Set.inter_subset_left))
        fun W hW => (hUseg_sub hW).2
    · have hW_U : W ∈ U_inv := hRseg_sub (W_damp lam₀)
        ⟨lam₀, ⟨le_rfl, by linarith [hlam₀.2]⟩, rfl⟩ (Metric.ball_subset_ball (min_le_left _ _) hW)
      have hW_R1 : p57_sigmaChol D C W ∈ Metric.ball (coeReal 4 (p57_xDamp x₀ lam₀)) ρ₀ :=
        hR1_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW)
      change G_cfg (p57_sigmaChol D C W) = f W
      rw [hG_eq hW_R1]
      dsimp
      rw [p57_invariantMap4_sigmaChol D C hDC hW_U.1]


private lemma p57_fin12_cases (k : Fin 12) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  fin_cases k <;> simp

private lemma p57_dist_permInv4_le (π : Equiv.Perm (Fin 4)) (W₁ W₂ : Fin 6 → ℂ) :
    dist (permInv4 π W₁) (permInv4 π W₂) ≤ dist W₁ W₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  exact dist_le_pi_dist W₁ W₂ (permPairIdx4 π k)

private lemma p57_dist_permInv4_eq (π : Equiv.Perm (Fin 4)) (W₁ W₂ : Fin 6 → ℂ) :
    dist (permInv4 π W₁) (permInv4 π W₂) = dist W₁ W₂ := by
  refine le_antisymm (p57_dist_permInv4_le π W₁ W₂) ?_
  have h1 := p57_dist_permInv4_le π⁻¹ (permInv4 π W₁) (permInv4 π W₂)
  rwa [permInv4_inv_cancel, permInv4_inv_cancel] at h1

private def p57_AlignedSlideProp : Prop :=
  ∀ (xRef : ℝ → Fin 4 → Fin 4 → ℝ),
    ContinuousOn xRef (Set.Icc (39 / 10 : ℝ) 5) →
    ∀ (w : Fin 3 → ℝ), (∀ j, 0 < w j) → ∀ (σ : Equiv.Perm (Fin 3)),
    0 < minkowskiInner (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)
      (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j) →
    0 < (minkowskiInner (p57_realDiffs (xRef 5) (σ 0))
        (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)) ^ 2 -
      minkowskiInner (p57_realDiffs (xRef 5) (σ 0)) (p57_realDiffs (xRef 5) (σ 0)) *
      minkowskiInner (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)
        (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j) →
    ∀ R_target : ℝ, 0 < R_target → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (invariantMap4 (coeReal 4 (xRef 5))) < δ →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
          γ 5 = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (invariantMap4 (coeReal 4 (xRef c))) < R_target

private lemma p57_aligned_slide : p57_AlignedSlideProp :=
  fun xRef hxCont w hw_pos σ hU5_pos hA5_pos R_target hRt =>
    p55_exists_aligned_slide xRef hxCont w hw_pos σ hU5_pos hA5_pos R_target hRt
private def p57_invOfGram (G : Matrix (Fin 3) (Fin 3) ℂ) : Fin 6 → ℂ :=
  ![G 0 0, G 1 1, G 2 2,
    G 0 0 + 2 * G 0 1 + G 1 1,
    G 1 1 + 2 * G 1 2 + G 2 2,
    G 0 0 + G 1 1 + G 2 2 + 2 * G 0 1 + 2 * G 0 2 + 2 * G 1 2]

private lemma p57_gramMatrixOfInv4_invOfGram {G : Matrix (Fin 3) (Fin 3) ℂ} (hG : Gᵀ = G) :
    gramMatrixOfInv4 (p57_invOfGram G) = G := by
  have h10 : G 1 0 = G 0 1 := congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := congrFun (congrFun hG 1) 2
  ext a b
  rcases p57_fin3_cases a with rfl | rfl | rfl <;>
    rcases p57_fin3_cases b with rfl | rfl | rfl <;>
    simp [gramMatrixOfInv4, p57_invOfGram, h10, h20, h21]
  all_goals ring

private def p57_Abary (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (if a = b then 1 - α else 0) + α / 3

private noncomputable def p57_baryInv (α : ℝ) (U : Fin 6 → ℂ) : Fin 6 → ℂ :=
  p57_invOfGram
    ((p57_Abary α).map Complex.ofReal * gramMatrixOfInv4 U *
      ((p57_Abary α).map Complex.ofReal)ᵀ)

private lemma p57_baryInv_zero (U : Fin 6 → ℂ) : p57_baryInv 0 U = U := by
  have hA0 : (p57_Abary 0).map Complex.ofReal = 1 := by
    ext i j; rcases p57_fin3_cases i with rfl | rfl | rfl <;>
      rcases p57_fin3_cases j with rfl | rfl | rfl <;> simp [p57_Abary]
  refine p57_gramMatrixOfInv4_injective ?_
  dsimp [p57_baryInv]
  rw [hA0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    p57_gramMatrixOfInv4_invOfGram (gramMatrixOfInv4_transpose U)]

private lemma p57_continuous_baryInv :
    Continuous fun q : ℝ × (Fin 6 → ℂ) => p57_baryInv q.1 q.2 := by
  have hcA : ∀ a b : Fin 3, Continuous fun q : ℝ × (Fin 6 → ℂ) =>
      ((p57_Abary q.1).map Complex.ofReal a b) := fun a b => by
    simp only [Matrix.map_apply, p57_Abary, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      exact Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_fst).add (continuous_fst.div_const 3))
    · simp only [ite_eq_right hab, zero_add]
      exact Complex.continuous_ofReal.comp (continuous_fst.div_const 3)
  have hcG : ∀ a b : Fin 3, Continuous fun q : ℝ × (Fin 6 → ℂ) =>
      gramMatrixOfInv4 q.2 a b := fun a b => by
    have hda : ∀ k : Fin 6, Continuous fun q : ℝ × (Fin 6 → ℂ) => q.2 k :=
      fun k => (continuous_apply k).comp continuous_snd
    rcases p57_fin3_cases a with rfl | rfl | rfl <;>
      rcases p57_fin3_cases b with rfl | rfl | rfl <;>
      simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hda 0
    · exact (((hda 3).sub (hda 0)).sub (hda 1)).div_const 2
    · exact ((((hda 5).sub (hda 3)).sub (hda 4)).add (hda 1)).div_const 2
    · exact (((hda 3).sub (hda 0)).sub (hda 1)).div_const 2
    · exact hda 1
    · exact (((hda 4).sub (hda 1)).sub (hda 2)).div_const 2
    · exact ((((hda 5).sub (hda 3)).sub (hda 4)).add (hda 1)).div_const 2
    · exact (((hda 4).sub (hda 1)).sub (hda 2)).div_const 2
    · exact hda 2
  have hcM : ∀ a b : Fin 3, Continuous fun q : ℝ × (Fin 6 → ℂ) =>
      ((p57_Abary q.1).map Complex.ofReal * gramMatrixOfInv4 q.2 *
        ((p57_Abary q.1).map Complex.ofReal)ᵀ) a b := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine continuous_finsetSum _ fun e _ => ?_
    exact (continuous_finsetSum _ fun c _ => (hcA a c).mul (hcG c e)).mul (hcA b e)
  refine continuous_pi fun k => ?_
  rcases p57_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [p57_baryInv, p57_invOfGram, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · exact hcM 0 0
  · exact hcM 1 1
  · exact hcM 2 2
  · exact ((hcM 0 0).add (continuous_const.mul (hcM 0 1))).add (hcM 1 1)
  · exact ((hcM 1 1).add (continuous_const.mul (hcM 1 2))).add (hcM 2 2)
  · exact (((((hcM 0 0).add (hcM 1 1)).add (hcM 2 2)).add
      (continuous_const.mul (hcM 0 1))).add
      (continuous_const.mul (hcM 0 2))).add (continuous_const.mul (hcM 1 2))

private noncomputable def p57_zBary (α : ℝ) (z : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  let d : Fin 3 → Fin 4 → ℂ := fun a μ =>
    ∑ b : Fin 3, ((p57_Abary α a b : ℝ) : ℂ) * diffTuple4 z b μ
  ![d 0 + d 1 + d 2, d 1 + d 2, d 2, 0]

private lemma p57_invariantMap4_zBary (α : ℝ) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (p57_zBary α z) = p57_baryInv α (invariantMap4 z) := by
  refine p57_gramMatrixOfInv4_injective ?_
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    (p57_Abary α).map Complex.ofReal * gramMatrixOfInv4 (invariantMap4 z) *
      ((p57_Abary α).map Complex.ofReal)ᵀ
  have hMT : Mᵀ = M := by
    dsimp [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      gramMatrixOfInv4_transpose, Matrix.mul_assoc]
  rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]
  change gramMatrix4 (p57_zBary α z) = gramMatrixOfInv4 (p57_invOfGram M)
  rw [p57_gramMatrixOfInv4_invOfGram hMT]
  have hdiff : ∀ a : Fin 3, diffTuple4 (p57_zBary α z) a =
      fun μ => ∑ b : Fin 3, ((p57_Abary α a b : ℝ) : ℂ) * diffTuple4 z b μ := fun a => by
    ext μ
    rcases p57_fin3_cases a with rfl | rfl | rfl <;>
      simp [diffTuple4, p57_zBary]
  ext a b
  change complexMinkowskiBilin (diffTuple4 (p57_zBary α z) a)
    (diffTuple4 (p57_zBary α z) b) = M a b
  rw [hdiff a, hdiff b]
  dsimp [M]
  rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]
  have hz : ∀ c e : Fin 3, gramMatrix4 z c e =
      diffTuple4 z c 0 * diffTuple4 z e 0 - diffTuple4 z c 1 * diffTuple4 z e 1 -
        diffTuple4 z c 2 * diffTuple4 z e 2 - diffTuple4 z c 3 * diffTuple4 z e 3 :=
    fun c e => p57_complexMinkowskiBilin_explicit _ _
  rw [p57_complexMinkowskiBilin_explicit]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Fin.sum_univ_three, hz]
  ring

private lemma p57_zBary_mem_forward_tube {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 4) :
    p57_zBary α z ∈ forward_tube_n 4 := by
  let v : Fin 3 → Fin 4 → ℝ := fun a μ => -(diffTuple4 z a μ).im
  have hv_flc : ∀ a : Fin 3, v a ∈ forward_light_cone := fun a => by
    have hft := hz ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (Nat.succ_lt_succ a.isLt)
    have hdiff_eq : diffTuple4 z a =
        z ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ -
        z ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ := by
      rcases p57_fin3_cases a with rfl | rfl | rfl <;> rfl
    simpa [v, hdiff_eq] using hft
  have hv_avg : (1 / 3 : ℝ) • v 0 + (1 / 3 : ℝ) • v 1 + (1 / 3 : ℝ) • v 2 ∈
      forward_light_cone := by
    have h01 : (1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 1 ∈ forward_light_cone :=
      forward_light_cone_convex (hv_flc 0) (hv_flc 1) (by norm_num) (by norm_num) (by norm_num)
    have h012 := forward_light_cone_convex h01 (hv_flc 2)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    convert h012 using 1
    ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  intro j hj
  let a : Fin 3 := ⟨j.val, by omega⟩
  have hdiff_eq : p57_zBary α z j - p57_zBary α z ⟨j.val + 1, hj⟩ =
      diffTuple4 (p57_zBary α z) a := by
    rcases p57_fin4_cases j with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact absurd hj (by decide)
  have him : (fun μ => -((p57_zBary α z j - p57_zBary α z ⟨j.val + 1, hj⟩) μ).im) =
      (1 - α) • v a + α • ((1 / 3 : ℝ) • v 0 + (1 / 3 : ℝ) • v 1 + (1 / 3 : ℝ) • v 2) := by
    rw [hdiff_eq]
    ext μ
    have hdz : diffTuple4 (p57_zBary α z) a μ =
        ∑ b : Fin 3, ((p57_Abary α a b : ℝ) : ℂ) * diffTuple4 z b μ := by
      rcases p57_fin3_cases a with ha | ha | ha <;> simp [ha, diffTuple4, p57_zBary]
    rw [hdz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, p57_Abary, Matrix.of_apply,
      Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rcases p57_fin3_cases a with ha | ha | ha <;> simp [ha] <;> ring
  rw [him]
  exact forward_light_cone_convex (hv_flc a) hv_avg (sub_nonneg.mpr hα1) hα0 (by ring)

private def p57_xBary (y : Fin 4 → Fin 4 → ℝ) (α : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let d : Fin 3 → Fin 4 → ℝ := fun a μ =>
    ∑ b : Fin 3, p57_Abary α a b * p57_realDiffs y b μ
  ![d 0 + d 1 + d 2, d 1 + d 2, d 2, 0]

private lemma p57_coeReal_xBary (y : Fin 4 → Fin 4 → ℝ) (α : ℝ) :
    coeReal 4 (p57_xBary y α) = p57_zBary α (coeReal 4 y) := by
  have hd : ∀ b : Fin 3, ∀ μ : Fin 4, diffTuple4 (coeReal 4 y) b μ = (p57_realDiffs y b μ : ℂ) :=
    fun b μ => by
      rcases p57_fin3_cases b with rfl | rfl | rfl <;> simp [diffTuple4, coeReal, p57_realDiffs]
  ext i μ
  rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;>
  · simp [coeReal, p57_xBary, p57_zBary, hd, Fin.sum_univ_three]

private lemma p57_realDiffs_xBary (y : Fin 4 → Fin 4 → ℝ) (α : ℝ) (a : Fin 3) :
    p57_realDiffs (p57_xBary y α) a = ∑ b : Fin 3, p57_Abary α a b • p57_realDiffs y b := by
  ext μ
  rcases p57_fin3_cases a with rfl | rfl | rfl <;>
    simp [p57_realDiffs, p57_xBary, Fin.sum_univ_three]

private lemma p57_hull_mem_of_weights {y : Fin 4 → Fin 4 → ℝ} {l : Fin 3 → ℝ}
    (hl_nn : ∀ j, 0 ≤ l j) (hl_sum : (∑ j : Fin 3, l j) = 1) :
    (∑ j : Fin 3, l j • p57_realDiffs y j) ∈ jost_convex_hull 4 y := by
  have hmem : ∀ j : Fin 3, p57_realDiffs y j ∈ jost_differences_n 4 y := fun j => by
    rcases p57_fin3_cases j with rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  exact (convex_convexHull ℝ (jost_differences_n 4 y)).sum_mem
    (fun j _ => hl_nn j) hl_sum fun j _ => subset_convexHull ℝ _ (hmem j)

private lemma p57_perm_Dmat_det_ne_zero {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx0_det : (p57_Dmat x₀).det ≠ 0)
    (π : Equiv.Perm (Fin 4)) :
    (p57_Dmat (x₀ ∘ π)).det ≠ 0 := by
  have hsp : ∀ a : Fin 3, ∃ c : Fin 3 → ℝ,
      p57_realDiffs x₀ a = ∑ b : Fin 3, c b • p57_realDiffs (x₀ ∘ π) b := fun a => by
    have ha : p57_realDiffs x₀ a =
        (x₀ ∘ π) (π.symm a.castSucc) - (x₀ ∘ π) (π.symm a.succ) := by
      rcases p57_fin3_cases a with rfl | rfl | rfl <;> simp [p57_realDiffs]
    rw [ha]; exact p57_diff_in_span (x₀ ∘ π) _ _
  choose P hP using hsp
  have hmul : p57_Dmat x₀ = Matrix.of P * p57_Dmat (x₀ ∘ π) := by
    ext a c
    have hc := congrFun (hP a) ⟨c.val, by omega⟩
    simpa [p57_Dmat, Matrix.mul_apply, Fin.sum_univ_three] using hc
  intro hpi0
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hpi0, mul_zero] at hdet_eq
  exact hx0_det hdet_eq

private lemma p57_interior_jost_strict_of_nonpos {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) (hx3 : ∀ i : Fin 4, x₀ i 3 = 0)
    (hx0_det : (p57_Dmat x₀).det ≠ 0) (π : Equiv.Perm (Fin 4))
    (hnonpos : ∀ v ∈ jost_convex_hull 4 (x₀ ∘ π), minkowskiInner v v ≤ 0)
    {l : Fin 3 → ℝ} (hl_pos : ∀ j, 0 < l j) (hl_sum : (∑ j : Fin 3, l j) = 1) :
    minkowskiInner (∑ j : Fin 3, l j • p57_realDiffs (x₀ ∘ π) j)
      (∑ j : Fin 3, l j • p57_realDiffs (x₀ ∘ π) j) < 0 := by
  obtain ⟨y, hy_eq⟩ : ∃ y : Fin 4 → Fin 4 → ℝ, y = x₀ ∘ π := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : Fin 3 → Fin 4 → ℝ, d = p57_realDiffs y := ⟨_, rfl⟩
  obtain ⟨w, hw_eq⟩ : ∃ w : Fin 4 → ℝ, w = ∑ j : Fin 3, l j • d j := ⟨_, rfl⟩
  rw [← hy_eq, ← hd_eq, ← hw_eq]
  have hw_le : minkowskiInner w w ≤ 0 := by
    rw [hw_eq, hd_eq, hy_eq]
    exact hnonpos _ (p57_hull_mem_of_weights (fun j => (hl_pos j).le) hl_sum)
  refine lt_of_le_of_ne hw_le fun hw0 => ?_
  by_cases hle_all : ∀ m : Fin 3, minkowskiInner w (d m) ≤ 0
  · have hm0 : ∀ m : Fin 3, minkowskiInner w (d m) = 0 := fun m => by
      have hsum0 : (∑ j : Fin 3, l j * minkowskiInner w (d j)) = 0 := by
        calc (∑ j : Fin 3, l j * minkowskiInner w (d j))
            = minkowskiInner w w := by
              conv_rhs => rw [hw_eq]
              rw [p57_minkowskiInner_sum_right]
              simp only [← hw_eq]
          _ = 0 := hw0
      rw [Fin.sum_univ_three] at hsum0
      have t0 : l 0 * minkowskiInner w (d 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hl_pos 0).le (hle_all 0)
      have t1 : l 1 * minkowskiInner w (d 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hl_pos 1).le (hle_all 1)
      have t2 : l 2 * minkowskiInner w (d 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hl_pos 2).le (hle_all 2)
      have hm_prod : l m * minkowskiInner w (d m) = 0 := by
        rcases p57_fin3_cases m with rfl | rfl | rfl <;> linarith only [hsum0, t0, t1, t2]
      exact (mul_eq_zero.mp hm_prod).resolve_left (hl_pos m).ne'
    have hD_det : (p57_Dmat y).det ≠ 0 := by
      rw [hy_eq]; exact p57_perm_Dmat_det_ne_zero hx0_det π
    have hy3 : ∀ i : Fin 4, y i 3 = 0 := fun i => by rw [hy_eq]; exact hx3 (π i)
    have hd3 : ∀ m : Fin 3, d m 3 = 0 := fun m => by
      rw [hd_eq]
      rcases p57_fin3_cases m with rfl | rfl | rfl <;> simp [p57_realDiffs, hy3]
    let u : Fin 3 → ℝ := ![w 0, -w 1, -w 2]
    have hDu : p57_Dmat y *ᵥ u = 0 := by
      ext m
      have hm := hm0 m
      rw [minkowskiInner_explicit, hd3 m] at hm
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
      have h0 : p57_Dmat y m 0 = d m 0 := by rw [hd_eq]; rfl
      have h1 : p57_Dmat y m 1 = d m 1 := by rw [hd_eq]; rfl
      have h2 : p57_Dmat y m 2 = d m 2 := by rw [hd_eq]; rfl
      rw [h0, h1, h2]
      dsimp [u]; linarith
    have hu0 : u = 0 := by
      have hunit : IsUnit (p57_Dmat y).det := isUnit_iff_ne_zero.mpr hD_det
      calc u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
        _ = ((p57_Dmat y)⁻¹ * p57_Dmat y) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (p57_Dmat y)⁻¹ *ᵥ (p57_Dmat y *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (p57_Dmat y)⁻¹ *ᵥ 0 := by rw [hDu]
        _ = 0 := Matrix.mulVec_zero _
    have hw_zero : ∀ c : Fin 3, w ⟨c.val, by omega⟩ = 0 := fun c => by
      have huc := congrFun hu0 c
      rcases p57_fin3_cases c with rfl | rfl | rfl
      · simpa [u] using huc
      · have : -w 1 = 0 := by simpa [u] using huc
        change w 1 = 0; linarith
      · have : -w 2 = 0 := by simpa [u] using huc
        change w 2 = 0; linarith
    have hDT_l : (p57_Dmat y)ᵀ *ᵥ l = 0 := by
      ext c
      have hwc : w ⟨c.val, by omega⟩ = 0 := hw_zero c
      rw [hw_eq] at hwc
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwc
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply]
      have h0 : p57_Dmat y 0 c = d 0 ⟨c.val, by omega⟩ := by rw [hd_eq]; rfl
      have h1 : p57_Dmat y 1 c = d 1 ⟨c.val, by omega⟩ := by rw [hd_eq]; rfl
      have h2 : p57_Dmat y 2 c = d 2 ⟨c.val, by omega⟩ := by rw [hd_eq]; rfl
      rw [h0, h1, h2]; linarith only [hwc]
    have hl0 : l = 0 := by
      have hDT_det : (p57_Dmat y)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hD_det
      have hunit : IsUnit (p57_Dmat y)ᵀ.det := isUnit_iff_ne_zero.mpr hDT_det
      calc l = 1 *ᵥ l := (Matrix.one_mulVec l).symm
        _ = (((p57_Dmat y)ᵀ)⁻¹ * (p57_Dmat y)ᵀ) *ᵥ l := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = ((p57_Dmat y)ᵀ)⁻¹ *ᵥ ((p57_Dmat y)ᵀ *ᵥ l) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((p57_Dmat y)ᵀ)⁻¹ *ᵥ 0 := by rw [hDT_l]
        _ = 0 := Matrix.mulVec_zero _
    have hl00 : l 0 = 0 := congrFun hl0 0
    linarith [hl_pos 0]
  · push Not at hle_all
    rcases hle_all with ⟨m, hm_pos⟩
    have hdm_sp : minkowskiInner (d m) (d m) < 0 := by
      rw [hd_eq, hy_eq]
      rcases p57_fin3_cases m with rfl | rfl | rfl <;> exact hx₀ _ _ (π.injective.ne (by decide))
    let p : ℝ := minkowskiInner w (d m)
    let b : ℝ := minkowskiInner (d m) (d m)
    let t : ℝ := min (1 / 2) (p / (2 * p - b))
    have ht_pos : 0 < t :=
      lt_min (by norm_num) (div_pos hm_pos (by linarith only [hm_pos, hdm_sp]))
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hcv_mem : (1 - t) • w + t • d m ∈ jost_convex_hull 4 y := by
      have hw_hull : w ∈ jost_convex_hull 4 y := by
        rw [hw_eq, hd_eq]
        exact p57_hull_mem_of_weights (fun j => (hl_pos j).le) hl_sum
      have hdm_hull : d m ∈ jost_convex_hull 4 y := subset_convexHull ℝ _ (by
        rw [hd_eq]
        rcases p57_fin3_cases m with rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩)
      exact (convex_convexHull ℝ (jost_differences_n 4 y))
        hw_hull hdm_hull (by linarith) ht_pos.le (by ring)
    have hcv_le := hnonpos _ (by rw [← hy_eq]; exact hcv_mem)
    have hcv_exp : minkowskiInner ((1 - t) • w + t • d m) ((1 - t) • w + t • d m) =
        t * (2 * (1 - t) * p + t * b) := by
      rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_right, p57_minkowskiInner_add_right]
      simp only [p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right]
      rw [p57_minkowskiInner_symm (d m) w, hw0]
      dsimp [p, b]; ring
    have hlin : t * (2 * p - b) ≤ p := by
      have h1 : t ≤ p / (2 * p - b) := min_le_right _ _
      have hden : 0 < 2 * p - b := by linarith only [hm_pos, hdm_sp]
      calc t * (2 * p - b) ≤ (p / (2 * p - b)) * (2 * p - b) :=
            mul_le_mul_of_nonneg_right h1 hden.le
        _ = p := div_mul_cancel₀ _ hden.ne'
    have hcv_pos : 0 < t * (2 * (1 - t) * p + t * b) := by
      refine mul_pos ht_pos ?_
      have h2 : 2 * (1 - t) * p + t * b = 2 * p - t * (2 * p - b) := by ring
      rw [h2]; linarith only [hm_pos, hlin]
    linarith only [hcv_le, hcv_exp, hcv_pos]

private lemma p57_xBary_damp_mem_jost {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) (hx3 : ∀ i : Fin 4, x₀ i 3 = 0)
    (hx0_det : (p57_Dmat x₀).det ≠ 0) (π : Equiv.Perm (Fin 4))
    (hnonpos : ∀ v ∈ jost_convex_hull 4 (x₀ ∘ π), minkowskiInner v v ≤ 0)
    {lam α : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    p57_xBary (p57_xDamp x₀ lam ∘ π) α ∈ jost_points_n 4 := by
  intro v hv
  obtain ⟨c, hc_nn, hc_sum, rfl⟩ := p57_mem_jost_convex_hull_four hv
  obtain ⟨l, hl_eq⟩ : ∃ l : Fin 3 → ℝ, l = fun b => (1 - α) * c b + α / 3 := ⟨_, rfl⟩
  have hl_pos : ∀ b : Fin 3, 0 < l b := fun b => by
    rw [hl_eq]
    have h1 : 0 ≤ (1 - α) * c b := mul_nonneg (sub_nonneg.mpr hα1) (hc_nn b)
    linarith only [h1, hα0]
  have hl_sum : (∑ b : Fin 3, l b) = 1 := by
    rw [hl_eq]
    simp only [Fin.sum_univ_three] at hc_sum ⊢
    linear_combination (1 - α) * hc_sum
  obtain ⟨dampVec, hdamp_vec⟩ : ∃ v : Fin 4 → ℝ,
      v = ∑ b : Fin 3, l b • p57_realDiffs (p57_xDamp x₀ lam ∘ π) b := ⟨_, rfl⟩
  obtain ⟨undampVec, hundamp_vec⟩ : ∃ v : Fin 4 → ℝ,
      v = ∑ b : Fin 3, l b • p57_realDiffs (x₀ ∘ π) b := ⟨_, rfl⟩
  have hveq : ∑ a : Fin 3, c a • p57_realDiffs (p57_xBary (p57_xDamp x₀ lam ∘ π) α) a =
      dampVec := by
    ext μ
    simp only [Fin.sum_univ_three] at hc_sum
    rw [hdamp_vec, hl_eq]
    simp only [p57_realDiffs_xBary, Finset.sum_apply, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, p57_Abary, Matrix.of_apply,
      Fin.reduceEq, ↓reduceIte]
    linear_combination ((α / 3) * (p57_realDiffs (p57_xDamp x₀ lam ∘ π) 0 μ +
      p57_realDiffs (p57_xDamp x₀ lam ∘ π) 1 μ +
      p57_realDiffs (p57_xDamp x₀ lam ∘ π) 2 μ)) * hc_sum
  have hdamp_eq : ∀ μ : Fin 4, dampVec μ = if μ = 0 then lam * undampVec 0 else undampVec μ := by
    intro μ
    rw [hdamp_vec, hundamp_vec]
    by_cases hμ : μ = 0
    · subst hμ
      simp [Fin.sum_univ_three, p57_realDiffs, p57_xDamp]; ring
    · simp [Fin.sum_univ_three, p57_realDiffs, p57_xDamp, hμ]
  change minkowskiInner (∑ a : Fin 3, c a • p57_realDiffs (p57_xBary (p57_xDamp x₀ lam ∘ π) α) a)
    (∑ a : Fin 3, c a • p57_realDiffs (p57_xBary (p57_xDamp x₀ lam ∘ π) α) a) < 0
  rw [hveq]
  have hle : minkowskiInner dampVec dampVec ≤ minkowskiInner undampVec undampVec := by
    rw [minkowskiInner_explicit, minkowskiInner_explicit, hdamp_eq 0, hdamp_eq 1, hdamp_eq 2,
      hdamp_eq 3]
    simp only [↓reduceIte, Fin.reduceEq]
    have hsq : lam ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam1]
    have hud : 0 ≤ undampVec 0 ^ 2 := sq_nonneg _
    nlinarith only [hsq, hud]
  have hlt_raw := p57_interior_jost_strict_of_nonpos hx₀ hx3 hx0_det π hnonpos hl_pos hl_sum
  have hlt : minkowskiInner undampVec undampVec < 0 := by
    rw [hundamp_vec]; exact hlt_raw
  exact hle.trans_lt hlt

private noncomputable def p57_baryPath (π : Equiv.Perm (Fin 4)) (x₀ : Fin 4 → Fin 4 → ℝ)
    (q : ℝ × ℝ) : Fin 6 → ℂ :=
  permInv4 π⁻¹ (p57_baryInv q.1 (permInv4 π (invariantMap4 (coeReal 4 (p57_xDamp x₀ q.2)))))

private lemma p57_continuous_baryPath (π : Equiv.Perm (Fin 4)) (x₀ : Fin 4 → Fin 4 → ℝ) :
    Continuous (p57_baryPath π x₀) := by
  have h0 : Continuous fun q : ℝ × ℝ => invariantMap4 (coeReal 4 (p57_xDamp x₀ q.2)) := by
    simpa only [Function.comp_def] using (p57_continuous_xDamp_inv x₀).comp continuous_snd
  have h1 : Continuous fun q : ℝ × ℝ =>
      (q.1, permInv4 π (invariantMap4 (coeReal 4 (p57_xDamp x₀ q.2)))) := by
    have hp : Continuous fun q : ℝ × ℝ =>
        permInv4 π (invariantMap4 (coeReal 4 (p57_xDamp x₀ q.2))) := by
      simpa only [Function.comp_def] using (continuous_permInv4 π).comp h0
    exact continuous_fst.prodMk hp
  have h2 := (continuous_permInv4 π⁻¹).comp (p57_continuous_baryInv.comp h1)
  have h3 : Continuous fun q : ℝ × ℝ => p57_baryPath π x₀ q := by
    simpa only [Function.comp_def, p57_baryPath] using h2
  exact h3

private noncomputable def p57_baryW (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) (α : ℝ) :
    Fin 6 → ℂ :=
  permInv4 π⁻¹ (p57_baryInv α (permInv4 π W))

private lemma p57_continuous_baryW (π : Equiv.Perm (Fin 4)) :
    Continuous (fun q : ℝ × (Fin 6 → ℂ) => p57_baryW π q.2 q.1) := by
  have hp : Continuous fun q : ℝ × (Fin 6 → ℂ) => permInv4 π q.2 := by
    simpa only [Function.comp_def] using (continuous_permInv4 π).comp continuous_snd
  have h1 : Continuous fun q : ℝ × (Fin 6 → ℂ) => (q.1, permInv4 π q.2) :=
    continuous_fst.prodMk hp
  have h2 := (continuous_permInv4 π⁻¹).comp (p57_continuous_baryInv.comp h1)
  simpa only [Function.comp_def, p57_baryW] using h2

private lemma p57_baryPath_uniform_close (π : Equiv.Perm (Fin 4)) (x₀ : Fin 4 → Fin 4 → ℝ)
    (lam₀ R_int : ℝ) (hRint_pos : 0 < R_int) :
    ∃ r_α > 0, ∀ α ∈ Set.Icc (0 : ℝ) (min (1 / 2) (r_α / 2)), ∀ lam ∈ Set.Icc lam₀ 1,
      dist (p57_baryPath π x₀ (α, lam)) (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) <
        R_int / 2 := by
  let O_near : Set (ℝ × ℝ) :=
    { q | dist (p57_baryPath π x₀ q)
      (invariantMap4 (coeReal 4 (p57_xDamp x₀ q.2))) < R_int / 2 }
  have hOnear_open : IsOpen O_near :=
    isOpen_lt ((p57_continuous_baryPath π x₀).dist
      ((p57_continuous_xDamp_inv x₀).comp continuous_snd)) continuous_const
  have hK0_sub : ({0} : Set ℝ) ×ˢ Set.Icc lam₀ 1 ⊆ O_near := by
    rintro ⟨α, lam⟩ ⟨hα, _⟩
    have hα0 : α = 0 := hα
    subst hα0
    change dist (p57_baryPath π x₀ (0, lam))
      (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) < R_int / 2
    dsimp [p57_baryPath]
    rw [p57_baryInv_zero, permInv4_inv_cancel, dist_self]
    exact half_pos hRint_pos
  obtain ⟨r_α, hrα_pos, hrα_sub⟩ := p57_exists_uniform_ball_of_compact_subset_open
    (isCompact_singleton.prod isCompact_Icc) hOnear_open hK0_sub
  refine ⟨r_α, hrα_pos, fun α hα lam hlam => ?_⟩
  have hmem : (α, lam) ∈ Metric.ball ((0 : ℝ), lam) r_α := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by rw [dist_self]; exact hrα_pos)
    rw [dist_zero_right, Real.norm_of_nonneg hα.1]
    exact hα.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrα_pos))
  exact hrα_sub (0, lam) ⟨rfl, hlam⟩ hmem

private lemma p57_baryW_uniform_close (π : Equiv.Perm (Fin 4)) (W₀ : Fin 6 → ℂ)
    (α₀ R_int : ℝ)
    (hclose : ∀ α ∈ Set.Icc (0 : ℝ) α₀, dist (p57_baryW π W₀ α) W₀ < R_int) :
    ∃ δ₁ > 0, ∀ α ∈ Set.Icc (0 : ℝ) α₀, ∀ W ∈ Metric.ball W₀ δ₁,
      dist (p57_baryW π W α) W₀ < R_int := by
  let O_seg : Set (ℝ × (Fin 6 → ℂ)) := { q | dist (p57_baryW π q.2 q.1) W₀ < R_int }
  have hOseg_open : IsOpen O_seg :=
    isOpen_lt ((p57_continuous_baryW π).dist continuous_const) continuous_const
  have hK_W0 : Set.Icc (0 : ℝ) α₀ ×ˢ ({W₀} : Set (Fin 6 → ℂ)) ⊆ O_seg := by
    rintro ⟨α, W⟩ ⟨hα, hW⟩
    have hW0 : W = W₀ := hW
    subst hW0
    simpa only [O_seg, Set.mem_ofPred_eq] using hclose α hα
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := p57_exists_uniform_ball_of_compact_subset_open
    (isCompact_Icc.prod isCompact_singleton) hOseg_open hK_W0
  refine ⟨δ₁, hδ₁_pos, fun α hα W hW => ?_⟩
  have hmem : (α, W) ∈ Metric.ball (α, W₀) δ₁ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by rw [dist_self]; exact hδ₁_pos) (Metric.mem_ball.mp hW)
  have h : (α, W) ∈ O_seg := hδ₁_sub (α, W₀) ⟨hα, rfl⟩ hmem
  simpa only [O_seg, Set.mem_ofPred_eq] using h

private lemma p57_baryPath_mem_branch (k : Fin 12) (x₀ : Fin 4 → Fin 4 → ℝ) (α₀ lam : ℝ)
    (hmem : p57_baryInv α₀ (permInv4 (permChainFour k)
      (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam)))) ∈ invariantExtendedTube4) :
    p57_baryPath (permChainFour k) x₀ (α₀, lam) ∈
      invariantExtendedTubeBranch4 k := by
  have heq : p57_baryPath (permChainFour k) x₀ (α₀, lam) =
      permInv4 (permChainFour k)⁻¹ (p57_baryInv α₀ (permInv4 (permChainFour k)
        (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))))) := rfl
  change permInv4 (permChainFour k) (p57_baryPath (permChainFour k) x₀ (α₀, lam)) ∈
    invariantExtendedTube4
  have hinvc : permInv4 (permChainFour k) (permInv4 (permChainFour k)⁻¹
      (p57_baryInv α₀ (permInv4 (permChainFour k)
        (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam)))))) =
      p57_baryInv α₀ (permInv4 (permChainFour k)
        (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam)))) := by
    simpa using permInv4_inv_cancel (π := (permChainFour k)⁻¹) _
  rw [heq, hinvc]
  exact hmem

private lemma p57_branch_conn_of_real
    {x₀ : Fin 4 → Fin 4 → ℝ} (hx₀ : x₀ ∈ totallySpacelike4) (hx3 : ∀ i : Fin 4, x₀ i 3 = 0)
    (hx0_det : (p57_Dmat x₀).det ≠ 0)
    {lam₀ R_seg R_int : ℝ} (hlam₀ : lam₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hRint_pos : 0 < R_int) (hRint_le : R_int ≤ R_seg)
    (hB0_sub : Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam₀))) R_int ⊆
      (⋃ lam ∈ Set.Icc lam₀ 1,
        Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) R_seg) ∩
        invariantPermutedTube4)
    (k : Fin 12) :
    ∃ δ_k : ℝ, 0 < δ_k ∧
      ∀ W ∈ Metric.ball (invariantMap4 (coeReal 4 x₀)) δ_k ∩ invariantExtendedTubeBranch4 k,
        W ∈ connectedComponentIn
          ((⋃ lam ∈ Set.Icc lam₀ 1,
              Metric.ball (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))) R_seg) ∩
            invariantPermutedTube4)
          (invariantMap4 (coeReal 4 (p57_xDamp x₀ lam₀))) := by
  classical
  let π := permChainFour k
  let W₀ := invariantMap4 (coeReal 4 x₀)
  let W_damp : ℝ → Fin 6 → ℂ := fun lam => invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))
  let U_seg : Set (Fin 6 → ℂ) := ⋃ lam ∈ Set.Icc lam₀ 1, Metric.ball (W_damp lam) R_seg
  let O : Set (Fin 6 → ℂ) := U_seg ∩ invariantPermutedTube4
  let K : Set (Fin 6 → ℂ) := connectedComponentIn O (W_damp lam₀)
  have hB0_K : Metric.ball (W_damp lam₀) R_int ⊆ K :=
    (convex_ball (W_damp lam₀) R_int).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hRint_pos) hB0_sub
  by_cases htype1 : ∃ v ∈ jost_convex_hull 4 (x₀ ∘ π), 0 < minkowskiInner v v
  · rcases htype1 with ⟨v, hv_hull, hv_pos⟩
    obtain ⟨l, hl_nn, hl_sum, rfl⟩ := p57_mem_jost_convex_hull_four hv_hull
    let d := p57_realDiffs (x₀ ∘ π)
    let fw : ℝ → ℝ := fun ε =>
      minkowskiInner (∑ j : Fin 3, (l j + ε) • d j) (∑ j : Fin 3, (l j + ε) • d j)
    have hfw_cont : Continuous fw := by
      have hv_cont : ∀ μ : Fin 4, Continuous fun ε : ℝ =>
          (∑ j : Fin 3, (l j + ε) • d j) μ := fun μ => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact continuous_finsetSum _ fun j _ => (continuous_const.add continuous_id).mul
          continuous_const
      dsimp [fw]
      have heq : (fun ε => minkowskiInner (∑ j : Fin 3, (l j + ε) • d j)
          (∑ j : Fin 3, (l j + ε) • d j)) =
          fun ε =>
            (∑ j : Fin 3, (l j + ε) • d j) 0 * (∑ j : Fin 3, (l j + ε) • d j) 0 -
            (∑ j : Fin 3, (l j + ε) • d j) 1 * (∑ j : Fin 3, (l j + ε) • d j) 1 -
            (∑ j : Fin 3, (l j + ε) • d j) 2 * (∑ j : Fin 3, (l j + ε) • d j) 2 -
            (∑ j : Fin 3, (l j + ε) • d j) 3 * (∑ j : Fin 3, (l j + ε) • d j) 3 := by
        ext ε; exact minkowskiInner_explicit _ _
      rw [heq]
      exact ((((hv_cont 0).mul (hv_cont 0)).sub ((hv_cont 1).mul (hv_cont 1))).sub
        ((hv_cont 2).mul (hv_cont 2))).sub ((hv_cont 3).mul (hv_cont 3))
    have hfw0 : 0 < fw 0 := by simpa [fw] using hv_pos
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt (continuous_const (y := (0 : ℝ))) hfw_cont) 0 hfw0
    let ε₀ : ℝ := ρ / 2
    have hε0_pos : 0 < ε₀ := half_pos hρ_pos
    let w : Fin 3 → ℝ := fun j => l j + ε₀
    have hw_pos : ∀ j : Fin 3, 0 < w j := fun j => by dsimp [w]; linarith [hl_nn j]
    have hU5_pos : 0 < minkowskiInner (∑ j : Fin 3, w j • d j) (∑ j : Fin 3, w j • d j) := by
      have hfw_eps : 0 < fw ε₀ := hρ_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε0_pos.le]
        exact half_lt_self hρ_pos)
      exact hfw_eps
    let lamOf : ℝ → ℝ := fun s => lam₀ + (1 - lam₀) * ((s - 39 / 10) / (11 / 10))
    have hlamOf_cont : Continuous lamOf :=
      continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))
    have hlamOf_39 : lamOf (39 / 10) = lam₀ := by dsimp [lamOf]; ring
    have hlamOf_5 : lamOf 5 = 1 := by dsimp [lamOf]; ring
    have hlamOf_mem : ∀ s ∈ Set.Icc (39 / 10 : ℝ) 5, lamOf s ∈ Set.Icc lam₀ 1 := fun s hs => by
      have h1 : 0 ≤ (s - 39 / 10) / (11 / 10) := div_nonneg (by linarith [hs.1]) (by norm_num)
      have h2 : (s - 39 / 10) / (11 / 10) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith [hs.2]
      have h1ml : 0 ≤ 1 - lam₀ := by linarith [hlam₀.2]
      refine ⟨by dsimp [lamOf]; nlinarith, by dsimp [lamOf]; nlinarith⟩
    let xRef : ℝ → Fin 4 → Fin 4 → ℝ := fun s => p57_xDamp x₀ (lamOf s) ∘ π
    have hxCont : ContinuousOn xRef (Set.Icc (39 / 10 : ℝ) 5) :=
      (continuous_pi fun i => (continuous_apply (π i)).comp
        ((p57_continuous_xDamp x₀).comp hlamOf_cont)).continuousOn
    have hxRef5 : xRef 5 = x₀ ∘ π := by
      ext i μ; simp only [xRef, Function.comp_apply, hlamOf_5]
      by_cases hμ : μ = 0 <;> simp [p57_xDamp, hμ]
    have hU5_pos' : 0 < minkowskiInner (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)
        (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j) := by
      rw [hxRef5]; exact hU5_pos
    have hd0_sp : minkowskiInner (p57_realDiffs (xRef 5) 0) (p57_realDiffs (xRef 5) 0) < 0 := by
      rw [hxRef5]; exact hx₀ _ _ (π.injective.ne (by decide))
    have hA5_pos : 0 < (minkowskiInner (p57_realDiffs (xRef 5) ((1 : Equiv.Perm (Fin 3)) 0))
          (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)) ^ 2 -
        minkowskiInner (p57_realDiffs (xRef 5) ((1 : Equiv.Perm (Fin 3)) 0))
          (p57_realDiffs (xRef 5) ((1 : Equiv.Perm (Fin 3)) 0)) *
        minkowskiInner (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)
          (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j) := by
      simp only [Equiv.Perm.one_apply]
      have hsq : 0 ≤ (minkowskiInner (p57_realDiffs (xRef 5) 0)
          (∑ j : Fin 3, w j • p57_realDiffs (xRef 5) j)) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hd0_sp, hU5_pos']
    obtain ⟨δ, hδ_pos, hslide⟩ :=
      p57_aligned_slide xRef hxCont w hw_pos 1 hU5_pos' hA5_pos R_int hRint_pos
    refine ⟨δ, hδ_pos, fun W ⟨hW_ball, hW_br⟩ => ?_⟩
    have hk_et : permInv4 π W ∈ invariantExtendedTube4 := hW_br
    rw [invariantExtendedTube4_eq_image_forward_tube] at hk_et
    rcases hk_et with ⟨z, hz_ft, hz_eq⟩
    have hinv_ref : ∀ s : ℝ, invariantMap4 (coeReal 4 (xRef s)) = permInv4 π (W_damp (lamOf s)) :=
      fun s => by
        have h1 : coeReal 4 (xRef s) = coeReal 4 (p57_xDamp x₀ (lamOf s)) ∘ π := rfl
        rw [h1, invariantMap4_perm]
    have hdist_z : dist (invariantMap4 z) (invariantMap4 (coeReal 4 (xRef 5))) < δ := by
      rw [hz_eq, hinv_ref 5, hlamOf_5]
      have hW1 : W_damp 1 = W₀ := by
        dsimp only [W_damp, W₀]; rw [p57_xDamp_one]
      rw [hW1, p57_dist_permInv4_eq]
      exact Metric.mem_ball.mp hW_ball
    have hinvc : ∀ V : Fin 6 → ℂ, permInv4 π (permInv4 π⁻¹ V) = V := fun V => by
      simpa using permInv4_inv_cancel (π := π⁻¹) V
    obtain ⟨γ₀, hγ₀_cont, hγ₀_5, hγ₀_s⟩ := hslide z hz_ft hdist_z
    let γ : ℝ → Fin 6 → ℂ := fun s => permInv4 π⁻¹ (γ₀ s)
    have hγ_cont : ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) :=
      (continuous_permInv4 π⁻¹).continuousOn.comp hγ₀_cont (Set.mapsTo_univ _ _)
    have hγ_5 : γ 5 = W := by dsimp [γ]; rw [hγ₀_5, hz_eq, permInv4_inv_cancel]
    have hγ_sub_O : γ '' Set.Icc (39 / 10 : ℝ) 5 ⊆ O := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨h_et, h_dist⟩ := hγ₀_s s hs
      rw [hinv_ref s] at h_dist
      have hdist' : dist (γ s) (W_damp (lamOf s)) < R_int := by
        dsimp [γ]
        rw [← p57_dist_permInv4_eq π (permInv4 π⁻¹ (γ₀ s)) (W_damp (lamOf s)), hinvc]
        exact h_dist
      refine ⟨Set.mem_iUnion₂.mpr ⟨lamOf s, hlamOf_mem s hs,
          Metric.mem_ball.mpr (hdist'.trans_le hRint_le)⟩, ?_⟩
      rw [invariantPermutedTube4_eq_union_twelve_branches]
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      change permInv4 π (permInv4 π⁻¹ (γ₀ s)) ∈ invariantExtendedTube4
      rw [hinvc]
      exact h_et
    have h39_mem : (39 / 10 : ℝ) ∈ Set.Icc (39 / 10 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
    have hγ39_K : γ (39 / 10) ∈ K := by
      apply hB0_K
      obtain ⟨_, h_dist39⟩ := hγ₀_s (39 / 10) h39_mem
      rw [hinv_ref (39 / 10), hlamOf_39] at h_dist39
      rw [Metric.mem_ball]
      dsimp [γ]
      rw [← p57_dist_permInv4_eq π (permInv4 π⁻¹ (γ₀ (39 / 10))) (W_damp lam₀), hinvc]
      exact h_dist39
    have hγ_sub_K : γ '' Set.Icc (39 / 10 : ℝ) 5 ⊆ K := by
      have h1 := (isPreconnected_Icc.image γ hγ_cont).subset_connectedComponentIn
        ⟨39 / 10, h39_mem, rfl⟩ hγ_sub_O
      rwa [← connectedComponentIn_eq hγ39_K] at h1
    rw [← hγ_5]
    exact hγ_sub_K ⟨5, ⟨by norm_num, le_rfl⟩, rfl⟩
  · push Not at htype1
    let P : ℝ → ℝ → Fin 6 → ℂ := fun α lam => p57_baryPath π x₀ (α, lam)
    have hP_cont : Continuous fun q : ℝ × ℝ => P q.1 q.2 := p57_continuous_baryPath π x₀
    obtain ⟨r_α, hrα_pos, hP_dist_raw⟩ :=
      p57_baryPath_uniform_close π x₀ lam₀ R_int hRint_pos
    let α₀ : ℝ := min (1 / 2) (r_α / 2)
    have hα0_pos : 0 < α₀ := lt_min (by norm_num) (half_pos hrα_pos)
    have hα0_le1 : α₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hP_dist : ∀ α ∈ Set.Icc (0 : ℝ) α₀, ∀ lam ∈ Set.Icc lam₀ 1,
        dist (P α lam) (W_damp lam) < R_int / 2 := hP_dist_raw
    have hP_branch : ∀ lam ∈ Set.Icc lam₀ 1, P α₀ lam ∈ invariantExtendedTubeBranch4 k :=
      fun lam hlam => p57_baryPath_mem_branch k x₀ α₀ lam (by
        have hlam0_le : 0 ≤ lam := (lt_of_lt_of_le hlam₀.1 hlam.1).le
        have hjost : p57_xBary (p57_xDamp x₀ lam ∘ π) α₀ ∈ jost_points_n 4 :=
          p57_xBary_damp_mem_jost hx₀ hx3 hx0_det π htype1 hlam0_le hlam.2 hα0_pos hα0_le1
        have hext : coeReal 4 (p57_xBary (p57_xDamp x₀ lam ∘ π) α₀) ∈ extended_tube_n 4 :=
          (jost_theorem 4 _ (by norm_num)).mp hjost
        have hinv_eq : invariantMap4 (coeReal 4 (p57_xBary (p57_xDamp x₀ lam ∘ π) α₀)) =
            p57_baryInv α₀ (permInv4 π (W_damp lam)) := by
          rw [p57_coeReal_xBary, p57_invariantMap4_zBary]
          have h1 : coeReal 4 (p57_xDamp x₀ lam ∘ π) = coeReal 4 (p57_xDamp x₀ lam) ∘ π := rfl
          rw [h1, invariantMap4_perm]
        rw [← hinv_eq]
        exact ⟨_, hext, rfl⟩)
    have hP_pt : ∀ lam ∈ Set.Icc lam₀ 1, P α₀ lam ∈ invariantPermutedTube4 := fun lam hlam => by
      rw [invariantPermutedTube4_eq_union_twelve_branches]
      exact Set.mem_iUnion.mpr ⟨k, hP_branch lam hlam⟩
    have hlam0_mem : lam₀ ∈ Set.Icc lam₀ 1 := ⟨le_rfl, by linarith [hlam₀.2]⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc lam₀ 1 := ⟨by linarith [hlam₀.2], le_rfl⟩
    have hW1_eq : W_damp 1 = W₀ := by
      dsimp only [W_damp, W₀]; rw [p57_xDamp_one]
    have hP0_K : P α₀ lam₀ ∈ K :=
      hB0_K ((hP_dist α₀ ⟨hα0_pos.le, le_rfl⟩ lam₀ hlam0_mem).trans (half_lt_self hRint_pos))
    have hP_sub_O : (fun lam => P α₀ lam) '' Set.Icc lam₀ 1 ⊆ O := by
      rintro _ ⟨lam, hlam, rfl⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨lam, hlam, Metric.mem_ball.mpr
          ((hP_dist α₀ ⟨hα0_pos.le, le_rfl⟩ lam hlam).trans_le
            ((half_lt_self hRint_pos).le.trans hRint_le))⟩,
        hP_pt lam hlam⟩
    have hP_sub_K : (fun lam => P α₀ lam) '' Set.Icc lam₀ 1 ⊆ K := by
      have h1 := (isPreconnected_Icc.image (fun lam => P α₀ lam)
        (hP_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        ).subset_connectedComponentIn ⟨lam₀, hlam0_mem, rfl⟩ hP_sub_O
      rwa [← connectedComponentIn_eq hP0_K] at h1
    have hP1_K : P α₀ 1 ∈ K := hP_sub_K ⟨1, h1_mem, rfl⟩
    have hP1_ball : P α₀ 1 ∈ Metric.ball W₀ R_int ∩ invariantPermutedTube4 := by
      have hd := hP_dist α₀ ⟨hα0_pos.le, le_rfl⟩ 1 h1_mem
      rw [hW1_eq] at hd
      exact ⟨hd.trans (half_lt_self hRint_pos), hP_pt 1 h1_mem⟩
    obtain ⟨r_P1, hrP1_pos, hrP1_sub⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter isOpen_invariantPermutedTube4) (P α₀ 1) hP1_ball
    have hrP1_sub_O : Metric.ball (P α₀ 1) r_P1 ⊆ O := fun V hV =>
      ⟨Set.mem_iUnion₂.mpr ⟨1, h1_mem, by
          rw [hW1_eq]
          exact Metric.ball_subset_ball hRint_le (hrP1_sub hV).1⟩,
        (hrP1_sub hV).2⟩
    have hBP1_K : Metric.ball (P α₀ 1) r_P1 ⊆ K := by
      have h1 := (convex_ball (P α₀ 1) r_P1).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hrP1_pos) hrP1_sub_O
      rwa [← connectedComponentIn_eq hP1_K] at h1
    let γ₁ : (Fin 6 → ℂ) → ℝ → Fin 6 → ℂ := fun W α => p57_baryW π W α
    have hγ₁_cont : Continuous fun q : ℝ × (Fin 6 → ℂ) => γ₁ q.2 q.1 :=
      p57_continuous_baryW π
    have hW1_eq' : invariantMap4 (coeReal 4 (p57_xDamp x₀ 1)) = W₀ := hW1_eq
    obtain ⟨δ₁, hδ₁_pos, hδ₁_close⟩ := p57_baryW_uniform_close π W₀ α₀ R_int
      (fun α hα => by
        have h1 : p57_baryW π W₀ α = P α 1 := by
          dsimp [p57_baryW, P, p57_baryPath]; rw [hW1_eq']
        rw [h1, ← hW1_eq]
        exact (hP_dist α hα 1 h1_mem).trans (half_lt_self hRint_pos))
    have hP1_contW : Continuous fun W : Fin 6 → ℂ => γ₁ W α₀ := by
      have h1 : Continuous fun W : Fin 6 → ℂ => (α₀, W) := continuous_const.prodMk continuous_id
      simpa only [Function.comp_def, γ₁] using (p57_continuous_baryW π).comp h1
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp
      ((Metric.isOpen_ball : IsOpen (Metric.ball (P α₀ 1) r_P1)).preimage hP1_contW) W₀ (by
        have heq : γ₁ W₀ α₀ = P α₀ 1 := by
          dsimp [γ₁, p57_baryW, P, p57_baryPath]; rw [hW1_eq']
        rw [Set.mem_preimage, heq]
        exact Metric.mem_ball_self hrP1_pos)
    let δ_k : ℝ := min δ₁ δ₂
    refine ⟨δ_k, lt_min hδ₁_pos hδ₂_pos, fun W ⟨hW_ball, hW_br⟩ => ?_⟩
    have hk_et : permInv4 π W ∈ invariantExtendedTube4 := hW_br
    rw [invariantExtendedTube4_eq_image_forward_tube] at hk_et
    rcases hk_et with ⟨z, hz_ft, hz_eq⟩
    have hγW_cont : ContinuousOn (γ₁ W) (Set.Icc (0 : ℝ) α₀) := by
      have h1 : Continuous fun α : ℝ => (α, W) := continuous_id.prodMk continuous_const
      have h2 : Continuous (γ₁ W) := by
        simpa only [Function.comp_def, γ₁] using (p57_continuous_baryW π).comp h1
      exact h2.continuousOn
    have hγW_sub_O : γ₁ W '' Set.Icc (0 : ℝ) α₀ ⊆ O := by
      rintro _ ⟨α, hα, rfl⟩
      have hdist_W : dist (γ₁ W α) W₀ < R_int :=
        hδ₁_close α hα W (Metric.ball_subset_ball (min_le_left _ _) hW_ball)
      refine ⟨Set.mem_iUnion₂.mpr ⟨1, h1_mem, by
          rw [hW1_eq]; exact Metric.mem_ball.mpr (hdist_W.trans_le hRint_le)⟩, ?_⟩
      rw [invariantPermutedTube4_eq_union_twelve_branches]
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      change permInv4 π (permInv4 π⁻¹ (p57_baryInv α (permInv4 π W))) ∈ invariantExtendedTube4
      have hinvc2 : permInv4 π (permInv4 π⁻¹ (p57_baryInv α (permInv4 π W))) =
          p57_baryInv α (permInv4 π W) := by
        simpa using permInv4_inv_cancel (π := π⁻¹) (p57_baryInv α (permInv4 π W))
      rw [hinvc2, ← hz_eq, ← p57_invariantMap4_zBary]
      exact ⟨p57_zBary α z,
        forward_tube_subset_extended_tube_n 4
          (p57_zBary_mem_forward_tube hα.1 (hα.2.trans hα0_le1) hz_ft), rfl⟩
    have hγW_α0_K : γ₁ W α₀ ∈ K :=
      hBP1_K (hδ₂_sub (Metric.ball_subset_ball (min_le_right _ _) hW_ball))
    have hγW_sub_K : γ₁ W '' Set.Icc (0 : ℝ) α₀ ⊆ K := by
      have h1 := (isPreconnected_Icc.image (γ₁ W) hγW_cont).subset_connectedComponentIn
        ⟨α₀, ⟨hα0_pos.le, le_rfl⟩, rfl⟩ hγW_sub_O
      rwa [← connectedComponentIn_eq hγW_α0_K] at h1
    have hγW0 : γ₁ W 0 = W := by
      dsimp [γ₁, p57_baryW]; rw [p57_baryInv_zero, permInv4_inv_cancel]
    rw [← hγW0]
    exact hγW_sub_K ⟨0, ⟨le_rfl, hα0_pos.le⟩, rfl⟩

private lemma p57_exists_local_ball_extension
    {W₀ : Fin 6 → ℂ} (hW₀ : ∀ k : Fin 6, (W₀ k).im = 0 ∧ (W₀ k).re < 0)
    (hdet : 0 < (gramDet4 W₀).re) :
    ∃ r_loc : ℝ, 0 < r_loc ∧
      Metric.ball W₀ r_loc ⊆ invariantCutDomain4 ∧
      ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
        ∃ G_loc : (Fin 6 → ℂ) → ℂ,
          DifferentiableOn ℂ G_loc (Metric.ball W₀ r_loc) ∧
          Set.EqOn G_loc f (Metric.ball W₀ r_loc ∩ invariantPermutedTube4) := by
  classical
  obtain ⟨x₀, hx₀, hx3, hx_base, hx_inv⟩ := p57_realize_U12 hW₀ hdet
  have hx0_det : (p57_Dmat x₀).det ≠ 0 := p57_Dmat_det_ne_zero_of_eq hx3 hx_inv hdet
  obtain ⟨lam₀, hlam₀, R_seg, R_int, hRseg_pos, hRint_pos, hRint_le, hB0_sub, hVW_ext⟩ :=
    p57_exists_section_package_of_real hx₀ hx3 hx_base hx0_det
  have hbr := fun k : Fin 12 => p57_branch_conn_of_real hx₀ hx3 hx0_det
    hlam₀ hRint_pos hRint_le hB0_sub k
  let δ : Fin 12 → ℝ := fun k => (hbr k).choose
  have hδ_pos : ∀ k : Fin 12, 0 < δ k := fun k => (hbr k).choose_spec.1
  let δ_min : ℝ := (Finset.univ : Finset (Fin 12)).inf' Finset.univ_nonempty δ
  have hδmin_pos : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hδ_pos k
  have hδmin_le : ∀ k : Fin 12, δ_min ≤ δ k := fun k => Finset.inf'_le δ (Finset.mem_univ k)
  let r_cut : ℝ :=
    (Finset.univ : Finset (Fin 6)).inf' Finset.univ_nonempty (fun j => -(W₀ j).re / 2)
  have hrcut_pos : 0 < r_cut :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => half_pos (neg_pos.mpr (hW₀ j).2)
  let r_loc : ℝ := min r_cut (min R_seg δ_min)
  have hrloc_pos : 0 < r_loc := lt_min hrcut_pos (lt_min hRseg_pos hδmin_pos)
  have hcut_sub : Metric.ball W₀ r_loc ⊆ invariantCutDomain4 := by
    intro W hW j hj
    have hj_re : 0 ≤ (W j).re := hj.2
    have hdist : dist (W j) (W₀ j) < -(W₀ j).re / 2 := by
      have h1 := (dist_le_pi_dist W W₀ j).trans_lt (Metric.mem_ball.mp hW)
      have h2 : r_loc ≤ -(W₀ j).re / 2 :=
        (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
      exact h1.trans_le h2
    have hre_diff : (W j).re - (W₀ j).re < -(W₀ j).re / 2 := by
      have h1 : (W j - W₀ j).re < -(W₀ j).re / 2 :=
        (Complex.re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hdist)
      simpa [Complex.sub_re] using h1
    linarith only [hj_re, hre_diff, (hW₀ j).2]
  let W_damp : ℝ → Fin 6 → ℂ := fun lam => invariantMap4 (coeReal 4 (p57_xDamp x₀ lam))
  let U_seg : Set (Fin 6 → ℂ) := ⋃ lam ∈ Set.Icc lam₀ 1, Metric.ball (W_damp lam) R_seg
  have hUseg_open : IsOpen U_seg := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have h1_mem : (1 : ℝ) ∈ Set.Icc lam₀ 1 := ⟨by linarith [hlam₀.2], le_rfl⟩
  have hW1_eq : W_damp 1 = W₀ := by
    dsimp only [W_damp]; rw [p57_xDamp_one, hx_inv]
  have hB0_sub_Useg : Metric.ball W₀ r_loc ⊆ U_seg := fun W hW =>
    Set.mem_iUnion₂.mpr ⟨1, h1_mem, by
      rw [hW1_eq]
      exact Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW⟩
  refine ⟨r_loc, hrloc_pos, hcut_sub, fun f hf => ?_⟩
  obtain ⟨G_loc, hG_diff, hG_eq⟩ := hVW_ext f hf
  refine ⟨G_loc, hG_diff.mono hB0_sub_Useg, fun W hW => ?_⟩
  have hW_pet : W ∈ invariantPermutedTube4 := hW.2
  rw [invariantPermutedTube4_eq_union_twelve_branches] at hW_pet
  rcases Set.mem_iUnion.mp hW_pet with ⟨k, hk⟩
  have hW_br : W ∈ Metric.ball (invariantMap4 (coeReal 4 x₀)) (δ k) ∩
      invariantExtendedTubeBranch4 k := by
    refine ⟨?_, hk⟩
    rw [hx_inv]
    exact Metric.ball_subset_ball
      (((min_le_right _ _).trans (min_le_right _ _)).trans (hδmin_le k)) hW.1
  let O : Set (Fin 6 → ℂ) := U_seg ∩ invariantPermutedTube4
  have hO_open : IsOpen O := hUseg_open.inter isOpen_invariantPermutedTube4
  let K : Set (Fin 6 → ℂ) := connectedComponentIn O (W_damp lam₀)
  have hW_K : W ∈ K := (hbr k).choose_spec.2 W hW_br
  have hB_K : Metric.ball (W_damp lam₀) R_int ⊆ K :=
    (convex_ball (W_damp lam₀) R_int).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hRint_pos) hB0_sub
  have hK_open : IsOpen K := by
    rw [isOpen_iff_forall_mem_open]
    intro V hV
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.isOpen_iff.mp hO_open V (connectedComponentIn_subset O _ hV)
    refine ⟨Metric.ball V ρ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos⟩
    have h1 := (convex_ball V ρ).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hρ_pos) hρ_sub
    rwa [← connectedComponentIn_eq hV] at h1
  have hK_sub_O : K ⊆ O := connectedComponentIn_subset O _
  exact holomorphicExtensionC_unique hK_open isPreconnected_connectedComponentIn
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hRint_pos) hB_K
    (hG_diff.mono (hK_sub_O.trans Set.inter_subset_left))
    (hf.mono (hK_sub_O.trans Set.inter_subset_right))
    hG_eq (fun _ _ => rfl) hW_K

private def p57_reProj (W : Fin 6 → ℂ) : Fin 6 → ℂ := fun k => ((W k).re : ℂ)

private lemma p57_continuous_reProj : Continuous p57_reProj :=
  continuous_pi fun k =>
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply k))

private lemma p57_reProj_eq_self {W : Fin 6 → ℂ} (hW : ∀ k : Fin 6, (W k).im = 0) :
    p57_reProj W = W := by
  ext k
  exact Complex.ext rfl (hW k).symm

private lemma p57_dist_reProj_le_of_im_zero {W W₀ : Fin 6 → ℂ}
    (hW₀ : ∀ k : Fin 6, (W₀ k).im = 0) :
    dist (p57_reProj W) W₀ ≤ dist W W₀ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  have hk0 : W₀ k = ((W₀ k).re : ℂ) := Complex.ext rfl (hW₀ k)
  have hdiff : p57_reProj W k - W₀ k = (((W k).re - (W₀ k).re : ℝ) : ℂ) := by
    dsimp [p57_reProj]
    conv_lhs => rhs; rw [hk0]
    simp
  have hle : dist (p57_reProj W k) (W₀ k) ≤ dist (W k) (W₀ k) := by
    rw [dist_eq_norm, dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : (-(W k - W₀ k)).re ≤ ‖-(W k - W₀ k)‖ := Complex.re_le_norm _
      rw [Complex.neg_re, Complex.sub_re, norm_neg] at h1
      linarith
    · have h1 : (W k - W₀ k).re ≤ ‖W k - W₀ k‖ := Complex.re_le_norm _
      rw [Complex.sub_re] at h1
      linarith
  exact hle.trans (dist_le_pi_dist W W₀ k)

private lemma p57_continuous_gramDet4_re :
    Continuous fun W : Fin 6 → ℂ => (gramDet4 W).re := by
  have hcG : ∀ a b : Fin 3, Continuous fun W : Fin 6 → ℂ => gramMatrixOfInv4 W a b :=
    fun a b => by
      rcases p57_fin3_cases a with rfl | rfl | rfl <;>
        rcases p57_fin3_cases b with rfl | rfl | rfl <;>
        simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact continuous_apply 0
      · exact (((continuous_apply 3).sub (continuous_apply 0)).sub
          (continuous_apply 1)).div_const 2
      · exact ((((continuous_apply 5).sub (continuous_apply 3)).sub
          (continuous_apply 4)).add (continuous_apply 1)).div_const 2
      · exact (((continuous_apply 3).sub (continuous_apply 0)).sub
          (continuous_apply 1)).div_const 2
      · exact continuous_apply 1
      · exact (((continuous_apply 4).sub (continuous_apply 1)).sub
          (continuous_apply 2)).div_const 2
      · exact ((((continuous_apply 5).sub (continuous_apply 3)).sub
          (continuous_apply 4)).add (continuous_apply 1)).div_const 2
      · exact (((continuous_apply 4).sub (continuous_apply 1)).sub
          (continuous_apply 2)).div_const 2
      · exact continuous_apply 2
  have hdet : Continuous gramDet4 := by
    have heq : gramDet4 = fun W =>
        gramMatrixOfInv4 W 0 0 *
          (gramMatrixOfInv4 W 1 1 * gramMatrixOfInv4 W 2 2 -
            gramMatrixOfInv4 W 1 2 * gramMatrixOfInv4 W 2 1) -
        gramMatrixOfInv4 W 0 1 *
          (gramMatrixOfInv4 W 1 0 * gramMatrixOfInv4 W 2 2 -
            gramMatrixOfInv4 W 1 2 * gramMatrixOfInv4 W 2 0) +
        gramMatrixOfInv4 W 0 2 *
          (gramMatrixOfInv4 W 1 0 * gramMatrixOfInv4 W 2 1 -
            gramMatrixOfInv4 W 1 1 * gramMatrixOfInv4 W 2 0) := by
      ext W
      change (gramMatrixOfInv4 W).det = _
      rw [Matrix.det_fin_three]
      ring
    rw [heq]
    exact (((hcG 0 0).mul (((hcG 1 1).mul (hcG 2 2)).sub ((hcG 1 2).mul (hcG 2 1)))).sub
      ((hcG 0 1).mul (((hcG 1 0).mul (hcG 2 2)).sub ((hcG 1 2).mul (hcG 2 0))))).add
      ((hcG 0 2).mul (((hcG 1 0).mul (hcG 2 1)).sub ((hcG 1 1).mul (hcG 2 0))))
  exact Complex.continuous_re.comp hdet

private def p57_U12_R_Prop (W : Fin 6 → ℂ) : Prop :=
  (∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0) ∧ 0 < (gramDet4 W).re

private lemma p57_symOppNeg4_five_U12 : p57_U12_R_Prop (symOppNeg4 5) := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases p57_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [symOppNeg4]
  · change 0 < ((gramMatrixOfInv4 (symOppNeg4 5)).det).re
    rw [Matrix.det_fin_three]
    simp [gramMatrixOfInv4, symOppNeg4]
    norm_num

private lemma p57_exists_gluing_ball
    {W₀ : Fin 6 → ℂ} (hW₀ : p57_U12_R_Prop W₀) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball W₀ r ⊆ invariantCutDomain4 ∧
      (∀ W ∈ Metric.ball W₀ r, p57_U12_R_Prop (p57_reProj W)) ∧
      ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
        ∃ G_loc : (Fin 6 → ℂ) → ℂ,
          DifferentiableOn ℂ G_loc (Metric.ball W₀ r) ∧
          Set.EqOn G_loc f (Metric.ball W₀ r ∩ invariantPermutedTube4) := by
  obtain ⟨r_loc, hr_pos, hcut, hext⟩ := p57_exists_local_ball_extension hW₀.1 hW₀.2
  have hdet_cont : Continuous (fun W : Fin 6 → ℂ => (gramDet4 (p57_reProj W)).re) := by
    simpa only [Function.comp_def] using p57_continuous_gramDet4_re.comp p57_continuous_reProj
  have hdet_open : IsOpen { W : Fin 6 → ℂ | 0 < (gramDet4 (p57_reProj W)).re } :=
    isOpen_lt continuous_const hdet_cont
  have hW0_det : W₀ ∈ { W : Fin 6 → ℂ | 0 < (gramDet4 (p57_reProj W)).re } := by
    change 0 < (gramDet4 (p57_reProj W₀)).re
    rw [p57_reProj_eq_self (fun k => (hW₀.1 k).1)]
    exact hW₀.2
  obtain ⟨r_det, hrdet_pos, hrdet_sub⟩ := Metric.isOpen_iff.mp hdet_open W₀ hW0_det
  let r : ℝ := min r_loc r_det
  refine ⟨r, lt_min hr_pos hrdet_pos,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hcut, fun W hW => ?_, fun f hf => ?_⟩
  · have hWr_ball : p57_reProj W ∈ Metric.ball W₀ r_loc :=
      (p57_dist_reProj_le_of_im_zero fun k => (hW₀.1 k).1).trans_lt
        ((Metric.mem_ball.mp hW).trans_le (min_le_left _ _))
    have hWr_cut : p57_reProj W ∈ invariantCutDomain4 := hcut hWr_ball
    constructor
    · intro k
      refine ⟨Complex.ofReal_im _, ?_⟩
      by_contra hge
      push Not at hge
      exact hWr_cut k ⟨Complex.ofReal_im _, hge⟩
    · exact hrdet_sub (Metric.ball_subset_ball (min_le_right _ _) hW)
  · obtain ⟨G_loc, hG_diff, hG_eq⟩ := hext f hf
    exact ⟨G_loc, hG_diff.mono (Metric.ball_subset_ball (min_le_left _ _)),
      hG_eq.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _)))⟩

private lemma p57_U12_mem_closure_pet {W₀ : Fin 6 → ℂ} (hW₀ : p57_U12_R_Prop W₀) :
    W₀ ∈ closure invariantPermutedTube4 := by
  obtain ⟨x₀, _, _, _, hx_inv⟩ := p57_realize_U12 hW₀.1 hW₀.2
  have hcl0 : W₀ ∈ closure (invariantExtendedTubeBranch4 0) := by
    rw [← hx_inv]
    exact Set.mem_iInter.mp (p57_realCfg_mem_iInter_closure_branch x₀) 0
  have hsub : invariantExtendedTubeBranch4 0 ⊆ invariantPermutedTube4 := by
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    exact Set.subset_iUnion _ 0
  exact closure_mono hsub hcl0

private lemma p57_U12_ball_inter_nonempty_pet {W₀ : Fin 6 → ℂ} (hW₀ : p57_U12_R_Prop W₀)
    {r : ℝ} (hr : 0 < r) :
    (invariantPermutedTube4 ∩ Metric.ball W₀ r).Nonempty := by
  rw [Set.inter_comm]
  exact mem_closure_iff_nhds.mp (p57_U12_mem_closure_pet hW₀) _
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

private lemma p57_U12_balls_inter_nonempty_pet {W₁ W₂ : Fin 6 → ℂ}
    (hW₁ : p57_U12_R_Prop W₁) (hW₂ : p57_U12_R_Prop W₂) {r₁ r₂ : ℝ}
    (hclosed : ∀ W ∈ Metric.ball W₁ r₁, p57_U12_R_Prop (p57_reProj W))
    (hne : (Metric.ball W₁ r₁ ∩ Metric.ball W₂ r₂).Nonempty) :
    ((Metric.ball W₁ r₁ ∩ Metric.ball W₂ r₂) ∩ invariantPermutedTube4).Nonempty := by
  rcases hne with ⟨W, hW1, hW2⟩
  let Wr : Fin 6 → ℂ := p57_reProj W
  have hWr1 : Wr ∈ Metric.ball W₁ r₁ :=
    (p57_dist_reProj_le_of_im_zero fun k => (hW₁.1 k).1).trans_lt (Metric.mem_ball.mp hW1)
  have hWr2 : Wr ∈ Metric.ball W₂ r₂ :=
    (p57_dist_reProj_le_of_im_zero fun k => (hW₂.1 k).1).trans_lt (Metric.mem_ball.mp hW2)
  have hcl : Wr ∈ closure invariantPermutedTube4 := p57_U12_mem_closure_pet (hclosed W hW1)
  exact mem_closure_iff_nhds.mp hcl _
    ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds ⟨hWr1, hWr2⟩)

private lemma p57_isConnected_union_iUnion_of_inter {α ι : Type*} [TopologicalSpace α]
    [Nonempty ι] {D : Set α} {A : ι → Set α} (hD : IsConnected D)
    (hA : ∀ i, IsPreconnected (A i)) (h_inter : ∀ i, (D ∩ A i).Nonempty) :
    IsConnected (D ∪ ⋃ i, A i) := by
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨d₀, Or.inl hd₀⟩, ?_⟩
  have h_eq : D ∪ ⋃ i, A i = ⋃ i, (D ∪ A i) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Set.mem_iUnion.mpr ⟨i₀, Or.inl hx⟩
      · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi | hi⟩
      · exact Or.inl hi
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  rw [h_eq]
  refine isPreconnected_iUnion ?_ fun i => hD.isPreconnected.union' (h_inter i) (hA i)
  exact ⟨d₀, Set.mem_iInter.mpr fun _ => Or.inl hd₀⟩

private lemma p57_totallySpacelike4_inv_im_zero_re_neg {x : Fin 4 → Fin 4 → ℝ}
    (hx : x ∈ totallySpacelike4) :
    ∀ k : Fin 6,
      (invariantMap4 (coeReal 4 x) k).im = 0 ∧ (invariantMap4 (coeReal 4 x) k).re < 0 := by
  have hsp : ∀ {i j : Fin 4}, i ≠ j →
      (complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j)).im = 0 ∧
      (complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j)).re < 0 := fun {i j} hij => by
    have hcoe : coeReal 4 x i - coeReal 4 x j =
        fun μ => ((x i μ - x j μ : ℝ) : ℂ) := by ext μ; simp [coeReal]
    have hsq : complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j) =
        ((minkowskiInner (x i - x j) (x i - x j) : ℝ) : ℂ) := by
      rw [hcoe, complexMinkowskiSq_coeReal]; rfl
    rw [hsq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hx i j hij⟩
  intro k
  rcases p57_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero]; exact hsp (by decide)
  · rw [invariantMap4_apply_one]; exact hsp (by decide)
  · rw [invariantMap4_apply_two]; exact hsp (by decide)
  · rw [invariantMap4_apply_three]; exact hsp (by decide)
  · rw [invariantMap4_apply_four]; exact hsp (by decide)
  · rw [invariantMap4_apply_five]; exact hsp (by decide)

private def p57_mkU12 (W : Fin 6 → ℂ) (h1 : ∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0)
    (h2 : 0 < (gramDet4 W).re) : { V : Fin 6 → ℂ // p57_U12_R_Prop V } :=
  ⟨W, h1, h2⟩

theorem exists_fourPoint_holomorphicExtension_all_totallySpacelike4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      realSpacelikeInv4 ⊆ Ω ∧
      (∀ x ∈ totallySpacelike4,
        coeReal 4 x ∈ invariantMap4 ⁻¹' Ω ∧
        invariantMap4 (coeReal 4 x) ∈ Ω) ∧
      ∀ x ∈ totallySpacelike4,
        coeReal 4 x ∉ permutedExtendedTube 4 →
          0 < (gramDet4 (invariantMap4 (coeReal 4 x))).re ∧
          invariantMap4 (coeReal 4 x) ∈
            (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \
              invariantPermutedTube4 := by
  let P := { W : Fin 6 → ℂ // p57_U12_R_Prop W }
  have h_loc := fun p : P => p57_exists_gluing_ball p.2
  let r : P → ℝ := fun p => (h_loc p).choose
  have hr_pos : ∀ p, 0 < r p := fun p => (h_loc p).choose_spec.1
  have hcut : ∀ p, Metric.ball p.1 (r p) ⊆ invariantCutDomain4 :=
    fun p => (h_loc p).choose_spec.2.1
  have hclosed : ∀ p, ∀ W ∈ Metric.ball p.1 (r p), p57_U12_R_Prop (p57_reProj W) :=
    fun p => (h_loc p).choose_spec.2.2.1
  have hext : ∀ p (f : (Fin 6 → ℂ) → ℂ), DifferentiableOn ℂ f invariantPermutedTube4 →
      ∃ G_loc : (Fin 6 → ℂ) → ℂ,
        DifferentiableOn ℂ G_loc (Metric.ball p.1 (r p)) ∧
        Set.EqOn G_loc f (Metric.ball p.1 (r p) ∩ invariantPermutedTube4) :=
    fun p => (h_loc p).choose_spec.2.2.2
  let B : P → Set (Fin 6 → ℂ) := fun p => Metric.ball p.1 (r p)
  let Ω : Set (Fin 6 → ℂ) := invariantPermutedTube4 ∪ ⋃ p : P, B p
  have hΩ_open : IsOpen Ω :=
    isOpen_invariantPermutedTube4.union (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have : Nonempty P := ⟨⟨symOppNeg4 5, p57_symOppNeg4_five_U12⟩⟩
  have hΩ_conn : IsConnected Ω :=
    p57_isConnected_union_iUnion_of_inter isConnected_invariantPermutedTube4
      (fun p => (convex_ball p.1 (r p)).isPreconnected)
      (fun p => p57_U12_ball_inter_nonempty_pet p.2 (hr_pos p))
  have hΩ_cut : Ω ⊆ invariantCutDomain4 :=
    Set.union_subset invariantPermutedTube4_subset_invariantCutDomain4 (Set.iUnion_subset hcut)
  have hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω := by
    refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
    let hg := fun p : P => hext p f hf
    let g : P → (Fin 6 → ℂ) → ℂ := fun p => (hg p).choose
    have hg_diff : ∀ p, DifferentiableOn ℂ (g p) (B p) := fun p => (hg p).choose_spec.1
    have hg_eq : ∀ p, Set.EqOn (g p) f (B p ∩ invariantPermutedTube4) :=
      fun p => (hg p).choose_spec.2
    have h_ov : ∀ p₁ p₂ : P, ∀ W ∈ B p₁ ∩ B p₂, g p₁ W = g p₂ W := by
      intro p₁ p₂ W hW
      let S : Set (Fin 6 → ℂ) := B p₁ ∩ B p₂
      have hS_open : IsOpen S := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hS_pre : IsPreconnected S :=
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      have hD_ne : (S ∩ invariantPermutedTube4).Nonempty :=
        p57_U12_balls_inter_nonempty_pet p₁.2 p₂.2 (hclosed p₁) ⟨W, hW⟩
      have h_sub1 : S ∩ invariantPermutedTube4 ⊆ B p₁ ∩ invariantPermutedTube4 :=
        fun _ hV => ⟨hV.1.1, hV.2⟩
      have h_sub2 : S ∩ invariantPermutedTube4 ⊆ B p₂ ∩ invariantPermutedTube4 :=
        fun _ hV => ⟨hV.1.2, hV.2⟩
      have h_eq1 : Set.EqOn (g p₁) f (S ∩ invariantPermutedTube4) := (hg_eq p₁).mono h_sub1
      have h_eq2 : Set.EqOn (g p₂) f (S ∩ invariantPermutedTube4) := (hg_eq p₂).mono h_sub2
      exact holomorphicExtensionC_unique hS_open hS_pre
        (hS_open.inter isOpen_invariantPermutedTube4) hD_ne Set.inter_subset_left
        ((hg_diff p₁).mono Set.inter_subset_left) ((hg_diff p₂).mono Set.inter_subset_right)
        h_eq1 h_eq2 hW
    classical
    let G : (Fin 6 → ℂ) → ℂ := fun W =>
      if W ∈ invariantPermutedTube4 then f W
      else if h : ∃ p : P, W ∈ B p then g h.choose W else 0
    refine ⟨G, fun W hW => ?_, fun W hW => by dsimp [G]; rw [ite_eq_left hW]⟩
    by_cases hW_pet : W ∈ invariantPermutedTube4
    · have hG_nhd : G =ᶠ[𝓝 W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hW_pet) fun V hV => by
          dsimp [G]; rw [ite_eq_left hV]
      have hf_at : DifferentiableAt ℂ f W :=
        hf.differentiableAt (isOpen_invariantPermutedTube4.mem_nhds hW_pet)
      exact (hf_at.congr_of_eventuallyEq hG_nhd).differentiableWithinAt
    · have hW_U : W ∈ ⋃ p : P, B p := hW.resolve_left hW_pet
      obtain ⟨p₀, hW_p0⟩ := Set.mem_iUnion.mp hW_U
      have hG_nhd : G =ᶠ[𝓝 W] g p₀ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hW_p0) fun V hV => by
          by_cases hV_pet : V ∈ invariantPermutedTube4
          · dsimp [G]; rw [ite_eq_left hV_pet]; exact (hg_eq p₀ ⟨hV, hV_pet⟩).symm
          · have hV_ex : ∃ p : P, V ∈ B p := ⟨p₀, hV⟩
            dsimp [G]; rw [ite_eq_right hV_pet, dite_eq_left hV_ex]
            exact h_ov hV_ex.choose p₀ V ⟨hV_ex.choose_spec, hV⟩
      have hg_at : DifferentiableAt ℂ (g p₀) W :=
        (hg_diff p₀).differentiableAt (Metric.isOpen_ball.mem_nhds hW_p0)
      exact (hg_at.congr_of_eventuallyEq hG_nhd).differentiableWithinAt
  have hΩ_an : IsAnalyticExtensionDomainC invariantPermutedTube4 Ω :=
    (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
      isOpen_invariantPermutedTube4).mpr hΩ_hol
  have hx_mem : ∀ x ∈ totallySpacelike4, invariantMap4 (coeReal 4 x) ∈ Ω := fun x hx => by
    by_cases hdet : 0 < (gramDet4 (invariantMap4 (coeReal 4 x))).re
    · obtain ⟨W, hW_eq⟩ : ∃ W : Fin 6 → ℂ, W = invariantMap4 (coeReal 4 x) := ⟨_, rfl⟩
      have hW1 := p57_totallySpacelike4_inv_im_zero_re_neg hx
      rw [← hW_eq] at hW1 hdet
      let p : P := p57_mkU12 W hW1 hdet
      refine Or.inr (Set.mem_iUnion.mpr ⟨p, ?_⟩)
      rw [← hW_eq]
      exact Metric.mem_ball_self (hr_pos p)
    · have hpet := p57_mem_permutedExtendedTube_of_gramDet_le_zero hx (not_lt.mp hdet)
      exact Or.inl ((mem_permutedExtendedTube_four_iff_invariantMap4 _).mp hpet)
  have hΩ_rs : realSpacelikeInv4 ⊆ Ω := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hx_mem x hx
  refine ⟨Ω, hΩ_hol, hΩ_an, hΩ_cut, hΩ_rs,
    fun x hx => ⟨hx_mem x hx, hx_mem x hx⟩,
    fun x hx hnot => totallySpacelike4_gramDet_classification.2.2 x hx hnot⟩

theorem exists_fourPoint_wightman_extension_all_totallySpacelike4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ invariantPermutedTube4 ⊆ Ω ∧ Ω ⊆ invariantCutDomain4 ∧
      realSpacelikeInv4 ⊆ Ω ∧
      (∀ x ∈ totallySpacelike4,
        coeReal 4 x ∈ invariantMap4 ⁻¹' Ω ∧
        coeReal 4 x ∈ closure (permutedExtendedTube 4)) ∧
      (∃ x₀ ∈ totallySpacelike4,
        coeReal 4 x₀ ∈ invariantMap4 ⁻¹' Ω ∧
        coeReal 4 x₀ ∈ closure (permutedExtendedTube 4) ∧
        coeReal 4 x₀ ∉ permutedExtendedTube 4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
          TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            AnalyticOnNhd ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4) := by
  obtain ⟨Ω, hΩ_hol, _, hΩ_cut, hΩ_rs, hx_mem, _⟩ :=
    exists_fourPoint_holomorphicExtension_all_totallySpacelike4
  obtain ⟨x₀, hx₀, _, _, hx_inv⟩ :=
    p57_realize_U12 p57_symOppNeg4_five_U12.1 p57_symOppNeg4_five_U12.2
  have hx0_not_pet : coeReal 4 x₀ ∉ permutedExtendedTube 4 := by
    rw [mem_permutedExtendedTube_four_iff_invariantMap4, hx_inv]
    exact (symOppNeg4_mem_common_boundary_of_four_le (by norm_num : (4 : ℝ) ≤ 5)).2
  have hx0_cl : coeReal 4 x₀ ∈ closure (permutedExtendedTube 4) :=
    p57_realCfg_mem_closure_permutedExtendedTube _ fun _ _ => Complex.ofReal_im _
  refine ⟨Ω, hΩ_hol.1, hΩ_hol.2.1, hΩ_hol.2.2.1, hΩ_cut, hΩ_rs,
    fun x hx => ⟨(hx_mem x hx).1,
      p57_realCfg_mem_closure_permutedExtendedTube _ fun _ _ => Complex.ofReal_im _⟩,
    ⟨x₀, hx₀, (hx_mem x₀ hx₀).1, hx0_cl, hx0_not_pet⟩, ?_⟩
  intro W η hη E h_cov h_tr hperm
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  obtain ⟨G, hG_diff, hG_eq⟩ := hΩ_hol.2.2.2 (wightmanInvExt4 W η E) hd.1.differentiableOn
  obtain ⟨F, hF_diff, hF_inv, hF_eq⟩ :=
    (wightman_fourPoint_invariant_extension_iff W hη E h_cov h_tr hperm hΩ_hol.1
      hΩ_hol.2.2.1 hΩ_cut).mp ⟨G, hG_diff, hG_eq⟩
  have hF_an : AnalyticOnNhd ℂ F (invariantMap4 ⁻¹' Ω) :=
    (differentiableOn_iff_analyticOnNhd_cfg
      (hΩ_hol.1.preimage continuous_invariantMap4)).mp hF_diff
  exact ⟨F, hF_diff, hF_an, hF_inv, hF_eq⟩

theorem phase5_7_totallySpacelike4_envelope_and_wightman_summary :
    ((∀ x ∈ totallySpacelike4,
        (gramDet4 (invariantMap4 (coeReal 4 x))).re ≤ 0 →
          coeReal 4 x ∈ permutedExtendedTube 4 ∧
            invariantMap4 (coeReal 4 x) ∈ invariantPermutedTube4) ∧
      (∀ W : Fin 6 → ℂ,
        (∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0) →
        0 < (gramDet4 W).re →
          W ∈ realSpacelikeInv4) ∧
      (∀ x ∈ totallySpacelike4,
        coeReal 4 x ∉ permutedExtendedTube 4 →
          0 < (gramDet4 (invariantMap4 (coeReal 4 x))).re ∧
          invariantMap4 (coeReal 4 x) ∈
            (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \
              invariantPermutedTube4)) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      realSpacelikeInv4 ⊆ Ω ∧
      (∀ x ∈ totallySpacelike4,
        coeReal 4 x ∈ invariantMap4 ⁻¹' Ω ∧
        invariantMap4 (coeReal 4 x) ∈ Ω) ∧
      ∀ x ∈ totallySpacelike4,
        coeReal 4 x ∉ permutedExtendedTube 4 →
          0 < (gramDet4 (invariantMap4 (coeReal 4 x))).re ∧
          invariantMap4 (coeReal 4 x) ∈
            (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \
              invariantPermutedTube4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ invariantPermutedTube4 ⊆ Ω ∧ Ω ⊆ invariantCutDomain4 ∧
      realSpacelikeInv4 ⊆ Ω ∧
      (∀ x ∈ totallySpacelike4,
        coeReal 4 x ∈ invariantMap4 ⁻¹' Ω ∧
        coeReal 4 x ∈ closure (permutedExtendedTube 4)) ∧
      (∃ x₀ ∈ totallySpacelike4,
        coeReal 4 x₀ ∈ invariantMap4 ⁻¹' Ω ∧
        coeReal 4 x₀ ∈ closure (permutedExtendedTube 4) ∧
        coeReal 4 x₀ ∉ permutedExtendedTube 4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
          TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            AnalyticOnNhd ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4)) ∧
    (∀ {m : ℕ} {D Ω₁ Ω₂ : Set (Fin m → ℂ)},
      IsHolomorphicExtensionDomainC D Ω₁ → IsHolomorphicExtensionDomainC Ω₁ Ω₂ →
      IsHolomorphicExtensionDomainC D Ω₂) :=
  ⟨totallySpacelike4_gramDet_classification,
   exists_fourPoint_holomorphicExtension_all_totallySpacelike4,
   exists_fourPoint_wightman_extension_all_totallySpacelike4,
   fun h₁ h₂ => isHolomorphicExtensionDomainC_trans h₁ h₂⟩

end
end QFT
