import QFT.Envelope.FourPoint.PatchC
import QFT.Envelope.FourPoint.PatchD.Soundness

open scoped Topology BigOperators
open Geometry
namespace QFT
noncomputable section

private lemma m9_arc_bounds_pos {a b t s lo hi : ℝ} (htsq : t ^ 2 + s ^ 2 = 1)
    (ht0 : (1 / 2 : ℝ) ≤ t) (hs0 : a ≤ s) (hs1 : s ≤ b) (_hlo0 : 0 ≤ lo) (_hhi0 : 0 ≤ hi)
    (hlo_a : lo ^ 2 + a ^ 2 ≤ 1) (hlo_b : lo ^ 2 + b ^ 2 ≤ 1)
    (hhi_sq : (1 ≤ hi ^ 2 ∧ a ≤ 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ 1 ≤ hi ^ 2 + a ^ 2) ∨ (b ≤ 0 ∧
      1 ≤ hi ^ 2 + b ^ 2)) :
    lo ≤ t ∧ t ≤ hi := by
  have hs_le : s ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    by_cases hsgn : s ≤ 0
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  have hlo_t : lo ^ 2 ≤ t ^ 2 := by
    rcases le_max_iff.mp hs_le with ha | hb <;> linarith
  have hlo_le : lo ≤ t := by nlinarith
  have hhi_le : t ≤ hi := by
    rcases hhi_sq with ⟨_h1, _, _⟩ | ⟨_ha0, _ha1⟩ | ⟨_hb0, _hb1⟩
    · have : t ^ 2 ≤ hi ^ 2 := by nlinarith
      nlinarith
    · have : a ^ 2 ≤ s ^ 2 := by nlinarith
      have : t ^ 2 ≤ hi ^ 2 := by linarith
      nlinarith
    · have : b ^ 2 ≤ s ^ 2 := by nlinarith
      have : t ^ 2 ≤ hi ^ 2 := by linarith
      nlinarith
  exact ⟨hlo_le, hhi_le⟩
set_option maxHeartbeats 800000 in
private lemma m9_disc_left (u : ℂ) (hx0 : 0 ≤ u.re) (hx1 : u.re ≤ (1 / 2 : ℝ))
    (hy_lo : (-1 : ℝ) ≤ u.im) (hy_hi : u.im ≤ 1)
    (hnorm_le : u.re ^ 2 + u.im ^ 2 ≤ 1) (_hsec : u.im ^ 2 ≤ 3 * u.re ^ 2) :
    ∃ c : M9CertZ, M9CertOK c m9_ph0_Z m9_eps_ph0_Z m9_ph0_Z m9_eps_ph0_Z false ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hy0 : u.im ≤ (0 : ℝ)
  · by_cases hy1 : u.im ≤ (-1 / 2 : ℝ)
    · by_cases hx : u.re ≤ (1 / 4 : ℝ)
      · by_cases hy : u.im ≤ (-3 / 4 : ℝ)
        · exfalso; nlinarith
        · have hy' : (-3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          exfalso; nlinarith
      · have hx' : (1 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (-3 / 4 : ℝ)
        · by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-7 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (-7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-7 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (-7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD2, m9_discD2_ok, by
                dsimp only [m9_discD2, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (-3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-5 / 8 : ℝ)
            · exact ⟨m9_discD3, m9_discD3_ok, by
                dsimp only [m9_discD3, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD5, m9_discD5_ok, by
                dsimp only [m9_discD5, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-5 / 8 : ℝ)
            · exact ⟨m9_discD4, m9_discD4_ok, by
                dsimp only [m9_discD4, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD6, m9_discD6_ok, by
                dsimp only [m9_discD6, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · have hy1' : (-1 / 2 : ℝ) ≤ u.im := le_of_not_ge hy1
      by_cases hx : u.re ≤ (1 / 4 : ℝ)
      · by_cases hy : u.im ≤ (-1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (1 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
          · have hx' : (1 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exact ⟨m9_discD7, m9_discD7_ok, by
                dsimp only [m9_discD7, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD8, m9_discD8_ok, by
                dsimp only [m9_discD8, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (-1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          exact ⟨m9_discD0, m9_discD0_ok, by
            dsimp only [m9_discD0, zqValR]; norm_num;
            refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · have hx' : (1 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (-1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exact ⟨m9_discD9, m9_discD9_ok, by
                dsimp only [m9_discD9, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD11, m9_discD11_ok, by
                dsimp only [m9_discD11, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exact ⟨m9_discD10, m9_discD10_ok, by
                dsimp only [m9_discD10, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD12, m9_discD12_ok, by
                dsimp only [m9_discD12, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (-1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-1 / 8 : ℝ)
            · exact ⟨m9_discD13, m9_discD13_ok, by
                dsimp only [m9_discD13, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD15, m9_discD15_ok, by
                dsimp only [m9_discD15, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-1 / 8 : ℝ)
            · exact ⟨m9_discD14, m9_discD14_ok, by
                dsimp only [m9_discD14, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD16, m9_discD16_ok, by
                dsimp only [m9_discD16, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · have hy0' : (0 : ℝ) ≤ u.im := le_of_not_ge hy0
    by_cases hy2 : u.im ≤ (1 / 2 : ℝ)
    · by_cases hx : u.re ≤ (1 / 4 : ℝ)
      · by_cases hy : u.im ≤ (1 / 4 : ℝ)
        · exact ⟨m9_discD1, m9_discD1_ok, by
            dsimp only [m9_discD1, zqValR]; norm_num;
            refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (1 / 8 : ℝ)
          · by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
          · have hx' : (1 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · exact ⟨m9_discD21, m9_discD21_ok, by
                dsimp only [m9_discD21, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD22, m9_discD22_ok, by
                dsimp only [m9_discD22, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · have hx' : (1 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (1 / 8 : ℝ)
            · exact ⟨m9_discD17, m9_discD17_ok, by
                dsimp only [m9_discD17, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD19, m9_discD19_ok, by
                dsimp only [m9_discD19, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (1 / 8 : ℝ)
            · exact ⟨m9_discD18, m9_discD18_ok, by
                dsimp only [m9_discD18, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD20, m9_discD20_ok, by
                dsimp only [m9_discD20, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · exact ⟨m9_discD23, m9_discD23_ok, by
                dsimp only [m9_discD23, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD25, m9_discD25_ok, by
                dsimp only [m9_discD25, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · exact ⟨m9_discD24, m9_discD24_ok, by
                dsimp only [m9_discD24, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD26, m9_discD26_ok, by
                dsimp only [m9_discD26, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · have hy2' : (1 / 2 : ℝ) ≤ u.im := le_of_not_ge hy2
      by_cases hx : u.re ≤ (1 / 4 : ℝ)
      · by_cases hy : u.im ≤ (3 / 4 : ℝ)
        · exfalso; nlinarith
        · have hy' : (3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          exfalso; nlinarith
      · have hx' : (1 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (3 / 4 : ℝ)
        · by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (5 / 8 : ℝ)
            · exact ⟨m9_discD27, m9_discD27_ok, by
                dsimp only [m9_discD27, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD29, m9_discD29_ok, by
                dsimp only [m9_discD29, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (5 / 8 : ℝ)
            · exact ⟨m9_discD28, m9_discD28_ok, by
                dsimp only [m9_discD28, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD30, m9_discD30_ok, by
                dsimp only [m9_discD30, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (3 / 8 : ℝ)
          · by_cases hy : u.im ≤ (7 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
          · have hx' : (3 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (7 / 8 : ℝ)
            · exact ⟨m9_discD31, m9_discD31_ok, by
                dsimp only [m9_discD31, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith

set_option maxHeartbeats 2400000 in
private lemma m9_disc_right (u : ℂ) (hx0 : (1 / 2 : ℝ) ≤ u.re) (hx1 : u.re ≤ 1)
    (hy_lo : (-1 : ℝ) ≤ u.im) (hy_hi : u.im ≤ 1)
    (hnorm_le : u.re ^ 2 + u.im ^ 2 ≤ 1) (_hsec : u.im ^ 2 ≤ 3 * u.re ^ 2) :
    ∃ c : M9CertZ, M9CertOK c m9_ph0_Z m9_eps_ph0_Z m9_ph0_Z m9_eps_ph0_Z false ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hy0 : u.im ≤ (0 : ℝ)
  · by_cases hy1 : u.im ≤ (-1 / 2 : ℝ)
    · by_cases hx : u.re ≤ (3 / 4 : ℝ)
      · by_cases hy : u.im ≤ (-3 / 4 : ℝ)
        · by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-7 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (-7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (9 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-13 / 16 : ℝ)
                · exact ⟨m9_discD55, m9_discD55_ok, by
                    dsimp only [m9_discD55, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD57, m9_discD57_ok, by
                    dsimp only [m9_discD57, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (9 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-13 / 16 : ℝ)
                · exact ⟨m9_discD56, m9_discD56_ok, by
                    dsimp only [m9_discD56, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD58, m9_discD58_ok, by
                    dsimp only [m9_discD58, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-7 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (-7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (11 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-13 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD59, m9_discD59_ok, by
                    dsimp only [m9_discD59, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (11 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-13 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
        · have hy' : (-3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-5 / 8 : ℝ)
            · exact ⟨m9_discD32, m9_discD32_ok, by
                dsimp only [m9_discD32, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (9 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-9 / 16 : ℝ)
                · exact ⟨m9_discD64, m9_discD64_ok, by
                    dsimp only [m9_discD64, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD66, m9_discD66_ok, by
                    dsimp only [m9_discD66, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (9 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-9 / 16 : ℝ)
                · exact ⟨m9_discD65, m9_discD65_ok, by
                    dsimp only [m9_discD65, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD67, m9_discD67_ok, by
                    dsimp only [m9_discD67, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-5 / 8 : ℝ)
            · by_cases hx : u.re ≤ (11 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-11 / 16 : ℝ)
                · exact ⟨m9_discD60, m9_discD60_ok, by
                    dsimp only [m9_discD60, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD62, m9_discD62_ok, by
                    dsimp only [m9_discD62, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (11 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-11 / 16 : ℝ)
                · exact ⟨m9_discD61, m9_discD61_ok, by
                    dsimp only [m9_discD61, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD63, m9_discD63_ok, by
                    dsimp only [m9_discD63, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (11 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-9 / 16 : ℝ)
                · exact ⟨m9_discD68, m9_discD68_ok, by
                    dsimp only [m9_discD68, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD70, m9_discD70_ok, by
                    dsimp only [m9_discD70, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (11 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-9 / 16 : ℝ)
                · exact ⟨m9_discD69, m9_discD69_ok, by
                    dsimp only [m9_discD69, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD71, m9_discD71_ok, by
                    dsimp only [m9_discD71, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · have hx' : (3 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (-3 / 4 : ℝ)
        · exfalso; nlinarith
        · have hy' : (-3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (7 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-5 / 8 : ℝ)
            · by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-11 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (-11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD72, m9_discD72_ok, by
                    dsimp only [m9_discD72, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-11 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (-11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
            · have hy' : (-5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-9 / 16 : ℝ)
                · exact ⟨m9_discD73, m9_discD73_ok, by
                    dsimp only [m9_discD73, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD75, m9_discD75_ok, by
                    dsimp only [m9_discD75, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-9 / 16 : ℝ)
                · exact ⟨m9_discD74, m9_discD74_ok, by
                    dsimp only [m9_discD74, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD76, m9_discD76_ok, by
                    dsimp only [m9_discD76, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (7 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-5 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (-5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
    · have hy1' : (-1 / 2 : ℝ) ≤ u.im := le_of_not_ge hy1
      by_cases hx : u.re ≤ (3 / 4 : ℝ)
      · by_cases hy : u.im ≤ (-1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exact ⟨m9_discD33, m9_discD33_ok, by
                dsimp only [m9_discD33, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD35, m9_discD35_ok, by
                dsimp only [m9_discD35, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exact ⟨m9_discD34, m9_discD34_ok, by
                dsimp only [m9_discD34, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD36, m9_discD36_ok, by
                dsimp only [m9_discD36, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (-1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-1 / 8 : ℝ)
            · exact ⟨m9_discD39, m9_discD39_ok, by
                dsimp only [m9_discD39, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD41, m9_discD41_ok, by
                dsimp only [m9_discD41, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-1 / 8 : ℝ)
            · exact ⟨m9_discD40, m9_discD40_ok, by
                dsimp only [m9_discD40, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD42, m9_discD42_ok, by
                dsimp only [m9_discD42, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · have hx' : (3 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (-1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (7 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · exact ⟨m9_discD37, m9_discD37_ok, by
                dsimp only [m9_discD37, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD38, m9_discD38_ok, by
                dsimp only [m9_discD38, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (7 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-3 / 8 : ℝ)
            · by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-7 / 16 : ℝ)
                · exact ⟨m9_discD77, m9_discD77_ok, by
                    dsimp only [m9_discD77, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-7 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD78, m9_discD78_ok, by
                    dsimp only [m9_discD78, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-7 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (-7 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
            · have hy' : (-3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-5 / 16 : ℝ)
                · exact ⟨m9_discD79, m9_discD79_ok, by
                    dsimp only [m9_discD79, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-5 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD81, m9_discD81_ok, by
                    dsimp only [m9_discD81, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-5 / 16 : ℝ)
                · exact ⟨m9_discD80, m9_discD80_ok, by
                    dsimp only [m9_discD80, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-5 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD82, m9_discD82_ok, by
                    dsimp only [m9_discD82, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (-1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (7 / 8 : ℝ)
          · by_cases hy : u.im ≤ (-1 / 8 : ℝ)
            · exact ⟨m9_discD43, m9_discD43_ok, by
                dsimp only [m9_discD43, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD44, m9_discD44_ok, by
                dsimp only [m9_discD44, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (7 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (-1 / 8 : ℝ)
            · by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-3 / 16 : ℝ)
                · exact ⟨m9_discD83, m9_discD83_ok, by
                    dsimp only [m9_discD83, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-3 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD85, m9_discD85_ok, by
                    dsimp only [m9_discD85, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-3 / 16 : ℝ)
                · exact ⟨m9_discD84, m9_discD84_ok, by
                    dsimp only [m9_discD84, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-3 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD86, m9_discD86_ok, by
                    dsimp only [m9_discD86, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (-1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (-1 / 16 : ℝ)
                · exact ⟨m9_discD87, m9_discD87_ok, by
                    dsimp only [m9_discD87, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-1 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD89, m9_discD89_ok, by
                    dsimp only [m9_discD89, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (-1 / 16 : ℝ)
                · exact ⟨m9_discD88, m9_discD88_ok, by
                    dsimp only [m9_discD88, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (-1 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD90, m9_discD90_ok, by
                    dsimp only [m9_discD90, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · have hy0' : (0 : ℝ) ≤ u.im := le_of_not_ge hy0
    by_cases hy2 : u.im ≤ (1 / 2 : ℝ)
    · by_cases hx : u.re ≤ (3 / 4 : ℝ)
      · by_cases hy : u.im ≤ (1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (1 / 8 : ℝ)
            · exact ⟨m9_discD45, m9_discD45_ok, by
                dsimp only [m9_discD45, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD47, m9_discD47_ok, by
                dsimp only [m9_discD47, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (1 / 8 : ℝ)
            · exact ⟨m9_discD46, m9_discD46_ok, by
                dsimp only [m9_discD46, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD48, m9_discD48_ok, by
                dsimp only [m9_discD48, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · exact ⟨m9_discD49, m9_discD49_ok, by
                dsimp only [m9_discD49, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD51, m9_discD51_ok, by
                dsimp only [m9_discD51, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · exact ⟨m9_discD50, m9_discD50_ok, by
                dsimp only [m9_discD50, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD52, m9_discD52_ok, by
                dsimp only [m9_discD52, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · have hx' : (3 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (1 / 4 : ℝ)
        · by_cases hx : u.re ≤ (7 / 8 : ℝ)
          · by_cases hy : u.im ≤ (1 / 8 : ℝ)
            · by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (1 / 16 : ℝ)
                · exact ⟨m9_discD91, m9_discD91_ok, by
                    dsimp only [m9_discD91, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (1 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD93, m9_discD93_ok, by
                    dsimp only [m9_discD93, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (1 / 16 : ℝ)
                · exact ⟨m9_discD92, m9_discD92_ok, by
                    dsimp only [m9_discD92, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (1 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD94, m9_discD94_ok, by
                    dsimp only [m9_discD94, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (3 / 16 : ℝ)
                · exact ⟨m9_discD99, m9_discD99_ok, by
                    dsimp only [m9_discD99, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (3 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD101, m9_discD101_ok, by
                    dsimp only [m9_discD101, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (3 / 16 : ℝ)
                · exact ⟨m9_discD100, m9_discD100_ok, by
                    dsimp only [m9_discD100, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (3 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD102, m9_discD102_ok, by
                    dsimp only [m9_discD102, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (7 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (1 / 8 : ℝ)
            · by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (1 / 16 : ℝ)
                · exact ⟨m9_discD95, m9_discD95_ok, by
                    dsimp only [m9_discD95, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (1 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD97, m9_discD97_ok, by
                    dsimp only [m9_discD97, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (1 / 16 : ℝ)
                · exact ⟨m9_discD96, m9_discD96_ok, by
                    dsimp only [m9_discD96, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (1 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD98, m9_discD98_ok, by
                    dsimp only [m9_discD98, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (1 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (3 / 16 : ℝ)
                · exact ⟨m9_discD103, m9_discD103_ok, by
                    dsimp only [m9_discD103, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (3 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD105, m9_discD105_ok, by
                    dsimp only [m9_discD105, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (3 / 16 : ℝ)
                · exact ⟨m9_discD104, m9_discD104_ok, by
                    dsimp only [m9_discD104, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (3 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  by_cases hx : u.re ≤ (31 / 32 : ℝ)
                  · by_cases hy : u.im ≤ (7 / 32 : ℝ)
                    · exact ⟨m9_discD137, m9_discD137_ok, by
                        dsimp only [m9_discD137, zqValR]; norm_num;
                        refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                    · have hy' : (7 / 32 : ℝ) ≤ u.im := le_of_not_ge hy
                      exact ⟨m9_discD139, m9_discD139_ok, by
                        dsimp only [m9_discD139, zqValR]; norm_num;
                        refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                  · have hx' : (31 / 32 : ℝ) ≤ u.re := le_of_not_ge hx
                    by_cases hy : u.im ≤ (7 / 32 : ℝ)
                    · exact ⟨m9_discD138, m9_discD138_ok, by
                        dsimp only [m9_discD138, zqValR]; norm_num;
                        refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                    · have hy' : (7 / 32 : ℝ) ≤ u.im := le_of_not_ge hy
                      exact ⟨m9_discD140, m9_discD140_ok, by
                        dsimp only [m9_discD140, zqValR]; norm_num;
                        refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (1 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (7 / 8 : ℝ)
          · by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (5 / 16 : ℝ)
                · exact ⟨m9_discD106, m9_discD106_ok, by
                    dsimp only [m9_discD106, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (5 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD108, m9_discD108_ok, by
                    dsimp only [m9_discD108, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (5 / 16 : ℝ)
                · exact ⟨m9_discD107, m9_discD107_ok, by
                    dsimp only [m9_discD107, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (5 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD109, m9_discD109_ok, by
                    dsimp only [m9_discD109, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (7 / 16 : ℝ)
                · exact ⟨m9_discD113, m9_discD113_ok, by
                    dsimp only [m9_discD113, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (7 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD115, m9_discD115_ok, by
                    dsimp only [m9_discD115, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (7 / 16 : ℝ)
                · exact ⟨m9_discD114, m9_discD114_ok, by
                    dsimp only [m9_discD114, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (7 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD116, m9_discD116_ok, by
                    dsimp only [m9_discD116, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (7 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (3 / 8 : ℝ)
            · by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (5 / 16 : ℝ)
                · exact ⟨m9_discD110, m9_discD110_ok, by
                    dsimp only [m9_discD110, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (5 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD111, m9_discD111_ok, by
                    dsimp only [m9_discD111, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (5 / 16 : ℝ)
                · by_cases hx : u.re ≤ (31 / 32 : ℝ)
                  · by_cases hy : u.im ≤ (9 / 32 : ℝ)
                    · exact ⟨m9_discD141, m9_discD141_ok, by
                        dsimp only [m9_discD141, zqValR]; norm_num;
                        refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                    · have hy' : (9 / 32 : ℝ) ≤ u.im := le_of_not_ge hy
                      exact ⟨m9_discD142, m9_discD142_ok, by
                        dsimp only [m9_discD142, zqValR]; norm_num;
                        refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                  · have hx' : (31 / 32 : ℝ) ≤ u.re := le_of_not_ge hx
                    by_cases hy : u.im ≤ (9 / 32 : ℝ)
                    · exfalso; nlinarith
                    · have hy' : (9 / 32 : ℝ) ≤ u.im := le_of_not_ge hy
                      exfalso; nlinarith
                · have hy' : (5 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD112, m9_discD112_ok, by
                    dsimp only [m9_discD112, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (3 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (15 / 16 : ℝ)
              · by_cases hy : u.im ≤ (7 / 16 : ℝ)
                · exact ⟨m9_discD117, m9_discD117_ok, by
                    dsimp only [m9_discD117, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (7 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD118, m9_discD118_ok, by
                    dsimp only [m9_discD118, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (15 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (7 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (7 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
    · have hy2' : (1 / 2 : ℝ) ≤ u.im := le_of_not_ge hy2
      by_cases hx : u.re ≤ (3 / 4 : ℝ)
      · by_cases hy : u.im ≤ (3 / 4 : ℝ)
        · by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (5 / 8 : ℝ)
            · exact ⟨m9_discD53, m9_discD53_ok, by
                dsimp only [m9_discD53, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exact ⟨m9_discD54, m9_discD54_ok, by
                dsimp only [m9_discD54, zqValR]; norm_num;
                refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (5 / 8 : ℝ)
            · by_cases hx : u.re ≤ (11 / 16 : ℝ)
              · by_cases hy : u.im ≤ (9 / 16 : ℝ)
                · exact ⟨m9_discD119, m9_discD119_ok, by
                    dsimp only [m9_discD119, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD121, m9_discD121_ok, by
                    dsimp only [m9_discD121, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (11 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (9 / 16 : ℝ)
                · exact ⟨m9_discD120, m9_discD120_ok, by
                    dsimp only [m9_discD120, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD122, m9_discD122_ok, by
                    dsimp only [m9_discD122, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (11 / 16 : ℝ)
              · by_cases hy : u.im ≤ (11 / 16 : ℝ)
                · exact ⟨m9_discD123, m9_discD123_ok, by
                    dsimp only [m9_discD123, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD125, m9_discD125_ok, by
                    dsimp only [m9_discD125, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (11 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (11 / 16 : ℝ)
                · exact ⟨m9_discD124, m9_discD124_ok, by
                    dsimp only [m9_discD124, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD126, m9_discD126_ok, by
                    dsimp only [m9_discD126, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · have hy' : (3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          by_cases hx : u.re ≤ (5 / 8 : ℝ)
          · by_cases hy : u.im ≤ (7 / 8 : ℝ)
            · by_cases hx : u.re ≤ (9 / 16 : ℝ)
              · by_cases hy : u.im ≤ (13 / 16 : ℝ)
                · exact ⟨m9_discD132, m9_discD132_ok, by
                    dsimp only [m9_discD132, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD134, m9_discD134_ok, by
                    dsimp only [m9_discD134, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (9 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (13 / 16 : ℝ)
                · exact ⟨m9_discD133, m9_discD133_ok, by
                    dsimp only [m9_discD133, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD135, m9_discD135_ok, by
                    dsimp only [m9_discD135, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
          · have hx' : (5 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (7 / 8 : ℝ)
            · by_cases hx : u.re ≤ (11 / 16 : ℝ)
              · by_cases hy : u.im ≤ (13 / 16 : ℝ)
                · exact ⟨m9_discD136, m9_discD136_ok, by
                    dsimp only [m9_discD136, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
              · have hx' : (11 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (13 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (13 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
            · have hy' : (7 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
      · have hx' : (3 / 4 : ℝ) ≤ u.re := le_of_not_ge hx
        by_cases hy : u.im ≤ (3 / 4 : ℝ)
        · by_cases hx : u.re ≤ (7 / 8 : ℝ)
          · by_cases hy : u.im ≤ (5 / 8 : ℝ)
            · by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (9 / 16 : ℝ)
                · exact ⟨m9_discD127, m9_discD127_ok, by
                    dsimp only [m9_discD127, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD129, m9_discD129_ok, by
                    dsimp only [m9_discD129, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (9 / 16 : ℝ)
                · exact ⟨m9_discD128, m9_discD128_ok, by
                    dsimp only [m9_discD128, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (9 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exact ⟨m9_discD130, m9_discD130_ok, by
                    dsimp only [m9_discD130, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · have hy' : (5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              by_cases hx : u.re ≤ (13 / 16 : ℝ)
              · by_cases hy : u.im ≤ (11 / 16 : ℝ)
                · exact ⟨m9_discD131, m9_discD131_ok, by
                    dsimp only [m9_discD131, zqValR]; norm_num;
                    refine ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
                · have hy' : (11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
              · have hx' : (13 / 16 : ℝ) ≤ u.re := le_of_not_ge hx
                by_cases hy : u.im ≤ (11 / 16 : ℝ)
                · exfalso; nlinarith
                · have hy' : (11 / 16 : ℝ) ≤ u.im := le_of_not_ge hy
                  exfalso; nlinarith
          · have hx' : (7 / 8 : ℝ) ≤ u.re := le_of_not_ge hx
            by_cases hy : u.im ≤ (5 / 8 : ℝ)
            · exfalso; nlinarith
            · have hy' : (5 / 8 : ℝ) ≤ u.im := le_of_not_ge hy
              exfalso; nlinarith
        · have hy' : (3 / 4 : ℝ) ≤ u.im := le_of_not_ge hy
          exfalso; nlinarith

private lemma m9_disc_sector_covered (u : ℂ) (hu : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hx0 : 0 ≤ u.re) (hsec : u.im ^ 2 ≤ 3 * u.re ^ 2) :
    ∃ c : M9CertZ, M9CertOK c m9_ph0_Z m9_eps_ph0_Z m9_ph0_Z m9_eps_ph0_Z false ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  have hnorm_le : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have h := Metric.mem_closedBall.mp hu
    rw [dist_zero_right] at h
    have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    linarith
  have hx_le : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
  have hy_lo : (-1 : ℝ) ≤ u.im := by nlinarith [sq_nonneg u.re]
  have hy_hi : u.im ≤ 1 := by nlinarith [sq_nonneg u.re]
  by_cases hx : u.re ≤ (1 / 2 : ℝ)
  · exact m9_disc_left u hx0 hx hy_lo hy_hi hnorm_le hsec
  · exact m9_disc_right u (le_of_not_ge hx) hx_le hy_lo hy_hi hnorm_le hsec

set_option maxHeartbeats 800000 in
private lemma m9_arc_seg0_covered (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (hR : (1 / 2 : ℝ) ≤ u.re) :
    ∃ c : M9CertZ, M9CertOK c m9_ph0_Z m9_eps_ph0_Z m9_ph1_Z m9_eps_ph1_Z true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  have hy_lo : -(8661 / 10000 : ℝ) ≤ u.im := by nlinarith
  have hy_hi : u.im ≤ (8661 / 10000 : ℝ) := by nlinarith
  by_cases hs : u.im ≤ (-217 / 2000 : ℝ)
  · by_cases hs : u.im ≤ (-623 / 1000 : ℝ)
    · by_cases hs : u.im ≤ (-1409 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (-13 / 16 : ℝ)
        · exact ⟨m9_arcS0_0, m9_arcS0_0_ok, by
            have harc := m9_arc_bounds_pos (a := (-8661 / 10000 : ℝ)) (b := (-13 / 16 : ℝ)) (t :=
              u.re) (s := u.im) (lo := (4997 / 10000 : ℝ)) (hi :=
                (5831 / 10000 :
                  ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                    norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
            dsimp only [m9_arcS0_0, zqValR] at harc ⊢; norm_num at harc ⊢
            refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-1517 / 2000 : ℝ)
          · exact ⟨m9_arcS0_1, m9_arcS0_1_ok, by
              have harc := m9_arc_bounds_pos (a := (-13 / 16 : ℝ)) (b := (-1517 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1457 / 2500 : ℝ)) (hi :=
                  (3259 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_1, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-1517 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_2, m9_arcS0_2_ok, by
              have harc := m9_arc_bounds_pos (a := (-1517 / 2000 : ℝ)) (b :=
                (-1409 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1303 / 2000 : ℝ)) (hi :=
                  (7099 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_2, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-1409 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-13 / 20 : ℝ)
        · by_cases hs : u.im ≤ (-271 / 400 : ℝ)
          · exact ⟨m9_arcS0_3, m9_arcS0_3_ok, by
              have harc := m9_arc_bounds_pos (a := (-1409 / 2000 : ℝ)) (b :=
                (-271 / 400 : ℝ)) (t := u.re) (s := u.im) (lo := (887 / 1250 : ℝ)) (hi :=
                  (7357 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_3, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-271 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_4, m9_arcS0_4_ok, by
              have harc := m9_arc_bounds_pos (a := (-271 / 400 : ℝ)) (b := (-13 / 20 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3677 / 5000 : ℝ)) (hi :=
                  (7601 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_4, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-13 / 20 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-1273 / 2000 : ℝ)
          · exact ⟨m9_arcS0_5, m9_arcS0_5_ok, by
              have harc := m9_arc_bounds_pos (a := (-13 / 20 : ℝ)) (b := (-1273 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3799 / 5000 : ℝ)) (hi :=
                  (3857 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_5, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-1273 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_6, m9_arcS0_6_ok, by
              have harc := m9_arc_bounds_pos (a := (-1273 / 2000 : ℝ)) (b :=
                (-623 / 1000 : ℝ)) (t := u.re) (s := u.im) (lo := (7711 / 10000 : ℝ)) (hi :=
                  (489 / 625 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_6, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (-623 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-867 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (-271 / 500 : ℝ)
        · by_cases hs : u.im ≤ (-149 / 250 : ℝ)
          · exact ⟨m9_arcS0_7, m9_arcS0_7_ok, by
              have harc := m9_arc_bounds_pos (a := (-623 / 1000 : ℝ)) (b :=
                (-149 / 250 : ℝ)) (t := u.re) (s := u.im) (lo := (7821 / 10000 : ℝ)) (hi :=
                  (8031 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_7, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-149 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_8, m9_arcS0_8_ok, by
              have harc := m9_arc_bounds_pos (a := (-149 / 250 : ℝ)) (b := (-271 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2007 / 2500 : ℝ)) (hi :=
                  (1681 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_8, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-271 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-61 / 125 : ℝ)
          · exact ⟨m9_arcS0_9, m9_arcS0_9_ok, by
              have harc := m9_arc_bounds_pos (a := (-271 / 500 : ℝ)) (b := (-61 / 125 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4201 / 5000 : ℝ)) (hi :=
                  (873 / 1000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_9, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-61 / 125 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_10, m9_arcS0_10_ok, by
              have harc := m9_arc_bounds_pos (a := (-61 / 125 : ℝ)) (b := (-867 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8727 / 10000 : ℝ)) (hi :=
                  (9013 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_10, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-867 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-651 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (-759 / 2000 : ℝ)
          · exact ⟨m9_arcS0_11, m9_arcS0_11_ok, by
              have harc := m9_arc_bounds_pos (a := (-867 / 2000 : ℝ)) (b :=
                (-759 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (901 / 1000 : ℝ)) (hi :=
                  (9253 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_11, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-759 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_12, m9_arcS0_12_ok, by
              have harc := m9_arc_bounds_pos (a := (-759 / 2000 : ℝ)) (b :=
                (-651 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (37 / 40 : ℝ)) (hi :=
                  (9457 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_12, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-651 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-217 / 1000 : ℝ)
          · exact ⟨m9_arcS0_13, m9_arcS0_13_ok, by
              have harc := m9_arc_bounds_pos (a := (-651 / 2000 : ℝ)) (b :=
                (-217 / 1000 : ℝ)) (t := u.re) (s := u.im) (lo := (4727 / 5000 : ℝ)) (hi :=
                  (9763 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_13, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-217 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_14, m9_arcS0_14_ok, by
              have harc := m9_arc_bounds_pos (a := (-217 / 1000 : ℝ)) (b :=
                (-217 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (122 / 125 : ℝ)) (hi :=
                  (4971 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_14, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
  · have hs' : (-217 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (433 / 1000 : ℝ)
    · by_cases hs : u.im ≤ (27 / 250 : ℝ)
      · by_cases hs : u.im ≤ (0 / 1 : ℝ)
        · exact ⟨m9_arcS0_15, m9_arcS0_15_ok, by
            have harc := m9_arc_bounds_pos (a := (-217 / 2000 : ℝ)) (b := (0 / 1 : ℝ)) (t :=
              u.re) (s := u.im) (lo := (9939 / 10000 : ℝ)) (hi :=
                (1 / 1 :
                  ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                    norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
            dsimp only [m9_arcS0_15, zqValR] at harc ⊢; norm_num at harc ⊢
            refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (0 / 1 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (27 / 500 : ℝ)
          · exact ⟨m9_arcS0_16, m9_arcS0_16_ok, by
              have harc := m9_arc_bounds_pos (a := (0 / 1 : ℝ)) (b := (27 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (624 / 625 : ℝ)) (hi :=
                  (1 / 1 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
              dsimp only [m9_arcS0_16, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (27 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_17, m9_arcS0_17_ok, by
              have harc := m9_arc_bounds_pos (a := (27 / 500 : ℝ)) (b := (27 / 250 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (497 / 500 : ℝ)) (hi :=
                  (9987 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_17, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (27 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (649 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (433 / 2000 : ℝ)
          · exact ⟨m9_arcS0_18, m9_arcS0_18_ok, by
              have harc := m9_arc_bounds_pos (a := (27 / 250 : ℝ)) (b := (433 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9761 / 10000 : ℝ)) (hi :=
                  (9943 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_18, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (433 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_19, m9_arcS0_19_ok, by
              have harc := m9_arc_bounds_pos (a := (433 / 2000 : ℝ)) (b := (649 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9457 / 10000 : ℝ)) (hi :=
                  (2441 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_19, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (649 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (757 / 2000 : ℝ)
          · exact ⟨m9_arcS0_20, m9_arcS0_20_ok, by
              have harc := m9_arc_bounds_pos (a := (649 / 2000 : ℝ)) (b := (757 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1851 / 2000 : ℝ)) (hi :=
                  (473 / 500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_20, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (757 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_21, m9_arcS0_21_ok, by
              have harc := m9_arc_bounds_pos (a := (757 / 2000 : ℝ)) (b := (433 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2253 / 2500 : ℝ)) (hi :=
                  (4629 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_21, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (433 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (1299 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (541 / 1000 : ℝ)
        · by_cases hs : u.im ≤ (487 / 1000 : ℝ)
          · exact ⟨m9_arcS0_22, m9_arcS0_22_ok, by
              have harc := m9_arc_bounds_pos (a := (433 / 1000 : ℝ)) (b := (487 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8733 / 10000 : ℝ)) (hi :=
                  (1803 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_22, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (487 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_23, m9_arcS0_23_ok, by
              have harc := m9_arc_bounds_pos (a := (487 / 1000 : ℝ)) (b := (541 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8409 / 10000 : ℝ)) (hi :=
                  (546 / 625 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_23, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (541 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (119 / 200 : ℝ)
          · exact ⟨m9_arcS0_24, m9_arcS0_24_ok, by
              have harc := m9_arc_bounds_pos (a := (541 / 1000 : ℝ)) (b := (119 / 200 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2009 / 2500 : ℝ)) (hi :=
                  (2103 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_24, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (119 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_25, m9_arcS0_25_ok, by
              have harc := m9_arc_bounds_pos (a := (119 / 200 : ℝ)) (b := (1299 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3801 / 5000 : ℝ)) (hi :=
                  (8039 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_25, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (1299 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (303 / 400 : ℝ)
        · by_cases hs : u.im ≤ (1407 / 2000 : ℝ)
          · exact ⟨m9_arcS0_26, m9_arcS0_26_ok, by
              have harc := m9_arc_bounds_pos (a := (1299 / 2000 : ℝ)) (b :=
                (1407 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1421 / 2000 : ℝ)) (hi :=
                  (1521 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_26, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1407 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_27, m9_arcS0_27_ok, by
              have harc := m9_arc_bounds_pos (a := (1407 / 2000 : ℝ)) (b := (303 / 400 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (6527 / 10000 : ℝ)) (hi :=
                  (1777 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_27, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (303 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (1623 / 2000 : ℝ)
          · exact ⟨m9_arcS0_28, m9_arcS0_28_ok, by
              have harc := m9_arc_bounds_pos (a := (303 / 400 : ℝ)) (b := (1623 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2921 / 5000 : ℝ)) (hi :=
                  (653 / 1000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_28, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1623 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS0_29, m9_arcS0_29_ok, by
              have harc := m9_arc_bounds_pos (a := (1623 / 2000 : ℝ)) (b :=
                (8661 / 10000 : ℝ)) (t := u.re) (s := u.im) (lo := (4997 / 10000 : ℝ)) (hi :=
                  (1169 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS0_29, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩

set_option maxHeartbeats 800000 in
private lemma m9_arc_seg1_covered (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (hR : (1 / 2 : ℝ) ≤ u.re) :
    ∃ c : M9CertZ, M9CertOK c m9_ph1_Z m9_eps_ph1_Z m9_ph2_Z m9_eps_ph2_Z true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  have hy_lo : -(8661 / 10000 : ℝ) ≤ u.im := by nlinarith
  have hy_hi : u.im ≤ (8661 / 10000 : ℝ) := by nlinarith
  by_cases hs : u.im ≤ (0 / 1 : ℝ)
  · by_cases hs : u.im ≤ (-103 / 200 : ℝ)
    · by_cases hs : u.im ≤ (-1409 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (-13 / 16 : ℝ)
        · exact ⟨m9_arcS1_0, m9_arcS1_0_ok, by
            have harc := m9_arc_bounds_pos (a := (-8661 / 10000 : ℝ)) (b := (-13 / 16 : ℝ)) (t :=
              u.re) (s := u.im) (lo := (4997 / 10000 : ℝ)) (hi :=
                (5831 / 10000 :
                  ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                    norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
            dsimp only [m9_arcS1_0, zqValR] at harc ⊢; norm_num at harc ⊢
            refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-1517 / 2000 : ℝ)
          · exact ⟨m9_arcS1_1, m9_arcS1_1_ok, by
              have harc := m9_arc_bounds_pos (a := (-13 / 16 : ℝ)) (b := (-1517 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1457 / 2500 : ℝ)) (hi :=
                  (3259 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_1, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-1517 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_2, m9_arcS1_2_ok, by
              have harc := m9_arc_bounds_pos (a := (-1517 / 2000 : ℝ)) (b :=
                (-1409 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1303 / 2000 : ℝ)) (hi :=
                  (7099 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_2, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-1409 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-149 / 250 : ℝ)
        · by_cases hs : u.im ≤ (-13 / 20 : ℝ)
          · exact ⟨m9_arcS1_3, m9_arcS1_3_ok, by
              have harc := m9_arc_bounds_pos (a := (-1409 / 2000 : ℝ)) (b := (-13 / 20 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (887 / 1250 : ℝ)) (hi :=
                  (7601 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_3, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-13 / 20 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_4, m9_arcS1_4_ok, by
              have harc := m9_arc_bounds_pos (a := (-13 / 20 : ℝ)) (b := (-149 / 250 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3799 / 5000 : ℝ)) (hi :=
                  (8031 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_4, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-149 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-271 / 500 : ℝ)
          · exact ⟨m9_arcS1_5, m9_arcS1_5_ok, by
              have harc := m9_arc_bounds_pos (a := (-149 / 250 : ℝ)) (b := (-271 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2007 / 2500 : ℝ)) (hi :=
                  (1681 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_5, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-271 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_6, m9_arcS1_6_ok, by
              have harc := m9_arc_bounds_pos (a := (-271 / 500 : ℝ)) (b := (-103 / 200 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4201 / 5000 : ℝ)) (hi :=
                  (8573 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_6, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (-103 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-759 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (-61 / 125 : ℝ)
        · exact ⟨m9_arcS1_7, m9_arcS1_7_ok, by
            have harc := m9_arc_bounds_pos (a := (-103 / 200 : ℝ)) (b := (-61 / 125 : ℝ)) (t :=
              u.re) (s := u.im) (lo := (857 / 1000 : ℝ)) (hi :=
                (873 / 1000 :
                  ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                    norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
            dsimp only [m9_arcS1_7, zqValR] at harc ⊢; norm_num at harc ⊢
            refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-61 / 125 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-867 / 2000 : ℝ)
          · exact ⟨m9_arcS1_8, m9_arcS1_8_ok, by
              have harc := m9_arc_bounds_pos (a := (-61 / 125 : ℝ)) (b := (-867 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8727 / 10000 : ℝ)) (hi :=
                  (9013 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_8, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-867 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_9, m9_arcS1_9_ok, by
              have harc := m9_arc_bounds_pos (a := (-867 / 2000 : ℝ)) (b :=
                (-759 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (901 / 1000 : ℝ)) (hi :=
                  (9253 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_9, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-759 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-217 / 1000 : ℝ)
        · by_cases hs : u.im ≤ (-651 / 2000 : ℝ)
          · exact ⟨m9_arcS1_10, m9_arcS1_10_ok, by
              have harc := m9_arc_bounds_pos (a := (-759 / 2000 : ℝ)) (b :=
                (-651 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (37 / 40 : ℝ)) (hi :=
                  (9457 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_10, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-651 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_11, m9_arcS1_11_ok, by
              have harc := m9_arc_bounds_pos (a := (-651 / 2000 : ℝ)) (b :=
                (-217 / 1000 : ℝ)) (t := u.re) (s := u.im) (lo := (4727 / 5000 : ℝ)) (hi :=
                  (9763 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_11, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-217 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-217 / 2000 : ℝ)
          · exact ⟨m9_arcS1_12, m9_arcS1_12_ok, by
              have harc := m9_arc_bounds_pos (a := (-217 / 1000 : ℝ)) (b :=
                (-217 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (122 / 125 : ℝ)) (hi :=
                  (4971 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_12, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-217 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_13, m9_arcS1_13_ok, by
              have harc := m9_arc_bounds_pos (a := (-217 / 2000 : ℝ)) (b := (0 / 1 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9939 / 10000 : ℝ)) (hi :=
                  (1 / 1 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
              dsimp only [m9_arcS1_13, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
  · have hs' : (0 / 1 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (433 / 1000 : ℝ)
    · by_cases hs : u.im ≤ (433 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (27 / 250 : ℝ)
        · exact ⟨m9_arcS1_14, m9_arcS1_14_ok, by
            have harc := m9_arc_bounds_pos (a := (0 / 1 : ℝ)) (b := (27 / 250 : ℝ)) (t :=
              u.re) (s := u.im) (lo := (497 / 500 : ℝ)) (hi :=
                (1 / 1 :
                  ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                    norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
            dsimp only [m9_arcS1_14, zqValR] at harc ⊢; norm_num at harc ⊢
            refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (27 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (81 / 500 : ℝ)
          · exact ⟨m9_arcS1_15, m9_arcS1_15_ok, by
              have harc := m9_arc_bounds_pos (a := (27 / 250 : ℝ)) (b := (81 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4933 / 5000 : ℝ)) (hi :=
                  (9943 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_15, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (81 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_16, m9_arcS1_16_ok, by
              have harc := m9_arc_bounds_pos (a := (81 / 500 : ℝ)) (b := (433 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9761 / 10000 : ℝ)) (hi :=
                  (9869 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_16, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (433 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (649 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (541 / 2000 : ℝ)
          · exact ⟨m9_arcS1_17, m9_arcS1_17_ok, by
              have harc := m9_arc_bounds_pos (a := (433 / 2000 : ℝ)) (b := (541 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4813 / 5000 : ℝ)) (hi :=
                  (2441 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_17, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (541 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_18, m9_arcS1_18_ok, by
              have harc := m9_arc_bounds_pos (a := (541 / 2000 : ℝ)) (b := (649 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9457 / 10000 : ℝ)) (hi :=
                  (9629 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_18, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (649 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (757 / 2000 : ℝ)
          · exact ⟨m9_arcS1_19, m9_arcS1_19_ok, by
              have harc := m9_arc_bounds_pos (a := (649 / 2000 : ℝ)) (b := (757 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1851 / 2000 : ℝ)) (hi :=
                  (473 / 500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_19, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (757 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_20, m9_arcS1_20_ok, by
              have harc := m9_arc_bounds_pos (a := (757 / 2000 : ℝ)) (b := (433 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2253 / 2500 : ℝ)) (hi :=
                  (4629 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_20, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (433 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (1299 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (541 / 1000 : ℝ)
        · by_cases hs : u.im ≤ (487 / 1000 : ℝ)
          · exact ⟨m9_arcS1_21, m9_arcS1_21_ok, by
              have harc := m9_arc_bounds_pos (a := (433 / 1000 : ℝ)) (b := (487 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8733 / 10000 : ℝ)) (hi :=
                  (1803 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_21, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (487 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_22, m9_arcS1_22_ok, by
              have harc := m9_arc_bounds_pos (a := (487 / 1000 : ℝ)) (b := (541 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8409 / 10000 : ℝ)) (hi :=
                  (546 / 625 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_22, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (541 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (119 / 200 : ℝ)
          · exact ⟨m9_arcS1_23, m9_arcS1_23_ok, by
              have harc := m9_arc_bounds_pos (a := (541 / 1000 : ℝ)) (b := (119 / 200 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2009 / 2500 : ℝ)) (hi :=
                  (2103 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_23, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (119 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_24, m9_arcS1_24_ok, by
              have harc := m9_arc_bounds_pos (a := (119 / 200 : ℝ)) (b := (1299 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3801 / 5000 : ℝ)) (hi :=
                  (8039 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_24, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (1299 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (303 / 400 : ℝ)
        · by_cases hs : u.im ≤ (1407 / 2000 : ℝ)
          · exact ⟨m9_arcS1_25, m9_arcS1_25_ok, by
              have harc := m9_arc_bounds_pos (a := (1299 / 2000 : ℝ)) (b :=
                (1407 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1421 / 2000 : ℝ)) (hi :=
                  (1521 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_25, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1407 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_26, m9_arcS1_26_ok, by
              have harc := m9_arc_bounds_pos (a := (1407 / 2000 : ℝ)) (b := (303 / 400 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (6527 / 10000 : ℝ)) (hi :=
                  (1777 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_26, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (303 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (1623 / 2000 : ℝ)
          · exact ⟨m9_arcS1_27, m9_arcS1_27_ok, by
              have harc := m9_arc_bounds_pos (a := (303 / 400 : ℝ)) (b := (1623 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2921 / 5000 : ℝ)) (hi :=
                  (653 / 1000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_27, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1623 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS1_28, m9_arcS1_28_ok, by
              have harc := m9_arc_bounds_pos (a := (1623 / 2000 : ℝ)) (b :=
                (8661 / 10000 : ℝ)) (t := u.re) (s := u.im) (lo := (4997 / 10000 : ℝ)) (hi :=
                  (1169 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS1_28, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩

set_option maxHeartbeats 800000 in
private lemma m9_arc_seg2_a (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (hR : (1 / 2 : ℝ) ≤ u.re) (hy_lo : -(8661 / 10000 : ℝ) ≤ u.im) (hy_mid : u.im ≤ (-163 / 1000 :
      ℝ)) :
    ∃ c : M9CertZ, M9CertOK c m9_ph2_Z m9_eps_ph2_Z m9_ph3_Z m9_eps_ph3_Z true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (-867 / 2000 : ℝ)
  · by_cases hs : u.im ≤ (-1409 / 2000 : ℝ)
    · by_cases hs : u.im ≤ (-13 / 16 : ℝ)
      · by_cases hs : u.im ≤ (-853 / 1000 : ℝ)
        · exact ⟨m9_arcS2_0, m9_arcS2_0_ok, by
            have harc := m9_arc_bounds_pos (a := (-8661 / 10000 : ℝ)) (b :=
              (-853 / 1000 : ℝ)) (t := u.re) (s := u.im) (lo := (4997 / 10000 : ℝ)) (hi :=
                (5221 / 10000 :
                  ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                    norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
            dsimp only [m9_arcS2_0, zqValR] at harc ⊢; norm_num at harc ⊢
            refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-853 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-1679 / 2000 : ℝ)
          · exact ⟨m9_arcS2_1, m9_arcS2_1_ok, by
              have harc := m9_arc_bounds_pos (a := (-853 / 1000 : ℝ)) (b :=
                (-1679 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (2609 / 5000 : ℝ)) (hi :=
                  (1087 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_1, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-1679 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_2, m9_arcS2_2_ok, by
              have harc := m9_arc_bounds_pos (a := (-1679 / 2000 : ℝ)) (b := (-13 / 16 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (679 / 1250 : ℝ)) (hi :=
                  (5831 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_2, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-13 / 16 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-1517 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (-1571 / 2000 : ℝ)
          · exact ⟨m9_arcS2_3, m9_arcS2_3_ok, by
              have harc := m9_arc_bounds_pos (a := (-13 / 16 : ℝ)) (b := (-1571 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1457 / 2500 : ℝ)) (hi :=
                  (619 / 1000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_3, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-1571 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_4, m9_arcS2_4_ok, by
              have harc := m9_arc_bounds_pos (a := (-1571 / 2000 : ℝ)) (b :=
                (-1517 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (6187 / 10000 : ℝ)) (hi :=
                  (3259 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_4, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-1517 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-1463 / 2000 : ℝ)
          · exact ⟨m9_arcS2_5, m9_arcS2_5_ok, by
              have harc := m9_arc_bounds_pos (a := (-1517 / 2000 : ℝ)) (b :=
                (-1463 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1303 / 2000 : ℝ)) (hi :=
                  (341 / 500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_5, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-1463 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_6, m9_arcS2_6_ok, by
              have harc := m9_arc_bounds_pos (a := (-1463 / 2000 : ℝ)) (b :=
                (-1409 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (6817 / 10000 : ℝ)) (hi :=
                  (7099 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_6, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (-1409 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-271 / 500 : ℝ)
      · by_cases hs : u.im ≤ (-13 / 20 : ℝ)
        · by_cases hs : u.im ≤ (-271 / 400 : ℝ)
          · exact ⟨m9_arcS2_7, m9_arcS2_7_ok, by
              have harc := m9_arc_bounds_pos (a := (-1409 / 2000 : ℝ)) (b :=
                (-271 / 400 : ℝ)) (t := u.re) (s := u.im) (lo := (887 / 1250 : ℝ)) (hi :=
                  (7357 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_7, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-271 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_8, m9_arcS2_8_ok, by
              have harc := m9_arc_bounds_pos (a := (-271 / 400 : ℝ)) (b := (-13 / 20 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3677 / 5000 : ℝ)) (hi :=
                  (7601 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_8, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-13 / 20 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-149 / 250 : ℝ)
          · exact ⟨m9_arcS2_9, m9_arcS2_9_ok, by
              have harc := m9_arc_bounds_pos (a := (-13 / 20 : ℝ)) (b := (-149 / 250 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3799 / 5000 : ℝ)) (hi :=
                  (8031 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_9, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-149 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_10, m9_arcS2_10_ok, by
              have harc := m9_arc_bounds_pos (a := (-149 / 250 : ℝ)) (b := (-271 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2007 / 2500 : ℝ)) (hi :=
                  (1681 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_10, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-271 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-61 / 125 : ℝ)
        · by_cases hs : u.im ≤ (-103 / 200 : ℝ)
          · exact ⟨m9_arcS2_11, m9_arcS2_11_ok, by
              have harc := m9_arc_bounds_pos (a := (-271 / 500 : ℝ)) (b := (-103 / 200 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4201 / 5000 : ℝ)) (hi :=
                  (8573 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_11, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-103 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_12, m9_arcS2_12_ok, by
              have harc := m9_arc_bounds_pos (a := (-103 / 200 : ℝ)) (b := (-61 / 125 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (857 / 1000 : ℝ)) (hi :=
                  (873 / 1000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_12, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-61 / 125 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-461 / 1000 : ℝ)
          · exact ⟨m9_arcS2_13, m9_arcS2_13_ok, by
              have harc := m9_arc_bounds_pos (a := (-61 / 125 : ℝ)) (b := (-461 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8727 / 10000 : ℝ)) (hi :=
                  (2219 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_13, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-461 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_14, m9_arcS2_14_ok, by
              have harc := m9_arc_bounds_pos (a := (-461 / 1000 : ℝ)) (b :=
                (-867 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (8873 / 10000 : ℝ)) (hi :=
                  (9013 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_14, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
  · have hs' : (-867 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (-597 / 2000 : ℝ)
    · by_cases hs : u.im ≤ (-141 / 400 : ℝ)
      · by_cases hs : u.im ≤ (-759 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (-813 / 2000 : ℝ)
          · exact ⟨m9_arcS2_15, m9_arcS2_15_ok, by
              have harc := m9_arc_bounds_pos (a := (-867 / 2000 : ℝ)) (b :=
                (-813 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (901 / 1000 : ℝ)) (hi :=
                  (4569 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_15, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-813 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_16, m9_arcS2_16_ok, by
              have harc := m9_arc_bounds_pos (a := (-813 / 2000 : ℝ)) (b :=
                (-759 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1827 / 2000 : ℝ)) (hi :=
                  (9253 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_16, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-759 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-183 / 500 : ℝ)
          · exact ⟨m9_arcS2_17, m9_arcS2_17_ok, by
              have harc := m9_arc_bounds_pos (a := (-759 / 2000 : ℝ)) (b :=
                (-183 / 500 : ℝ)) (t := u.re) (s := u.im) (lo := (37 / 40 : ℝ)) (hi :=
                  (2327 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_17, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-183 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_18, m9_arcS2_18_ok, by
              have harc := m9_arc_bounds_pos (a := (-183 / 500 : ℝ)) (b := (-141 / 400 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1861 / 2000 : ℝ)) (hi :=
                  (117 / 125 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_18, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-141 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-39 / 125 : ℝ)
        · by_cases hs : u.im ≤ (-651 / 2000 : ℝ)
          · exact ⟨m9_arcS2_19, m9_arcS2_19_ok, by
              have harc := m9_arc_bounds_pos (a := (-141 / 400 : ℝ)) (b :=
                (-651 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (9357 / 10000 : ℝ)) (hi :=
                  (9457 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_19, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-651 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_20, m9_arcS2_20_ok, by
              have harc := m9_arc_bounds_pos (a := (-651 / 2000 : ℝ)) (b := (-39 / 125 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4727 / 5000 : ℝ)) (hi :=
                  (4751 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_20, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-39 / 125 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-611 / 2000 : ℝ)
          · exact ⟨m9_arcS2_21, m9_arcS2_21_ok, by
              have harc := m9_arc_bounds_pos (a := (-39 / 125 : ℝ)) (b := (-611 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9499 / 10000 : ℝ)) (hi :=
                  (9523 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_21, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-611 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_22, m9_arcS2_22_ok, by
              have harc := m9_arc_bounds_pos (a := (-611 / 2000 : ℝ)) (b :=
                (-597 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (119 / 125 : ℝ)) (hi :=
                  (4773 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_22, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (-597 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-119 / 500 : ℝ)
      · by_cases hs : u.im ≤ (-543 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (-57 / 200 : ℝ)
          · exact ⟨m9_arcS2_23, m9_arcS2_23_ok, by
              have harc := m9_arc_bounds_pos (a := (-597 / 2000 : ℝ)) (b := (-57 / 200 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9543 / 10000 : ℝ)) (hi :=
                  (9587 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_23, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-57 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_24, m9_arcS2_24_ok, by
              have harc := m9_arc_bounds_pos (a := (-57 / 200 : ℝ)) (b := (-543 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (599 / 625 : ℝ)) (hi :=
                  (4813 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_24, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-543 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-489 / 2000 : ℝ)
          · exact ⟨m9_arcS2_25, m9_arcS2_25_ok, by
              have harc := m9_arc_bounds_pos (a := (-543 / 2000 : ℝ)) (b :=
                (-489 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (9623 / 10000 : ℝ)) (hi :=
                  (4849 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_25, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-489 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_26, m9_arcS2_26_ok, by
              have harc := m9_arc_bounds_pos (a := (-489 / 2000 : ℝ)) (b :=
                (-119 / 500 : ℝ)) (t := u.re) (s := u.im) (lo := (1939 / 2000 : ℝ)) (hi :=
                  (4857 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_26, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-119 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (-217 / 1000 : ℝ)
        · by_cases hs : u.im ≤ (-231 / 1000 : ℝ)
          · exact ⟨m9_arcS2_27, m9_arcS2_27_ok, by
              have harc := m9_arc_bounds_pos (a := (-119 / 500 : ℝ)) (b :=
                (-231 / 1000 : ℝ)) (t := u.re) (s := u.im) (lo := (9711 / 10000 : ℝ)) (hi :=
                  (9731 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_27, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-231 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_28, m9_arcS2_28_ok, by
              have harc := m9_arc_bounds_pos (a := (-231 / 1000 : ℝ)) (b :=
                (-217 / 1000 : ℝ)) (t := u.re) (s := u.im) (lo := (608 / 625 : ℝ)) (hi :=
                  (9763 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_28, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-217 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (-19 / 100 : ℝ)
          · exact ⟨m9_arcS2_29, m9_arcS2_29_ok, by
              have harc := m9_arc_bounds_pos (a := (-217 / 1000 : ℝ)) (b := (-19 / 100 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (122 / 125 : ℝ)) (hi :=
                  (9819 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_29, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-19 / 100 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_30, m9_arcS2_30_ok, by
              have harc := m9_arc_bounds_pos (a := (-19 / 100 : ℝ)) (b := (-163 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1227 / 1250 : ℝ)) (hi :=
                  (2467 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_30, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩

set_option maxHeartbeats 800000 in
private lemma m9_arc_seg2_b (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (hR : (1 / 2 : ℝ) ≤ u.re) (hy_mid : (-163 / 1000 : ℝ) ≤ u.im) (hy_hi : u.im ≤ (8661 / 10000 :
      ℝ)) :
    ∃ c : M9CertZ, M9CertOK c m9_ph2_Z m9_eps_ph2_Z m9_ph3_Z m9_eps_ph3_Z true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (23 / 50 : ℝ)
  · by_cases hs : u.im ≤ (487 / 2000 : ℝ)
    · by_cases hs : u.im ≤ (27 / 500 : ℝ)
      · by_cases hs : u.im ≤ (-109 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (-217 / 2000 : ℝ)
          · exact ⟨m9_arcS2_31, m9_arcS2_31_ok, by
              have harc := m9_arc_bounds_pos (a := (-163 / 1000 : ℝ)) (b :=
                (-217 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1973 / 2000 : ℝ)) (hi :=
                  (4971 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_31, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (-217 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_32, m9_arcS2_32_ok, by
              have harc := m9_arc_bounds_pos (a := (-217 / 2000 : ℝ)) (b :=
                (-109 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (9939 / 10000 : ℝ)) (hi :=
                  (9987 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_32, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (-109 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (0 / 1 : ℝ)
          · exact ⟨m9_arcS2_33, m9_arcS2_33_ok, by
              have harc := m9_arc_bounds_pos (a := (-109 / 2000 : ℝ)) (b := (0 / 1 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (624 / 625 : ℝ)) (hi :=
                  (1 / 1 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
              dsimp only [m9_arcS2_33, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (0 / 1 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_34, m9_arcS2_34_ok, by
              have harc := m9_arc_bounds_pos (a := (0 / 1 : ℝ)) (b := (27 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (624 / 625 : ℝ)) (hi :=
                  (1 / 1 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
              dsimp only [m9_arcS2_34, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (27 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (81 / 500 : ℝ)
        · by_cases hs : u.im ≤ (27 / 250 : ℝ)
          · exact ⟨m9_arcS2_35, m9_arcS2_35_ok, by
              have harc := m9_arc_bounds_pos (a := (27 / 500 : ℝ)) (b := (27 / 250 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (497 / 500 : ℝ)) (hi :=
                  (9987 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_35, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (27 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_36, m9_arcS2_36_ok, by
              have harc := m9_arc_bounds_pos (a := (27 / 250 : ℝ)) (b := (81 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4933 / 5000 : ℝ)) (hi :=
                  (9943 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_36, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (81 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (433 / 2000 : ℝ)
          · exact ⟨m9_arcS2_37, m9_arcS2_37_ok, by
              have harc := m9_arc_bounds_pos (a := (81 / 500 : ℝ)) (b := (433 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9761 / 10000 : ℝ)) (hi :=
                  (9869 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_37, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (433 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_38, m9_arcS2_38_ok, by
              have harc := m9_arc_bounds_pos (a := (433 / 2000 : ℝ)) (b := (487 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4849 / 5000 : ℝ)) (hi :=
                  (2441 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_38, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (487 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (703 / 2000 : ℝ)
      · by_cases hs : u.im ≤ (119 / 400 : ℝ)
        · by_cases hs : u.im ≤ (541 / 2000 : ℝ)
          · exact ⟨m9_arcS2_39, m9_arcS2_39_ok, by
              have harc := m9_arc_bounds_pos (a := (487 / 2000 : ℝ)) (b := (541 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4813 / 5000 : ℝ)) (hi :=
                  (9701 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_39, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (541 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_40, m9_arcS2_40_ok, by
              have harc := m9_arc_bounds_pos (a := (541 / 2000 : ℝ)) (b := (119 / 400 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4773 / 5000 : ℝ)) (hi :=
                  (9629 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_40, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (119 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (649 / 2000 : ℝ)
          · exact ⟨m9_arcS2_41, m9_arcS2_41_ok, by
              have harc := m9_arc_bounds_pos (a := (119 / 400 : ℝ)) (b := (649 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9457 / 10000 : ℝ)) (hi :=
                  (9549 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_41, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (649 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_42, m9_arcS2_42_ok, by
              have harc := m9_arc_bounds_pos (a := (649 / 2000 : ℝ)) (b := (703 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (117 / 125 : ℝ)) (hi :=
                  (473 / 500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_42, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (703 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (811 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (757 / 2000 : ℝ)
          · exact ⟨m9_arcS2_43, m9_arcS2_43_ok, by
              have harc := m9_arc_bounds_pos (a := (703 / 2000 : ℝ)) (b := (757 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (1851 / 2000 : ℝ)) (hi :=
                  (9363 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_43, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (757 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_44, m9_arcS2_44_ok, by
              have harc := m9_arc_bounds_pos (a := (757 / 2000 : ℝ)) (b := (811 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (9139 / 10000 : ℝ)) (hi :=
                  (4629 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_44, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (811 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (433 / 1000 : ℝ)
          · exact ⟨m9_arcS2_45, m9_arcS2_45_ok, by
              have harc := m9_arc_bounds_pos (a := (811 / 2000 : ℝ)) (b := (433 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2253 / 2500 : ℝ)) (hi :=
                  (4571 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_45, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (433 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_46, m9_arcS2_46_ok, by
              have harc := m9_arc_bounds_pos (a := (433 / 1000 : ℝ)) (b := (23 / 50 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4439 / 5000 : ℝ)) (hi :=
                  (1803 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_46, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
  · have hs' : (23 / 50 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (1299 / 2000 : ℝ)
    · by_cases hs : u.im ≤ (541 / 1000 : ℝ)
      · by_cases hs : u.im ≤ (487 / 1000 : ℝ)
        · by_cases hs : u.im ≤ (947 / 2000 : ℝ)
          · exact ⟨m9_arcS2_47, m9_arcS2_47_ok, by
              have harc := m9_arc_bounds_pos (a := (23 / 50 : ℝ)) (b := (947 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (4403 / 5000 : ℝ)) (hi :=
                  (8881 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_47, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (947 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_48, m9_arcS2_48_ok, by
              have harc := m9_arc_bounds_pos (a := (947 / 2000 : ℝ)) (b := (487 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8733 / 10000 : ℝ)) (hi :=
                  (8809 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_48, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (487 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (257 / 500 : ℝ)
          · exact ⟨m9_arcS2_49, m9_arcS2_49_ok, by
              have harc := m9_arc_bounds_pos (a := (487 / 1000 : ℝ)) (b := (257 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (536 / 625 : ℝ)) (hi :=
                  (546 / 625 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_49, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (257 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_50, m9_arcS2_50_ok, by
              have harc := m9_arc_bounds_pos (a := (257 / 500 : ℝ)) (b := (541 / 1000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8409 / 10000 : ℝ)) (hi :=
                  (8579 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_50, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (541 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (119 / 200 : ℝ)
        · by_cases hs : u.im ≤ (71 / 125 : ℝ)
          · exact ⟨m9_arcS2_51, m9_arcS2_51_ok, by
              have harc := m9_arc_bounds_pos (a := (541 / 1000 : ℝ)) (b := (71 / 125 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (8229 / 10000 : ℝ)) (hi :=
                  (2103 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_51, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (71 / 125 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_52, m9_arcS2_52_ok, by
              have harc := m9_arc_bounds_pos (a := (71 / 125 : ℝ)) (b := (119 / 200 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (2009 / 2500 : ℝ)) (hi :=
                  (1029 / 1250 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_52, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (119 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (311 / 500 : ℝ)
          · exact ⟨m9_arcS2_53, m9_arcS2_53_ok, by
              have harc := m9_arc_bounds_pos (a := (119 / 200 : ℝ)) (b := (311 / 500 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (7829 / 10000 : ℝ)) (hi :=
                  (8039 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_53, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (311 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_54, m9_arcS2_54_ok, by
              have harc := m9_arc_bounds_pos (a := (311 / 500 : ℝ)) (b := (1299 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (3801 / 5000 : ℝ)) (hi :=
                  (979 / 1250 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_54, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (1299 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (303 / 400 : ℝ)
      · by_cases hs : u.im ≤ (1407 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (1353 / 2000 : ℝ)
          · exact ⟨m9_arcS2_55, m9_arcS2_55_ok, by
              have harc := m9_arc_bounds_pos (a := (1299 / 2000 : ℝ)) (b :=
                (1353 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (7363 / 10000 : ℝ)) (hi :=
                  (1521 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_55, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1353 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_56, m9_arcS2_56_ok, by
              have harc := m9_arc_bounds_pos (a := (1353 / 2000 : ℝ)) (b :=
                (1407 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1421 / 2000 : ℝ)) (hi :=
                  (3683 / 5000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_56, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (1407 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (1461 / 2000 : ℝ)
          · exact ⟨m9_arcS2_57, m9_arcS2_57_ok, by
              have harc := m9_arc_bounds_pos (a := (1407 / 2000 : ℝ)) (b :=
                (1461 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (1707 / 2500 : ℝ)) (hi :=
                  (1777 / 2500 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_57, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1461 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_58, m9_arcS2_58_ok, by
              have harc := m9_arc_bounds_pos (a := (1461 / 2000 : ℝ)) (b := (303 / 400 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (6527 / 10000 : ℝ)) (hi :=
                  (6831 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_58, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (303 / 400 : ℝ) ≤ u.im := le_of_not_ge hs
        by_cases hs : u.im ≤ (1623 / 2000 : ℝ)
        · by_cases hs : u.im ≤ (1569 / 2000 : ℝ)
          · exact ⟨m9_arcS2_59, m9_arcS2_59_ok, by
              have harc := m9_arc_bounds_pos (a := (303 / 400 : ℝ)) (b := (1569 / 2000 : ℝ)) (t :=
                u.re) (s := u.im) (lo := (31 / 50 : ℝ)) (hi :=
                  (653 / 1000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_59, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1569 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_60, m9_arcS2_60_ok, by
              have harc := m9_arc_bounds_pos (a := (1569 / 2000 : ℝ)) (b :=
                (1623 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (2921 / 5000 : ℝ)) (hi :=
                  (6203 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_60, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
        · have hs' : (1623 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
          by_cases hs : u.im ≤ (1677 / 2000 : ℝ)
          · exact ⟨m9_arcS2_61, m9_arcS2_61_ok, by
              have harc := m9_arc_bounds_pos (a := (1623 / 2000 : ℝ)) (b :=
                (1677 / 2000 : ℝ)) (t := u.re) (s := u.im) (lo := (681 / 1250 : ℝ)) (hi :=
                  (1169 / 2000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_61, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
          · have hs' : (1677 / 2000 : ℝ) ≤ u.im := le_of_not_ge hs
            exact ⟨m9_arcS2_62, m9_arcS2_62_ok, by
              have harc := m9_arc_bounds_pos (a := (1677 / 2000 : ℝ)) (b :=
                (8661 / 10000 : ℝ)) (t := u.re) (s := u.im) (lo := (4997 / 10000 : ℝ)) (hi :=
                  (5451 / 10000 :
                    ℝ)) hnorm_eq hR (by linarith) (by linarith) (by norm_num) (by norm_num) (by
                      norm_num) (by norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
              dsimp only [m9_arcS2_62, zqValR] at harc ⊢; norm_num at harc ⊢
              refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩

private lemma m9_arc_seg2_covered (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (hR : (1 / 2 : ℝ) ≤ u.re) :
    ∃ c : M9CertZ, M9CertOK c m9_ph2_Z m9_eps_ph2_Z m9_ph3_Z m9_eps_ph3_Z true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  have hy_lo : -(8661 / 10000 : ℝ) ≤ u.im := by nlinarith
  have hy_hi : u.im ≤ (8661 / 10000 : ℝ) := by nlinarith
  by_cases hs : u.im ≤ (-163 / 1000 : ℝ)
  · exact m9_arc_seg2_a u hnorm_eq hR hy_lo hs
  · exact m9_arc_seg2_b u hnorm_eq hR (le_of_not_ge hs) hy_hi

private lemma m9_patchD_closedBall_sector_mem_PET4 (u : ℂ) (hu : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hx0 : 0 ≤ u.re) (hsec : u.im ^ 2 ≤ 3 * u.re ^ 2) :
    m9_gammaD (s1Phase4 0) u ∈ invariantPermutedTube4 := by
  obtain ⟨c, hc_ok, hux0, hux1, huy0, huy1⟩ := m9_disc_sector_covered u hu hx0 hsec
  have hph0p : zq2Pos m9_ph0_Z := ⟨by decide, by decide⟩
  have heps0p : qpos m9_eps_ph0_Z = true := by decide
  have heps0nn : 0 ≤ zqValR m9_eps_ph0_Z := by simp [m9_eps_ph0_Z, zqValR]
  have h01 : (0 : ℝ) / 2 = 0 := by ring
  exact (m9_box_cert_sound c hc_ok hph0p heps0p heps0nn hph0p heps0p heps0nn
    (by rw [h01]; exact m9_ph0_approx) (fun h => absurd h Bool.false_ne_true)
    (by positivity : (0 : ℝ) < 29 * Real.pi / 300)
    (by linarith [Real.pi_pos]) u hux0 hux1 huy0 huy1).1

private lemma m9_patchD_closedBall_mem_PET4 (u : ℂ) (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    m9_gammaD (s1Phase4 0) u ∈ invariantPermutedTube4 := by
  rcases m9_c3_sector_reduction u with h0 | h1 | h2
  · exact m9_patchD_closedBall_sector_mem_PET4 u hu h0.1 h0.2
  · have hv : m9_omega * u ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_mul, m9_omega_norm] using hu
    have hmem := m9_patchD_closedBall_sector_mem_PET4 (m9_omega * u) hv h1.1 h1.2
    rw [m9_gammaD_mul_omega] at hmem
    have hpinv := invariantPermutedTube4_perm_invariant m9_cyc3⁻¹ hmem
    rwa [m9_permInv4_cyc3_inv] at hpinv
  · have hv : m9_omega ^ 2 * u ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow, m9_omega_norm] using hu
    have hmem := m9_patchD_closedBall_sector_mem_PET4 (m9_omega ^ 2 * u) hv h2.1 h2.2
    have hm1 : m9_gammaD (s1Phase4 0) (m9_omega * (m9_omega * u)) ∈ invariantPermutedTube4 := by
      simpa [← mul_assoc, ← sq] using hmem
    rw [m9_gammaD_mul_omega] at hm1
    have hpinv1 := invariantPermutedTube4_perm_invariant m9_cyc3⁻¹ hm1
    rw [m9_permInv4_cyc3_inv, m9_gammaD_mul_omega] at hpinv1
    have hpinv2 := invariantPermutedTube4_perm_invariant m9_cyc3⁻¹ hpinv1
    rwa [m9_permInv4_cyc3_inv] at hpinv2

private lemma m9_patchD_sphere_sector_mem_PET4 (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100))
    (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (_hx0 : 0 ≤ u.re) (hsec : u.im ^ 2 ≤ 3 * u.re ^ 2) :
    m9_gammaD (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  have hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have h2 : ‖u‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    linarith
  have hR : (1 / 2 : ℝ) ≤ u.re := by nlinarith
  have hph0p : zq2Pos m9_ph0_Z := ⟨by decide, by decide⟩
  have heps0p : qpos m9_eps_ph0_Z = true := by decide
  have heps0nn : 0 ≤ zqValR m9_eps_ph0_Z := by simp [m9_eps_ph0_Z, zqValR]
  have hph1p : zq2Pos m9_ph1_Z := ⟨by decide, by decide⟩
  have heps1p : qpos m9_eps_ph1_Z = true := by decide
  have heps1nn : 0 ≤ zqValR m9_eps_ph1_Z := by simp [m9_eps_ph1_Z, zqValR]
  have hph2p : zq2Pos m9_ph2_Z := ⟨by decide, by decide⟩
  have heps2p : qpos m9_eps_ph2_Z = true := by decide
  have heps2nn : 0 ≤ zqValR m9_eps_ph2_Z := by simp [m9_eps_ph2_Z, zqValR]
  have hph3p : zq2Pos m9_ph3_Z := ⟨by decide, by decide⟩
  have heps3p : qpos m9_eps_ph3_Z = true := by decide
  have heps3nn : 0 ≤ zqValR m9_eps_ph3_Z := by simp [m9_eps_ph3_Z, zqValR]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h01 : (0 : ℝ) / 2 = 0 := by ring
  have h12 : (29 * Real.pi / 300) / 2 = 29 * Real.pi / 600 := by ring
  have h22 : (58 * Real.pi / 300) / 2 = 58 * Real.pi / 600 := by ring
  have h32 : (29 * Real.pi / 100) / 2 = 87 * Real.pi / 600 := by ring
  by_cases hs0 : t ≤ 29 * Real.pi / 300
  · obtain ⟨c, hc_ok, hux0, hux1, huy0, huy1⟩ := m9_arc_seg0_covered u hnorm_eq hR
    exact (m9_box_cert_sound c hc_ok hph0p heps0p heps0nn hph1p heps1p heps1nn
      (by rw [h01]; exact m9_ph0_approx) (fun _ => by rw [h12]; exact m9_ph1_approx)
      (by linarith) (by linarith) u hux0 hux1 huy0 huy1).2 rfl t ⟨ht.1, hs0⟩
  · have hs0' : 29 * Real.pi / 300 ≤ t := le_of_not_ge hs0
    by_cases hs1 : t ≤ 58 * Real.pi / 300
    · obtain ⟨c, hc_ok, hux0, hux1, huy0, huy1⟩ := m9_arc_seg1_covered u hnorm_eq hR
      exact (m9_box_cert_sound c hc_ok hph1p heps1p heps1nn hph2p heps2p heps2nn
        (by rw [h12]; exact m9_ph1_approx) (fun _ => by rw [h22]; exact m9_ph2_approx)
        (by linarith) (by linarith) u hux0 hux1 huy0 huy1).2 rfl t ⟨hs0', hs1⟩
    · have hs1' : 58 * Real.pi / 300 ≤ t := le_of_not_ge hs1
      obtain ⟨c, hc_ok, hux0, hux1, huy0, huy1⟩ := m9_arc_seg2_covered u hnorm_eq hR
      exact (m9_box_cert_sound c hc_ok hph2p heps2p heps2nn hph3p heps3p heps3nn
        (by rw [h22]; exact m9_ph2_approx) (fun _ => by rw [h32]; exact m9_ph3_approx)
        (by linarith) (by linarith) u hux0 hux1 huy0 huy1).2 rfl t ⟨hs1', ht.2⟩

private lemma m9_patchD_sphere_mem_PET4 (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100))
    (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    m9_gammaD (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  rcases m9_c3_sector_reduction u with h0 | h1 | h2
  · exact m9_patchD_sphere_sector_mem_PET4 t ht u hu h0.1 h0.2
  · have hv : m9_omega * u ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, norm_mul, m9_omega_norm] using hu
    have hmem := m9_patchD_sphere_sector_mem_PET4 t ht (m9_omega * u) hv h1.1 h1.2
    rw [m9_gammaD_mul_omega] at hmem
    have hpinv := invariantPermutedTube4_perm_invariant m9_cyc3⁻¹ hmem
    rwa [m9_permInv4_cyc3_inv] at hpinv
  · have hv : m9_omega ^ 2 * u ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow, m9_omega_norm] using hu
    have hmem := m9_patchD_sphere_sector_mem_PET4 t ht (m9_omega ^ 2 * u) hv h2.1 h2.2
    have hm1 : m9_gammaD (s1Phase4 t) (m9_omega * (m9_omega * u)) ∈ invariantPermutedTube4 := by
      simpa [← mul_assoc, ← sq] using hmem
    rw [m9_gammaD_mul_omega] at hm1
    have hpinv1 := invariantPermutedTube4_perm_invariant m9_cyc3⁻¹ hm1
    rw [m9_permInv4_cyc3_inv, m9_gammaD_mul_omega] at hpinv1
    have hpinv2 := invariantPermutedTube4_perm_invariant m9_cyc3⁻¹ hpinv1
    rwa [m9_permInv4_cyc3_inv] at hpinv2

set_option maxHeartbeats 400000 in
private lemma exists_m9_deltaW :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 500 ∧
      (∀ W ∈ Metric.ball (s1Phase4 0) δ, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        m9_gammaD W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) δ, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m9_gammaD W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 20),
        Metric.ball (s1Phase4 t) δ ⊆ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) δ, gramDet4 W ≠ 0) := by
  have hcont_g : Continuous (Function.uncurry m9_gammaD) :=
    continuousOn_univ.mp (by simpa [Set.univ_prod_univ] using m9_contDiff_gammaD.continuousOn)
  have hcb_cpt : IsCompact (({s1Phase4 0} : Set (Fin 6 → ℂ)) ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hcb_ne : (({s1Phase4 0} : Set (Fin 6 → ℂ)) ×ˢ Metric.closedBall (0 : ℂ) 1).Nonempty :=
    ⟨(s1Phase4 0, 0), rfl, Metric.mem_closedBall_self zero_le_one⟩
  have hcb_U : IsOpen (Function.uncurry m9_gammaD ⁻¹' invariantPermutedTube4) :=
    isOpen_invariantPermutedTube4.preimage hcont_g
  have hcb_sub : ({s1Phase4 0} : Set (Fin 6 → ℂ)) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆
      Function.uncurry m9_gammaD ⁻¹' invariantPermutedTube4 := by
    rintro ⟨W, u⟩ ⟨hW, hu⟩
    rw [Set.mem_singleton_iff] at hW; subst hW
    exact m9_patchD_closedBall_mem_PET4 u hu
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := m7_compact_ball_radius hcb_cpt hcb_ne hcb_U hcb_sub
  let K_arc : Set (Fin 6 → ℂ) := s1Phase4 '' Set.Icc 0 (29 * Real.pi / 100)
  have hK_arc_cpt : IsCompact K_arc := isCompact_Icc.image m7_continuous_s1Phase4
  have hK_arc_ne : K_arc.Nonempty := ⟨s1Phase4 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hsp_cpt : IsCompact (K_arc ×ˢ Metric.sphere (0 : ℂ) 1) :=
    hK_arc_cpt.prod (isCompact_sphere 0 1)
  have hsp_ne : (K_arc ×ˢ Metric.sphere (0 : ℂ) 1).Nonempty :=
    hK_arc_ne.prod ⟨1, by simp⟩
  have hsp_sub : K_arc ×ˢ Metric.sphere (0 : ℂ) 1 ⊆
      Function.uncurry m9_gammaD ⁻¹' invariantPermutedTube4 := by
    rintro ⟨W, u⟩ ⟨⟨t, ht, rfl⟩, hu⟩
    exact m9_patchD_sphere_mem_PET4 t ht u hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := m7_compact_ball_radius hsp_cpt hsp_ne hcb_U hsp_sub
  let K_pet : Set (Fin 6 → ℂ) := s1Phase4 '' Set.Icc 0 (3 * Real.pi / 20)
  have hK_pet_cpt : IsCompact K_pet := isCompact_Icc.image m7_continuous_s1Phase4
  have hK_pet_ne : K_pet.Nonempty := ⟨s1Phase4 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hK_pet_sub : K_pet ⊆ invariantPermutedTube4 := by
    rintro _ ⟨t, ht, rfl⟩
    exact m8_deltaW_spec.2.2.2.2.1 t ht (Metric.mem_ball_self m8_deltaW_spec.1)
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ :=
    m7_compact_ball_radius hK_pet_cpt hK_pet_ne isOpen_invariantPermutedTube4 hK_pet_sub
  have hK_gd_sub : K_arc ⊆ {W : Fin 6 → ℂ | gramDet4 W ≠ 0} := by
    rintro _ ⟨t, _, rfl⟩
    exact gramDet4_s1Phase4_ne_zero t
  have hgd_open : IsOpen {W : Fin 6 → ℂ | gramDet4 W ≠ 0} :=
    isOpen_ne.preimage m7_continuous_gramDet4
  obtain ⟨δ₄, hδ₄_pos, hδ₄_sub⟩ := m7_compact_ball_radius hK_arc_cpt hK_arc_ne hgd_open hK_gd_sub
  let δ : ℝ := min (1 / 1000) (min δ₁ (min δ₂ (min δ₃ δ₄)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hδ₃_pos hδ₄_pos)))
  refine ⟨δ, hδ_pos, (min_le_left _ _).trans_lt (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro W hW u hu
    have hδ_le : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hp : dist (W, u) (s1Phase4 0, u) < δ₁ := by
      have hdist : dist (W, u) (s1Phase4 0, u) = dist W (s1Phase4 0) := by simp [Prod.dist_eq]
      rw [hdist]
      exact (Metric.mem_ball.mp hW).trans_le hδ_le
    have hres := hδ₁_sub (s1Phase4 0, u) ⟨rfl, hu⟩ (Metric.mem_ball.mpr hp)
    simpa only [Set.mem_preimage, Function.uncurry] using hres
  · intro t ht W hW u hu
    have hδ_le : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hp : dist (W, u) (s1Phase4 t, u) < δ₂ := by
      have hdist : dist (W, u) (s1Phase4 t, u) = dist W (s1Phase4 t) := by simp [Prod.dist_eq]
      rw [hdist]
      exact (Metric.mem_ball.mp hW).trans_le hδ_le
    have hres := hδ₂_sub (s1Phase4 t, u) ⟨⟨t, ht, rfl⟩, hu⟩ (Metric.mem_ball.mpr hp)
    simpa only [Set.mem_preimage, Function.uncurry] using hres
  · intro t ht W hW
    have hδ_le : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    exact hδ₃_sub (s1Phase4 t) ⟨t, ht, rfl⟩ (Metric.ball_subset_ball hδ_le hW)
  · intro t ht W hW
    have hδ_le : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    exact hδ₄_sub (s1Phase4 t) ⟨t, ht, rfl⟩ (Metric.ball_subset_ball hδ_le hW)

def m9_deltaW : ℝ := Classical.choose exists_m9_deltaW

lemma m9_deltaW_spec :
    0 < m9_deltaW ∧ m9_deltaW < 1 / 500 ∧
      (∀ W ∈ Metric.ball (s1Phase4 0) m9_deltaW, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        m9_gammaD W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) m9_deltaW, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m9_gammaD W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 20),
        Metric.ball (s1Phase4 t) m9_deltaW ⊆ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) m9_deltaW, gramDet4 W ≠ 0) :=
  Classical.choose_spec exists_m9_deltaW

def m9_WBase_new : Set (Fin 6 → ℂ) :=
  ⋃ t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100), Metric.ball (s1Phase4 t) m9_deltaW

def m9_WCone_new : Set (Fin 6 → ℂ) :=
  ⋃ c ∈ Set.Ioi (0 : ℝ), (fun W : Fin 6 → ℂ => (c : ℂ) • W) '' m9_WBase_new

def m9_WCone : Set (Fin 6 → ℂ) := m8_WCone ∪ m9_WCone_new

lemma isOpen_m9_WBase_new : IsOpen m9_WBase_new :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

lemma s1Phase4_mem_m9_WBase_new {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (29 * Real.pi / 100)) :
    s1Phase4 t ∈ m9_WBase_new :=
  Set.mem_biUnion ht (Metric.mem_ball_self m9_deltaW_spec.1)

private lemma m9_WBase_new_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WBase_new) : permInv4 π W ∈ m9_WBase_new := by
  obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion ht ?_
  rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
  rw [← s1Phase4_permInv4 π t]
  have hnorm : ‖permInv4 π W - permInv4 π (s1Phase4 t)‖ ≤ ‖W - s1Phase4 t‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    change ‖W (permPairIdx4 π k) - s1Phase4 t (permPairIdx4 π k)‖ ≤ ‖W - s1Phase4 t‖
    exact norm_le_pi_norm (W - s1Phase4 t) (permPairIdx4 π k)
  exact hnorm.trans_lt hball

private lemma isConnected_m9_WBase_new : IsConnected m9_WBase_new := by
  have hx₀ : s1Phase4 0 ∈ m9_WBase_new := s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩
  refine ⟨⟨s1Phase4 0, hx₀⟩, m7_isPreconnected_of_point_cover hx₀ fun W hW => ?_⟩
  obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hW
  refine ⟨Metric.ball (s1Phase4 t) m9_deltaW ∪ s1Phase4 '' Set.Icc 0 (29 * Real.pi / 100),
    Set.union_subset (fun _ hz => Set.mem_biUnion ht hz)
      (fun _ ⟨s, hs, hse⟩ => hse ▸ s1Phase4_mem_m9_WBase_new hs),
    Or.inl hball, Or.inr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
  exact (convex_ball (s1Phase4 t) m9_deltaW).isPreconnected.union'
    ⟨s1Phase4 t, Metric.mem_ball_self m9_deltaW_spec.1, ⟨t, ht, rfl⟩⟩
    (isPreconnected_Icc.image s1Phase4 m7_continuous_s1Phase4.continuousOn)

lemma m9_WBase_new_subset_m9_WCone_new : m9_WBase_new ⊆ m9_WCone_new := fun W hW =>
  Set.mem_biUnion (Set.mem_Ioi.mpr one_pos) ⟨W, hW, by simp⟩

lemma isOpen_m9_WCone_new : IsOpen m9_WCone_new := by
  refine isOpen_biUnion fun c (hc : 0 < c) => ?_
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsmul : ((fun W : Fin 6 → ℂ => (c : ℂ) • W) '' m9_WBase_new) =
      (fun W : Fin 6 → ℂ => (c : ℂ)⁻¹ • W) ⁻¹' m9_WBase_new := by
    ext W; constructor
    · rintro ⟨V, hV, rfl⟩; change (c : ℂ)⁻¹ • (c : ℂ) • V ∈ m9_WBase_new
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    · intro hW; refine ⟨(c : ℂ)⁻¹ • W, hW, ?_⟩; dsimp only
      rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  rw [hsmul]
  exact isOpen_m9_WBase_new.preimage (continuous_id.const_smul (c : ℂ)⁻¹)

private lemma m9_WCone_new_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WCone_new) : permInv4 π W ∈ m9_WCone_new := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion hc ⟨permInv4 π V, m9_WBase_new_perm_invariant π hV, ?_⟩
  ext k; rfl

private lemma m9_WCone_new_scale_invariant {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WCone_new) : (r : ℂ) • W ∈ m9_WCone_new := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion (mul_pos hr hc) ⟨V, hV, ?_⟩
  change (((r * c : ℝ) : ℂ) • V) = (r : ℂ) • ((c : ℂ) • V)
  rw [smul_smul, Complex.ofReal_mul]

lemma m9_WCone_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WCone) : permInv4 π W ∈ m9_WCone := by
  rcases hW with h | h
  · exact Or.inl (m8_WCone_perm_invariant π h)
  · exact Or.inr (m9_WCone_new_perm_invariant π h)

lemma m9_WCone_scale_invariant {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WCone) : (r : ℂ) • W ∈ m9_WCone := by
  rcases hW with h | h
  · exact Or.inl (m8_WCone_scale_invariant hr h)
  · exact Or.inr (m9_WCone_new_scale_invariant hr h)

lemma isConnected_m9_WCone_new : IsConnected m9_WCone_new := by
  have hx₀ : s1Phase4 0 ∈ m9_WCone_new :=
    m9_WBase_new_subset_m9_WCone_new (s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩)
  refine ⟨⟨s1Phase4 0, hx₀⟩, m7_isPreconnected_of_point_cover hx₀ fun W hW => ?_⟩
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  let ray : Set (Fin 6 → ℂ) := (fun r : ℝ => (r : ℂ) • s1Phase4 0) '' Set.Ioi 0
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ioi.image _ ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
  have hray_sub : ray ⊆ m9_WCone_new := by
    rintro _ ⟨r, hr, rfl⟩
    exact Set.mem_biUnion hr ⟨s1Phase4 0, s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩, rfl⟩
  let S_c : Set (Fin 6 → ℂ) := (fun U : Fin 6 → ℂ => (c : ℂ) • U) '' m9_WBase_new
  have hscaled_pre : IsPreconnected S_c :=
    isConnected_m9_WBase_new.isPreconnected.image _ (continuous_id.const_smul (c : ℂ)).continuousOn
  have hscaled_sub : S_c ⊆ m9_WCone_new := fun _ hx => Set.mem_biUnion hc hx
  refine ⟨S_c ∪ ray, Set.union_subset hscaled_sub hray_sub,
    Or.inl ⟨V, hV, rfl⟩, Or.inr ⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  exact hscaled_pre.union'
    ⟨(c : ℂ) • s1Phase4 0, ⟨s1Phase4 0, s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩, rfl⟩,
      ⟨c, hc, rfl⟩⟩
    hray_pre

private lemma isPreconnected_m9_WBase_new_inter_PET4 :
    IsPreconnected (m9_WBase_new ∩ invariantPermutedTube4) := by
  have h0_mem : s1Phase4 0 ∈ m9_WBase_new ∩ invariantPermutedTube4 :=
    ⟨s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩,
      m9_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m9_deltaW_spec.1)⟩
  refine m7_isPreconnected_of_point_cover h0_mem fun W ⟨hW_base, hW_pet⟩ => ?_
  obtain ⟨t, ht, hW_ball⟩ := Set.mem_iUnion₂.mp hW_base
  by_cases ht_le : t ≤ 3 * Real.pi / 20
  · refine ⟨Metric.ball (s1Phase4 t) m9_deltaW ∪ s1Phase4 '' Set.Icc 0 (3 * Real.pi / 20),
      Set.union_subset
        (fun V hV => ⟨Set.mem_biUnion ht hV, m9_deltaW_spec.2.2.2.2.1 t ⟨ht.1, ht_le⟩ hV⟩)
        (fun _ ⟨s, hs, hse⟩ => hse ▸ ⟨s1Phase4_mem_m9_WBase_new ⟨hs.1, hs.2.trans
          (by linarith [Real.pi_pos])⟩,
            m9_deltaW_spec.2.2.2.2.1 s hs (Metric.mem_ball_self m9_deltaW_spec.1)⟩),
      Or.inl hW_ball, Or.inr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
    exact (convex_ball (s1Phase4 t) m9_deltaW).isPreconnected.union'
      ⟨s1Phase4 t, Metric.mem_ball_self m9_deltaW_spec.1, ⟨t, ⟨ht.1, ht_le⟩, rfl⟩⟩
      (isPreconnected_Icc.image s1Phase4 m7_continuous_s1Phase4.continuousOn)
  · have ht_lo : 3 * Real.pi / 20 ≤ t := le_of_not_ge ht_le
    have ht_hi : t ≤ Real.pi / 3 := ht.2.trans (by linarith [Real.pi_pos])
    have hW_ball_500 : dist W (s1Phase4 t) < 1 / 500 :=
      (Metric.mem_ball.mp hW_ball).trans m9_deltaW_spec.2.1
    let arc : Set (Fin 6 → ℂ) :=
      (fun s : ℝ => Complex.exp (-((s : ℂ) * Complex.I)) • W) '' Set.Icc 0 t
    have harc_cont : Continuous (fun s : ℝ => Complex.exp (-((s : ℂ) * Complex.I)) • W) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg).smul
        continuous_const
    have harc_pre : IsPreconnected arc := isPreconnected_Icc.image _ harc_cont.continuousOn
    have hrot_ball : ∀ s ∈ Set.Icc 0 t,
        Complex.exp (-((s : ℂ) * Complex.I)) • W ∈ Metric.ball (s1Phase4 (t - s)) m9_deltaW := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm] at hW_ball ⊢
      have hs1_rot : Complex.exp (-((s : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 (t - s) := by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
        rw [mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [← hs1_rot, ← smul_sub, norm_smul]
      have hnorm1 : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-s)
      rwa [hnorm1, one_mul]
    have harc_sub : arc ⊆ m9_WBase_new ∩ invariantPermutedTube4 := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨Set.mem_biUnion ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ (hrot_ball s hs), ?_⟩
      exact s1Phase4_ball_phase_retract_mem_PET4_wide ht_lo ht_hi hW_ball_500 hW_pet s hs
    have hball0_sub : Metric.ball (s1Phase4 0) m9_deltaW ⊆ m9_WBase_new ∩ invariantPermutedTube4 :=
      fun V hV => ⟨Set.mem_biUnion ⟨le_rfl, by positivity⟩ hV,
        m9_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
    refine ⟨arc ∪ Metric.ball (s1Phase4 0) m9_deltaW, Set.union_subset harc_sub hball0_sub,
      Or.inl ⟨0, ⟨le_rfl, ht.1⟩, by simp⟩, Or.inr (Metric.mem_ball_self m9_deltaW_spec.1), ?_⟩
    exact harc_pre.union'
      ⟨Complex.exp (-((t : ℂ) * Complex.I)) • W, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩,
        by simpa [sub_self] using hrot_ball t ⟨ht.1, le_rfl⟩⟩
      (convex_ball (s1Phase4 0) m9_deltaW).isPreconnected

lemma isPreconnected_m9_WCone_new_inter_PET4 :
    IsPreconnected (m9_WCone_new ∩ invariantPermutedTube4) := by
  have h0_mem : s1Phase4 0 ∈ m9_WCone_new ∩ invariantPermutedTube4 :=
    ⟨m9_WBase_new_subset_m9_WCone_new (s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩),
      m9_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m9_deltaW_spec.1)⟩
  refine m7_isPreconnected_of_point_cover h0_mem fun W ⟨hW_cone, hW_pet⟩ => ?_
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW_cone
  have hc_pos : 0 < c := hc
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hV_pet : V ∈ invariantPermutedTube4 := by
    have hinv := invariantPermutedTube4_pos_smul (inv_pos.mpr hc_pos) hW_pet
    rwa [Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
  let S_c : Set (Fin 6 → ℂ) :=
    (fun U : Fin 6 → ℂ => (c : ℂ) • U) '' (m9_WBase_new ∩ invariantPermutedTube4)
  have hSc_pre : IsPreconnected S_c :=
    isPreconnected_m9_WBase_new_inter_PET4.image _ (continuous_id.const_smul (c : ℂ)).continuousOn
  have hSc_sub : S_c ⊆ m9_WCone_new ∩ invariantPermutedTube4 := by
    rintro _ ⟨U, ⟨hU_b, hU_p⟩, rfl⟩
    exact ⟨Set.mem_biUnion hc ⟨U, hU_b, rfl⟩, invariantPermutedTube4_pos_smul hc hU_p⟩
  let ray : Set (Fin 6 → ℂ) := (fun r : ℝ => (r : ℂ) • s1Phase4 0) '' Set.Ioi 0
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ioi.image _ ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
  have hray_sub : ray ⊆ m9_WCone_new ∩ invariantPermutedTube4 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨Set.mem_biUnion hr ⟨s1Phase4 0, s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩, rfl⟩,
      invariantPermutedTube4_pos_smul hr h0_mem.2⟩
  refine ⟨S_c ∪ ray, Set.union_subset hSc_sub hray_sub,
    Or.inl ⟨V, ⟨hV, hV_pet⟩, rfl⟩, Or.inr ⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  exact hSc_pre.union'
    ⟨(c : ℂ) • s1Phase4 0,
      ⟨s1Phase4 0, ⟨s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩, h0_mem.2⟩, rfl⟩,
      ⟨c, hc, rfl⟩⟩
    hray_pre

private lemma isHolomorphicExtensionDomainC_PET4_union_m9_WCone :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 (invariantPermutedTube4 ∪ m9_WCone) := by
  let B7 : Set (Fin 6 → ℂ) := Metric.ball (s1Phase4 0) m7_deltaW
  let B8 : Set (Fin 6 → ℂ) := Metric.ball (s1Phase4 0) m8_deltaW
  let B9 : Set (Fin 6 → ℂ) := Metric.ball (s1Phase4 0) m9_deltaW
  let P : Fin 3 → HartogsPatchDataC 6 invariantPermutedTube4
    | 0 =>
      { W := m7_WCone, W' := m7_WCone, B₀ := B7, U_z := Set.univ, U_u := Set.univ, γ := m7_gammaB
        hW_open := isOpen_m7_WCone, hW_conn := isConnected_m7_WCone
        h_inter_pre := isPreconnected_m7_WCone_inter_PET4
        hB₀_open := Metric.isOpen_ball
        hB₀_ne := ⟨s1Phase4 0, Metric.mem_ball_self m7_deltaW_spec.1⟩
        hB₀_sub := fun V hV => ⟨m7_WBase_subset_m7_WCone (Set.mem_biUnion ⟨le_rfl, by
          positivity⟩ hV),
          m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
        hUz_open := isOpen_univ, hUu_open := isOpen_univ
        hW_sub := Set.subset_univ _, hcb_sub := Set.subset_univ _
        hγ := m8_contDiff_gammaB_aux, hγ0 := fun W _ => m7_gammaB_zero W
        h_sphere := by
          intro W hW u hu
          obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
          obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
          rw [m7_gammaB_smul]
          exact invariantPermutedTube4_pos_smul hc (m7_deltaW_spec.2.2.2.1 t ht V hV_ball u hu)
        h_closed := fun W hW u hu => m7_deltaW_spec.2.2.1 W hW u hu
        hW'_open := isOpen_m7_WCone, hW'_sub := Set.Subset.rfl }
    | 1 =>
      { W := m8_WCone_new, W' := m8_WCone_new, B₀ := B8, U_z := Set.univ, U_u := Set.univ, γ :=
        m8_gammaC
        hW_open := isOpen_m8_WCone_new, hW_conn := isConnected_m8_WCone_new
        h_inter_pre := isPreconnected_m8_WCone_new_inter_PET4
        hB₀_open := Metric.isOpen_ball
        hB₀_ne := ⟨s1Phase4 0, Metric.mem_ball_self m8_deltaW_spec.1⟩
        hB₀_sub := fun V hV => ⟨m8_WBase_new_subset_m8_WCone_new (Set.mem_biUnion ⟨le_rfl, by
          positivity⟩ hV),
          m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
        hUz_open := isOpen_univ, hUu_open := isOpen_univ
        hW_sub := Set.subset_univ _, hcb_sub := Set.subset_univ _
        hγ := m8_contDiff_gammaC, hγ0 := fun W _ => m8_gammaC_zero W
        h_sphere := by
          intro W hW u hu
          obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
          obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
          rw [m8_gammaC_smul]
          exact invariantPermutedTube4_pos_smul hc (m8_deltaW_spec.2.2.2.1 t ht V hV_ball u hu)
        h_closed := fun W hW u hu => m8_deltaW_spec.2.2.1 W hW u hu
        hW'_open := isOpen_m8_WCone_new, hW'_sub := Set.Subset.rfl }
    | 2 =>
      { W := m9_WCone_new, W' := m9_WCone_new, B₀ := B9, U_z := Set.univ, U_u := Set.univ, γ :=
        m9_gammaD
        hW_open := isOpen_m9_WCone_new, hW_conn := isConnected_m9_WCone_new
        h_inter_pre := isPreconnected_m9_WCone_new_inter_PET4
        hB₀_open := Metric.isOpen_ball
        hB₀_ne := ⟨s1Phase4 0, Metric.mem_ball_self m9_deltaW_spec.1⟩
        hB₀_sub := fun V hV => ⟨m9_WBase_new_subset_m9_WCone_new (Set.mem_biUnion ⟨le_rfl, by
          positivity⟩ hV),
          m9_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
        hUz_open := isOpen_univ, hUu_open := isOpen_univ
        hW_sub := Set.subset_univ _, hcb_sub := Set.subset_univ _
        hγ := m9_contDiff_gammaD, hγ0 := fun W _ => m9_gammaD_zero W
        h_sphere := by
          intro W hW u hu
          obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
          obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
          rw [m9_gammaD_smul]
          exact invariantPermutedTube4_pos_smul hc (m9_deltaW_spec.2.2.2.1 t ht V hV_ball u hu)
        h_closed := fun W hW u hu => m9_deltaW_spec.2.2.1 W hW u hu
        hW'_open := isOpen_m9_WCone_new, hW'_sub := Set.Subset.rfl }
  have hunion : (invariantPermutedTube4 ∪ ⋃ i : Fin 3, (P i).W') =
      invariantPermutedTube4 ∪ m9_WCone := by
    have hP0' : (P 0).W' = m7_WCone := rfl
    have hP1' : (P 1).W' = m8_WCone_new := rfl
    have hP2' : (P 2).W' = m9_WCone_new := rfl
    ext W
    simp only [Set.mem_union, Set.mem_iUnion, m9_WCone, m8_WCone]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · fin_cases i
        · exact Or.inr (Or.inl (Or.inl (hP0' ▸ hi)))
        · exact Or.inr (Or.inl (Or.inr (hP1' ▸ hi)))
        · exact Or.inr (Or.inr (hP2' ▸ hi))
    · rintro (h | ((h | h) | h))
      · exact Or.inl h
      · exact Or.inr ⟨0, hP0'.symm ▸ h⟩
      · exact Or.inr ⟨1, hP1'.symm ▸ h⟩
      · exact Or.inr ⟨2, hP2'.symm ▸ h⟩
  rw [← hunion]
  refine isHolomorphicExtensionDomainC_simultaneous_patches isOpen_invariantPermutedTube4 P ?_ ?_
  · have hx0_p : s1Phase4 0 ∈ invariantPermutedTube4 :=
      m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m7_deltaW_spec.1)
    have hx0_7 : s1Phase4 0 ∈ m7_WCone :=
      m7_WBase_subset_m7_WCone (s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩)
    have hx0_8 : s1Phase4 0 ∈ m8_WCone_new :=
      m8_WBase_new_subset_m8_WCone_new (s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩)
    have hx0_9 : s1Phase4 0 ∈ m9_WCone_new :=
      m9_WBase_new_subset_m9_WCone_new (s1Phase4_mem_m9_WBase_new ⟨le_rfl, by positivity⟩)
    have hΩ1 : IsConnected (invariantPermutedTube4 ∪ m7_WCone) :=
      ⟨⟨s1Phase4 0, Or.inl hx0_p⟩,
        isConnected_invariantPermutedTube4.isPreconnected.union'
          ⟨s1Phase4 0, hx0_p, hx0_7⟩ isConnected_m7_WCone.isPreconnected⟩
    have hΩ2 : IsConnected ((invariantPermutedTube4 ∪ m7_WCone) ∪ m8_WCone_new) :=
      ⟨⟨s1Phase4 0, Or.inl (Or.inl hx0_p)⟩,
        hΩ1.isPreconnected.union'
          ⟨s1Phase4 0, Or.inl hx0_p, hx0_8⟩ isConnected_m8_WCone_new.isPreconnected⟩
    have hΩ3 : IsConnected (((invariantPermutedTube4 ∪ m7_WCone) ∪ m8_WCone_new) ∪ m9_WCone_new) :=
      ⟨⟨s1Phase4 0, Or.inl (Or.inl (Or.inl hx0_p))⟩,
        hΩ2.isPreconnected.union'
          ⟨s1Phase4 0, Or.inl (Or.inl hx0_p), hx0_9⟩ isConnected_m9_WCone_new.isPreconnected⟩
    have hset : (((invariantPermutedTube4 ∪ m7_WCone) ∪ m8_WCone_new) ∪ m9_WCone_new) =
        invariantPermutedTube4 ∪ m9_WCone := by
      simp only [Set.union_assoc, m9_WCone, m8_WCone]
    exact (hset.trans hunion.symm) ▸ hΩ3
  · intro i j x ⟨hxi, hxj⟩
    have hrot_cone : ∀ {δ : ℝ} {tmax : ℝ}
        (hpet0 : ∀ V ∈ Metric.ball (s1Phase4 0) δ, V ∈ invariantPermutedTube4)
        {y : Fin 6 → ℂ},
        y ∈ (⋃ c ∈ Set.Ioi (0 : ℝ), (fun W : Fin 6 → ℂ => (c : ℂ) • W) ''
          ⋃ t ∈ Set.Icc (0 : ℝ) tmax, Metric.ball (s1Phase4 t) δ) →
        ∃ (t : ℝ), 0 ≤ t ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t,
            Complex.exp (-((s : ℂ) * Complex.I)) • y ∈
              (⋃ c ∈ Set.Ioi (0 : ℝ), (fun W : Fin 6 → ℂ => (c : ℂ) • W) ''
                ⋃ t ∈ Set.Icc (0 : ℝ) tmax, Metric.ball (s1Phase4 t) δ)) ∧
          (Complex.exp (-((t : ℂ) * Complex.I)) • y ∈ invariantPermutedTube4) := by
      intro δ tmax hpet0 y hy
      obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hV
      refine ⟨t, ht.1, ?_, ?_⟩
      · intro s hs
        refine Set.mem_biUnion hc ⟨Complex.exp (-((s : ℂ) * Complex.I)) • V, ?_, ?_⟩
        · refine Set.mem_biUnion (x := t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ ?_
          rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
          have hs1_rot : Complex.exp (-((s : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 (t - s) := by
            ext k; simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
            rw [mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [← hs1_rot, ← smul_sub, norm_smul]
          have hnorm1 : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
            rw [show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I (-s)
          rwa [hnorm1, one_mul]
        · ext k; simp [smul_eq_mul]; ring
      · have hrot0 : Complex.exp (-((t : ℂ) * Complex.I)) • V ∈ Metric.ball (s1Phase4 0) δ := by
          rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
          have hs1_rot : Complex.exp (-((t : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 0 := by
            ext k; simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
            rw [mul_neg, ← Complex.exp_add]; simp
          rw [← hs1_rot, ← smul_sub, norm_smul]
          have hnorm1 : ‖Complex.exp (-((t : ℂ) * Complex.I))‖ = 1 := by
            rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I (-t)
          rwa [hnorm1, one_mul]
        have hsm : Complex.exp (-((t : ℂ) * Complex.I)) • ((c : ℂ) • V) =
            (c : ℂ) • (Complex.exp (-((t : ℂ) * Complex.I)) • V) := by
          ext k; simp [smul_eq_mul]; ring
        rw [hsm]
        exact invariantPermutedTube4_pos_smul hc (hpet0 _ hrot0)
    have hdecomp : ∀ k : Fin 3, x ∈ (P k).W →
        ∃ (t : ℝ), 0 ≤ t ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t, Complex.exp (-((s : ℂ) * Complex.I)) • x ∈ (P k).W) ∧
          (Complex.exp (-((t : ℂ) * Complex.I)) • x ∈ invariantPermutedTube4) := by
      intro k hx
      fin_cases k
      · exact hrot_cone (fun V hV => m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV) hx
      · exact hrot_cone (fun V hV => m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV) hx
      · exact hrot_cone (fun V hV => m9_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV) hx
    obtain ⟨t₁, ht₁0, hrot₁, hpet₁⟩ := hdecomp i ((P i).hW'_sub hxi)
    obtain ⟨t₂, ht₂0, hrot₂, hpet₂⟩ := hdecomp j ((P j).hW'_sub hxj)
    let τ : ℝ := min t₁ t₂
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ) 1 =>
        Complex.exp (-((((s : ℝ) * τ : ℝ) : ℂ) * Complex.I)) • x) := by fun_prop
    refine ⟨⟨_, hcont⟩, fun s => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact hrot₁ (s.1 * τ) ⟨mul_nonneg s.2.1 (le_min ht₁0 ht₂0),
        (mul_le_of_le_one_left (le_min ht₁0 ht₂0) s.2.2).trans (min_le_left _ _)⟩
    · exact hrot₂ (s.1 * τ) ⟨mul_nonneg s.2.1 (le_min ht₁0 ht₂0),
        (mul_le_of_le_one_left (le_min ht₁0 ht₂0) s.2.2).trans (min_le_right _ _)⟩
    · dsimp only [ContinuousMap.coe_mk]
      have h0 : ((0 : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := rfl
      rw [h0, zero_mul, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul]
    · dsimp only [ContinuousMap.coe_mk]
      have h1 : (((1 : Set.Icc (0 : ℝ) 1) : ℝ) * τ) = τ := one_mul τ
      rw [h1]
      rcases le_total t₁ t₂ with hle | hle
      · rw [show τ = min t₁ t₂ from rfl, min_eq_left hle]; exact hpet₁
      · rw [show τ = min t₁ t₂ from rfl, min_eq_right hle]; exact hpet₂

private lemma isHolomorphicExtensionDomainC_PET4_union_conj_m9_WCone :
    IsHolomorphicExtensionDomainC invariantPermutedTube4
      (invariantPermutedTube4 ∪ conjInv4 '' m9_WCone) := by
  have h_eq : invariantPermutedTube4 ∪ conjInv4 '' m9_WCone =
      conjInv4 '' (invariantPermutedTube4 ∪ m9_WCone) := by
    rw [Set.image_union]; congr 1; ext W; constructor
    · intro hW; exact ⟨conjInv4 W, invariantPermutedTube4_conj_invariant hW, conjInv4_conjInv4 W⟩
    · rintro ⟨V, hV, rfl⟩; exact invariantPermutedTube4_conj_invariant hV
  rw [h_eq]
  exact isHolomorphicExtensionDomainC_conjInv4 isOpen_invariantPermutedTube4
    (fun _ hW => invariantPermutedTube4_conj_invariant hW)
    isHolomorphicExtensionDomainC_PET4_union_m9_WCone

lemma m9_WCone_new_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WCone_new \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ (W k).im < 0 ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im|) ∧
    (∀ i j : Fin 6, ‖W j‖ ≤ 2 * ‖W i‖) ∧
    gramDet4 W ≠ 0 := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW.1
  obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
  have ht_gt : 3 * Real.pi / 20 < t := by
    by_contra hle
    exact hW.2 (invariantPermutedTube4_pos_smul hc
      (m9_deltaW_spec.2.2.2.2.1 t ⟨ht.1, le_of_not_gt hle⟩ hV_ball))
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ht_lo : (0.4712 : ℝ) ≤ t := by linarith
  have ht_hi : t ≤ (0.9111 : ℝ) := by linarith [ht.2]
  have hcos_lb : (0.58 : ℝ) < Real.cos t := by
    have h1 := m7_one_sub_sq_div_two_le_cos ht.1
    have h2 : t ^ 2 ≤ (0.9111 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 ht_hi 2
    linarith
  have hsin_lb : (0.34 : ℝ) < Real.sin t := by
    have h1 := m7_sub_cube_div_six_le_sin ht.1
    have h3 : t ^ 3 ≤ (0.9111 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht_hi 3
    linarith
  have hk_err : ∀ k : Fin 6, ‖(V - s1Phase4 t) k‖ < 1 / 500 := fun k => by
    have h1 : ‖(V - s1Phase4 t) k‖ ≤ ‖V - s1Phase4 t‖ := norm_le_pi_norm (V - s1Phase4 t) k
    have h2 : ‖V - s1Phase4 t‖ < m9_deltaW := by simpa [dist_eq_norm] using hV_ball
    exact h1.trans_lt (h2.trans m9_deltaW_spec.2.1)
  have hV_prop : ∀ k : Fin 6, (V k).re < 0 ∧ (V k).im < 0 ∧
      (1 / 8 : ℝ) * |(V k).re| < |(V k).im| := by
    intro k
    have hk_norm := hk_err k
    have hre_err := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hk_norm)
    have him_err := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hk_norm)
    have hs1_re : (s1Phase4 t k).re = -Real.cos t := by simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
    have hs1_im : (s1Phase4 t k).im = -Real.sin t := by simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, hs1_re, hs1_im] at hre_err him_err
    have hcos_le1 : Real.cos t ≤ 1 := Real.cos_le_one t
    have hre_lt : (V k).re < -(0.578 : ℝ) := by linarith [hre_err.2]
    have hre_gt : -(1.002 : ℝ) < (V k).re := by linarith [hre_err.1]
    have him_lt : (V k).im < -(0.338 : ℝ) := by linarith [him_err.2]
    have hre_neg : (V k).re < 0 := by linarith
    have him_neg : (V k).im < 0 := by linarith
    rw [abs_of_neg hre_neg, abs_of_neg him_neg]
    exact ⟨hre_neg, him_neg, by linarith⟩
  refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
  · obtain ⟨hre, him, h1⟩ := hV_prop k
    rw [abs_of_neg hre, abs_of_neg him] at h1
    have hre_c : (((c : ℝ) : ℂ) • V) k = (c : ℂ) * V k := rfl
    have hre_val : ((((c : ℝ) : ℂ) • V) k).re = c * (V k).re := by simp [hre_c]
    have him_val : ((((c : ℝ) : ℂ) • V) k).im = c * (V k).im := by simp [hre_c]
    rw [hre_val, him_val]
    have hcre : c * (V k).re < 0 := mul_neg_of_pos_of_neg hc hre
    have hcim : c * (V k).im < 0 := mul_neg_of_pos_of_neg hc him
    rw [abs_of_neg hcre, abs_of_neg hcim]
    exact ⟨hcre, hcim, by nlinarith⟩
  · have hs1_norm : ∀ k : Fin 6, ‖s1Phase4 t k‖ = 1 := fun k => by
      simp [s1Phase4, Complex.norm_exp_ofReal_mul_I]
    have hi_lb : (499 / 500 : ℝ) < ‖V i‖ := by
      have hsub := norm_sub_norm_le (s1Phase4 t i) (V i)
      have hk := hk_err i
      rw [Pi.sub_apply, norm_sub_rev] at hk
      rw [hs1_norm i] at hsub; linarith
    have hj_ub : ‖V j‖ < (501 / 500 : ℝ) := by
      have htri := norm_add_le (s1Phase4 t j) (V j - s1Phase4 t j)
      have hk := hk_err j
      rw [Pi.sub_apply] at hk
      rw [show s1Phase4 t j + (V j - s1Phase4 t j) = V j by ring] at htri
      rw [hs1_norm j] at htri; linarith
    change ‖((c : ℝ) : ℂ) * V j‖ ≤ 2 * ‖((c : ℝ) : ℂ) * V i‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hvi : ‖V j‖ ≤ 2 * ‖V i‖ := by linarith
    linarith [mul_le_mul_of_nonneg_left hvi hc.le]
  · rw [gramDet4_smul]
    exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc.ne'))
      (m9_deltaW_spec.2.2.2.2.2 t ht V hV_ball)

lemma m9_WCone_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ m9_WCone \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ (W k).im < 0 ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im|) ∧
    gramDet4 W ≠ 0 := by
  rcases hW.1 with h8 | h9
  · obtain ⟨hp, hgd⟩ := m8_WCone_diff_PET4_props ⟨h8, hW.2⟩
    exact ⟨fun k => ⟨(hp k).1, (hp k).2.1, (hp k).2.2.1⟩, hgd⟩
  · obtain ⟨hp, -, hgd⟩ := m9_WCone_new_diff_PET4_props ⟨h9, hW.2⟩
    exact ⟨hp, hgd⟩

lemma m9_conj_WCone_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ conjInv4 '' m9_WCone \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ 0 < (W k).im ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im|) ∧
    gramDet4 W ≠ 0 := by
  obtain ⟨V, hV_cone, rfl⟩ := hW.1
  have hV_not_pet : V ∉ invariantPermutedTube4 := fun h =>
    hW.2 (invariantPermutedTube4_conj_invariant h)
  obtain ⟨hV_p, hV_det⟩ := m9_WCone_diff_PET4_props ⟨hV_cone, hV_not_pet⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨hre, him, h1⟩ := hV_p k
    have hcre : (conjInv4 V k).re = (V k).re := by simp [conjInv4, conjVecC]
    have hcim : (conjInv4 V k).im = -(V k).im := by simp [conjInv4, conjVecC]
    rw [hcre, hcim, abs_neg]
    exact ⟨hre, by linarith, h1⟩
  · rw [gramDet4_conjInv4]
    exact star_ne_zero.mpr hV_det

def m9InvExtDomain4 : Set (Fin 6 → ℂ) :=
  (m4InvExtDomain4 ∪ m9_WCone) ∪ conjInv4 '' m9_WCone

def m9ConfigExtDomain4 : Set (Fin 4 → Fin 4 → ℂ) :=
  invariantMap4 ⁻¹' m9InvExtDomain4

private lemma m9_WCone_disj_m4_diff_PET4 :
    Disjoint m9_WCone (m4InvExtDomain4 \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  intro W hW_cone hW_m4
  rcases hW_cone with h8 | h9
  · obtain ⟨hW_p, _⟩ := m8_WCone_diff_PET4_props ⟨h8, hW_m4.2⟩
    rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm hW_m4 with ⟨hcone, -⟩ | ⟨k, hk⟩
    · exact absurd (hW_p 0).2.2.1 (not_lt.mpr (hcone 0).2.le)
    · exact absurd (hW_p k).2.2.2 (not_lt.mpr hk.le)
  · obtain ⟨hW_p, hW_norm, _⟩ := m9_WCone_new_diff_PET4_props ⟨h9, hW_m4.2⟩
    rcases m4InvExtDomain4_diff_PET4_cone_or_normGap hW_m4 with ⟨hcone, -⟩ | ⟨i, j, hgap⟩
    · exact absurd (hW_p 0).2.2 (not_lt.mpr (hcone 0).2.le)
    · linarith [hW_norm i j]

private lemma m9_conj_WCone_disj_m4WCone_diff_PET4 :
    Disjoint (conjInv4 '' m9_WCone) ((m4InvExtDomain4 ∪ m9_WCone) \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  intro W hW_conj hW_m4c
  obtain ⟨V, hV_cone, rfl⟩ := hW_conj
  have hV_not_pet : V ∉ invariantPermutedTube4 := fun h =>
    hW_m4c.2 (invariantPermutedTube4_conj_invariant h)
  rcases hW_m4c.1 with hW_m4 | hW_cone
  · rcases hV_cone with h8 | h9
    · obtain ⟨hW_p, _⟩ := m8_conj_WCone_diff_PET4_props ⟨⟨V, h8, rfl⟩, hW_m4c.2⟩
      rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm ⟨hW_m4, hW_m4c.2⟩ with ⟨hcone, -⟩ | ⟨k, hk⟩
      · exact absurd (hW_p 0).2.2.1 (not_lt.mpr (hcone 0).2.le)
      · exact absurd (hW_p k).2.2.2 (not_lt.mpr hk.le)
    · obtain ⟨hV_p, hV_norm, _⟩ := m9_WCone_new_diff_PET4_props ⟨h9, hV_not_pet⟩
      rcases m4InvExtDomain4_diff_PET4_cone_or_normGap ⟨hW_m4, hW_m4c.2⟩ with ⟨hcone, -⟩ | ⟨i, j,
        hgap⟩
      · have him0 : |(conjInv4 V 0).im| = |(V 0).im| := by simp [conjInv4, conjVecC]
        have hre0 : |(conjInv4 V 0).re| = |(V 0).re| := by simp [conjInv4, conjVecC]
        have h1 := (hV_p 0).2.2
        have h2 := (hcone 0).2
        linarith
      · have hci : ‖conjInv4 V i‖ = ‖V i‖ := by simp [conjInv4, conjVecC]
        have hcj : ‖conjInv4 V j‖ = ‖V j‖ := by simp [conjInv4, conjVecC]
        linarith [hV_norm i j]
  · obtain ⟨hW_p, _⟩ := m9_conj_WCone_diff_PET4_props ⟨⟨V, hV_cone, rfl⟩, hW_m4c.2⟩
    obtain ⟨hW_p2, _⟩ := m9_WCone_diff_PET4_props ⟨hW_cone, hW_m4c.2⟩
    linarith [(hW_p 0).2.1, (hW_p2 0).2.1]

theorem isHolomorphicExtensionDomainC_m9InvExtDomain4 :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m9InvExtDomain4 := by
  have hstep1 : IsHolomorphicExtensionDomainC m4InvExtDomain4 (m4InvExtDomain4 ∪ m9_WCone) :=
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      isOpen_m4InvExtDomain4 isConnected_m4InvExtDomain4
      isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1
      m9_WCone_disj_m4_diff_PET4
      isHolomorphicExtensionDomainC_PET4_union_m9_WCone
  have hstep2 : IsHolomorphicExtensionDomainC (m4InvExtDomain4 ∪ m9_WCone) m9InvExtDomain4 :=
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      hstep1.1 hstep1.2.1
      (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1.trans Set.subset_union_left)
      m9_conj_WCone_disj_m4WCone_diff_PET4
      isHolomorphicExtensionDomainC_PET4_union_conj_m9_WCone
  exact isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_m4InvExtDomain4
    (isHolomorphicExtensionDomainC_trans hstep1 hstep2)

theorem isOpen_m9InvExtDomain4 : IsOpen m9InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m9InvExtDomain4.1

theorem isConnected_m9InvExtDomain4 : IsConnected m9InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m9InvExtDomain4.2.1

theorem m8InvExtDomain4_subset_m9InvExtDomain4 : m8InvExtDomain4 ⊆ m9InvExtDomain4 := by
  rintro W ((hm4 | h8) | ⟨V, hV, rfl⟩)
  · exact Or.inl (Or.inl hm4)
  · exact Or.inl (Or.inr (Or.inl h8))
  · exact Or.inr ⟨V, Or.inl hV, rfl⟩

theorem s1Phase4_29pi100_mem_m9InvExtDomain4 :
    s1Phase4 (29 * Real.pi / 100) ∈ m9InvExtDomain4 :=
  Or.inl (Or.inr (Or.inr (m9_WBase_new_subset_m9_WCone_new
    (s1Phase4_mem_m9_WBase_new ⟨by positivity, le_rfl⟩))))

theorem s1Phase4_neg_29pi100_mem_m9InvExtDomain4 :
    s1Phase4 (-(29 * Real.pi / 100)) ∈ m9InvExtDomain4 := by
  rw [← s1Phase4_conjInv4]
  exact Or.inr ⟨s1Phase4 (29 * Real.pi / 100),
    Or.inr (m9_WBase_new_subset_m9_WCone_new (s1Phase4_mem_m9_WBase_new ⟨by positivity, le_rfl⟩)),
      rfl⟩

theorem s1Phase4_29pi100_notMem_closure_PET4 :
    s1Phase4 (29 * Real.pi / 100) ∉ closure invariantPermutedTube4 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let t9 : ℝ := 29 * Real.pi / 100
  have ht9_lo : (0.91103 : ℝ) < t9 := by dsimp [t9]; linarith
  have ht9_hi : t9 < (0.91107 : ℝ) := by dsimp [t9]; linarith
  have hsin_lb : (0.78 : ℝ) < Real.sin t9 := by
    have h1 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ t9 by dsimp [t9]; positivity)
    have h3 : t9 ^ 3 ≤ (0.91107 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht9_hi.le 3
    linarith
  have hcos_pos : 0 < Real.cos t9 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [t9]; linarith [Real.pi_pos]⟩
  have hcos_sq : Real.cos t9 ^ 2 < (0.63 : ℝ) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq t9
    nlinarith
  have hcos_lt : Real.cos t9 < (4 / 5 : ℝ) := by nlinarith
  exact s1Phase4_notMem_closure_PET4_of_cos_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hcos_lt

private lemma s1Phase4_29pi100_notMem_PET4 :
    s1Phase4 (29 * Real.pi / 100) ∉ invariantPermutedTube4 :=
  fun h => s1Phase4_29pi100_notMem_closure_PET4 (subset_closure h)

theorem s1Phase4_29pi100_notMem_m8InvExtDomain4 :
    s1Phase4 (29 * Real.pi / 100) ∉ m8InvExtDomain4 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let t9 : ℝ := 29 * Real.pi / 100
  have ht9_lo : (0.91103 : ℝ) < t9 := by dsimp [t9]; linarith
  have ht9_hi : t9 < (0.91107 : ℝ) := by dsimp [t9]; linarith
  have hsin_lb : (0.78 : ℝ) < Real.sin t9 := by
    have h1 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ t9 by dsimp [t9]; positivity)
    have h3 : t9 ^ 3 ≤ (0.91107 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht9_hi.le 3
    linarith
  have hcos_pos : 0 < Real.cos t9 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [t9]; linarith [Real.pi_pos]⟩
  have hcos_ub : Real.cos t9 < (0.63 : ℝ) := by
    have hsc := Real.sin_sq_add_cos_sq t9
    nlinarith
  rintro ((hm4 | h8) | hconj)
  · rcases m4InvExtDomain4_diff_PET4_cone_or_normGap ⟨hm4, s1Phase4_29pi100_notMem_PET4⟩ with
        ⟨hcone, -⟩ | ⟨i, j, hgap⟩
    · have him : (s1Phase4 t9 0).im = -Real.sin t9 := by
        simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
      have hre : (s1Phase4 t9 0).re = -Real.cos t9 := by
        simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
      have hratio : |(s1Phase4 t9 0).im| < (1 / 8 : ℝ) * |(s1Phase4 t9 0).re| := (hcone 0).2
      rw [him, hre, abs_neg, abs_neg, abs_of_pos (by linarith), abs_of_pos hcos_pos] at hratio
      linarith
    · have hi : ‖s1Phase4 t9 i‖ = 1 := by simp [s1Phase4, Complex.norm_exp_ofReal_mul_I]
      have hj : ‖s1Phase4 t9 j‖ = 1 := by simp [s1Phase4, Complex.norm_exp_ofReal_mul_I]
      change 2 * ‖s1Phase4 t9 i‖ < ‖s1Phase4 t9 j‖ at hgap
      linarith
  · obtain ⟨hWp, _⟩ := m8_WCone_diff_PET4_props ⟨h8, s1Phase4_29pi100_notMem_PET4⟩
    have him : (s1Phase4 t9 0).im = -Real.sin t9 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    have hre : (s1Phase4 t9 0).re = -Real.cos t9 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
    have hlt : |(s1Phase4 t9 0).im| < |(s1Phase4 t9 0).re| := (hWp 0).2.2.2
    rw [him, hre, abs_neg, abs_neg, abs_of_pos (by linarith), abs_of_pos hcos_pos] at hlt
    linarith
  · obtain ⟨hWp, _⟩ := m8_conj_WCone_diff_PET4_props ⟨hconj, s1Phase4_29pi100_notMem_PET4⟩
    have him : (s1Phase4 t9 0).im = -Real.sin t9 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    linarith [(hWp 0).2.1]

theorem s1Phase4_neg_29pi100_notMem_m8InvExtDomain4 :
    s1Phase4 (-(29 * Real.pi / 100)) ∉ m8InvExtDomain4 := by
  intro hm8
  exact s1Phase4_29pi100_notMem_m8InvExtDomain4
    (by simpa [s1Phase4_conjInv4] using m8InvExtDomain4_conj_invariant hm8)

theorem m8InvExtDomain4_ssubset_m9InvExtDomain4 : m8InvExtDomain4 ⊂ m9InvExtDomain4 :=
  ⟨m8InvExtDomain4_subset_m9InvExtDomain4, fun h =>
    s1Phase4_29pi100_notMem_m8InvExtDomain4 (h s1Phase4_29pi100_mem_m9InvExtDomain4)⟩

theorem m9InvExtDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m9InvExtDomain4) : permInv4 π W ∈ m9InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_perm_invariant π hW))
  · exact Or.inl (Or.inr (m9_WCone_perm_invariant π hW))
  · refine Or.inr ⟨permInv4 π V, m9_WCone_perm_invariant π hV, ?_⟩
    ext k; rfl

theorem m9InvExtDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ m9InvExtDomain4) : conjInv4 W ∈ m9InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_conj_invariant hW))
  · exact Or.inr ⟨W, hW, rfl⟩
  · rw [conjInv4_conjInv4]
    exact Or.inl (Or.inr hV)

theorem m9InvExtDomain4_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : W ∈ m9InvExtDomain4) : (c : ℂ) • W ∈ m9InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_scale_invariant hc hW))
  · exact Or.inl (Or.inr (m9_WCone_scale_invariant hc hW))
  · refine Or.inr ⟨(c : ℂ) • V, m9_WCone_scale_invariant hc hV, ?_⟩
    ext k
    simp only [conjInv4, conjVecC, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem negRealOrthant4_subset_m9InvExtDomain4 :
    negRealOrthant4 ⊆ m9InvExtDomain4 :=
  negRealOrthant4_subset_m8InvExtDomain4.trans m8InvExtDomain4_subset_m9InvExtDomain4

theorem realSpacelikeInv4_subset_m9InvExtDomain4 :
    realSpacelikeInv4 ⊆ m9InvExtDomain4 :=
  realSpacelikeInv4_subset_m8InvExtDomain4.trans m8InvExtDomain4_subset_m9InvExtDomain4

theorem m9InvExtDomain4_gramDet4_ne_zero_of_notMem_pet {W : Fin 6 → ℂ}
    (hW : W ∈ m9InvExtDomain4) (hnot : W ∉ invariantPermutedTube4) :
    gramDet4 W ≠ 0 := by
  rcases hW with (hW | hW) | hW
  · exact m4InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot
  · exact (m9_WCone_diff_PET4_props ⟨hW, hnot⟩).2
  · exact (m9_conj_WCone_diff_PET4_props ⟨hW, hnot⟩).2

theorem tetThreeQuarterPi4_notMem_m9InvExtDomain4 :
    tetThreeQuarterPi4 ∉ m9InvExtDomain4 := by
  have hre : 0 < (tetThreeQuarterPi4 0).re := by
    have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h1 := m7_one_sub_sq_div_two_le_cos (show (0 : ℝ) ≤ Real.pi / 4 by positivity)
    have hcos_lb : (0.5 : ℝ) < Real.cos (Real.pi / 4) := by
      have h2 : (Real.pi / 4) ^ 2 ≤ (3.1416 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hcos34 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    simp only [tetThreeQuarterPi4, Complex.neg_re, Complex.exp_ofReal_mul_I_re, hcos34]
    linarith
  rintro ((hm4 | hcone) | hconj)
  · exact tetThreeQuarterPi4_notMem_m4InvExtDomain4 hm4
  · have hnot_pet : tetThreeQuarterPi4 ∉ invariantPermutedTube4 := fun h =>
      tetThreeQuarterPi4_notMem_m4InvExtDomain4
        (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1 h)
    linarith [(m9_WCone_diff_PET4_props ⟨hcone, hnot_pet⟩).1 0]
  · have hnot_pet : tetThreeQuarterPi4 ∉ invariantPermutedTube4 := fun h =>
      tetThreeQuarterPi4_notMem_m4InvExtDomain4
        (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1 h)
    linarith [(m9_conj_WCone_diff_PET4_props ⟨hconj, hnot_pet⟩).1 0]

theorem m9InvExtDomain4_subset_kw4OuterDomain4 :
    m9InvExtDomain4 ⊆ kw4OuterDomain4 :=
  holomorphicExtensionC_subset_kw4OuterDomain4 isHolomorphicExtensionDomainC_m9InvExtDomain4

theorem m9InvExtDomain4_subset_invariantCutDomain4 :
    m9InvExtDomain4 ⊆ invariantCutDomain4 :=
  m9InvExtDomain4_subset_kw4OuterDomain4.trans kw4OuterDomain4_subset_invariantCutDomain4

theorem m9InvExtDomain4_ssubset_kw4OuterDomain4 : m9InvExtDomain4 ⊂ kw4OuterDomain4 :=
  ⟨m9InvExtDomain4_subset_kw4OuterDomain4, fun h =>
    tetThreeQuarterPi4_notMem_m9InvExtDomain4 (h tetThreeQuarterPi4_mem_kw4OuterDomain4)⟩

end

end QFT
