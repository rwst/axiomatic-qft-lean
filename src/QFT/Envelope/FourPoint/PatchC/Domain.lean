import QFT.Envelope.FourPoint.PatchB
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.FourPoint.PatchC.Soundness

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix
namespace QFT
noncomputable section

private lemma m8_sph_left_b (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hL : u.re ≤ -(71 / 100 : ℝ)) (_h_split : (443 / 1000 : ℝ) ≤ u.im) (_hy_hi : u.im ≤
      (71 / 100 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (621 / 1000 : ℝ)
  · by_cases hs : u.im ≤ (133 / 250 : ℝ)
    · exact ⟨m8_sphC37, m8_sphC37_ok, by
        have harc := m8_arc_bounds_pos (a := (443 / 1000 : ℝ)) (b := (133 / 250 : ℝ)) (t := -u.re)
          (s := u.im) (lo := (4233 / 5000 : ℝ)) (hi := (8967 / 10000 : ℝ))
          (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
          (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
              norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
        norm_num [m8_sphC37, zqValR] at harc ⊢
        refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
    · have hs' : (133 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (72 / 125 : ℝ)
      · exact ⟨m8_sphC38, m8_sphC38_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 250 : ℝ)) (b := (72 / 125 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (8173 / 10000 : ℝ)) (hi := (8469 / 10000 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC38, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
      · have hs' : (72 / 125 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC39, m8_sphC39_ok, by
          have harc := m8_arc_bounds_pos (a := (72 / 125 : ℝ)) (b := (621 / 1000 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (7837 / 10000 : ℝ)) (hi := (511 / 625 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC39, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
  · have hs' : (621 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (133 / 200 : ℝ)
    · by_cases hs : u.im ≤ (643 / 1000 : ℝ)
      · exact ⟨m8_sphC40, m8_sphC40_ok, by
          have harc := m8_arc_bounds_pos (a := (621 / 1000 : ℝ)) (b := (643 / 1000 : ℝ))
            (t := -u.re) (s := u.im) (lo := (7657 / 10000 : ℝ)) (hi := (98 / 125 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC40, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
      · have hs' : (643 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC41, m8_sphC41_ok, by
          have harc := m8_arc_bounds_pos (a := (643 / 1000 : ℝ)) (b := (133 / 200 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (7467 / 10000 : ℝ)) (hi := (383 / 500 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC41, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
    · have hs' : (133 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (687 / 1000 : ℝ)
      · exact ⟨m8_sphC42, m8_sphC42_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 200 : ℝ)) (b := (687 / 1000 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (1453 / 2000 : ℝ)) (hi := (747 / 1000 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC42, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
      · have hs' : (687 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC43, m8_sphC43_ok, by
          have harc := m8_arc_bounds_pos (a := (687 / 1000 : ℝ)) (b := (71 / 100 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (7041 / 10000 : ℝ)) (hi := (1817 / 2500 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC43, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩

private lemma m8_sph_left (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (h1 : u.re ≤ -(71 / 100 : ℝ)) (h2 : -(71 / 100 : ℝ) ≤ u.im) (h3 : u.im ≤ (71 / 100 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (443 / 1000 : ℝ)
  · exact m8_sph_left_a u hnorm_eq h1 h2 hs
  · exact m8_sph_left_b u hnorm_eq h1 (le_of_not_ge hs) h3

private lemma m8_sph_top_a (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hT : (7 / 10 : ℝ) ≤ u.im) (_hx_lo : -(71 / 100 : ℝ) ≤ u.re) (_h_split : u.re ≤ (-89 / 500 :
      ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.re ≤ (-289 / 500 : ℝ)
  · by_cases hs : u.re ≤ (-333 / 500 : ℝ)
    · by_cases hs : u.re ≤ (-86 / 125 : ℝ)
      · exact ⟨m8_sphC13, m8_sphC13_ok, by
          have harc := m8_arc_bounds_pos (a := (-71 / 100 : ℝ)) (b := (-86 / 125 : ℝ)) (t := u.im)
            (s := u.re) (lo := (7041 / 10000 : ℝ)) (hi := (7259 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC13, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (-86 / 125 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC14, m8_sphC14_ok, by
          have harc := m8_arc_bounds_pos (a := (-86 / 125 : ℝ)) (b := (-333 / 500 : ℝ)) (t := u.im)
            (s := u.re) (lo := (907 / 1250 : ℝ)) (hi := (7461 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC14, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
    · have hs' : (-333 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (-311 / 500 : ℝ)
      · exact ⟨m8_sphC15, m8_sphC15_ok, by
          have harc := m8_arc_bounds_pos (a := (-333 / 500 : ℝ)) (b := (-311 / 500 : ℝ)) (t := u.im)
            (s := u.re) (lo := (3729 / 5000 : ℝ)) (hi := (979 / 1250 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC15, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (-311 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC16, m8_sphC16_ok, by
          have harc := m8_arc_bounds_pos (a := (-311 / 500 : ℝ)) (b := (-289 / 500 : ℝ)) (t := u.im)
            (s := u.re) (lo := (7829 / 10000 : ℝ)) (hi := (4081 / 5000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC16, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
  · have hs' : (-289 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
    by_cases hs : u.re ≤ (-111 / 250 : ℝ)
    · by_cases hs : u.re ≤ (-533 / 1000 : ℝ)
      · exact ⟨m8_sphC17, m8_sphC17_ok, by
          have harc := m8_arc_bounds_pos (a := (-289 / 500 : ℝ)) (b := (-533 / 1000 : ℝ))
            (t := u.im) (s := u.re) (lo := (8159 / 10000 : ℝ)) (hi := (8463 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC17, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (-533 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC18, m8_sphC18_ok, by
          have harc := m8_arc_bounds_pos (a := (-533 / 1000 : ℝ)) (b := (-111 / 250 : ℝ))
            (t := u.im) (s := u.re) (lo := (423 / 500 : ℝ)) (hi := (4481 / 5000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC18, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
    · have hs' : (-111 / 250 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (-71 / 200 : ℝ)
      · exact ⟨m8_sphC19, m8_sphC19_ok, by
          have harc := m8_arc_bounds_pos (a := (-111 / 250 : ℝ)) (b := (-71 / 200 : ℝ)) (t := u.im)
            (s := u.re) (lo := (8959 / 10000 : ℝ)) (hi := (187 / 200 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC19, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (-71 / 200 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC20, m8_sphC20_ok, by
          have harc := m8_arc_bounds_pos (a := (-71 / 200 : ℝ)) (b := (-89 / 500 : ℝ)) (t := u.im)
            (s := u.re) (lo := (9347 / 10000 : ℝ)) (hi := (4921 / 5000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC20, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩

private lemma m8_sph_top_b (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hT : (7 / 10 : ℝ) ≤ u.im) (_h_split : (-89 / 500 : ℝ) ≤ u.re) (_hx_hi : u.re ≤ (71 / 100 :
      ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.re ≤ (71 / 200 : ℝ)
  · by_cases hs : u.re ≤ (177 / 1000 : ℝ)
    · by_cases hs : u.re ≤ (0 : ℝ)
      · exact ⟨m8_sphC21, m8_sphC21_ok, by
          have harc := m8_arc_bounds_pos (a := (-89 / 500 : ℝ)) (b := (0 : ℝ)) (t := u.im)
            (s := u.re) (lo := (9839 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC21, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (0 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC22, m8_sphC22_ok, by
          have harc := m8_arc_bounds_pos (a := (0 : ℝ)) (b := (177 / 1000 : ℝ)) (t := u.im)
            (s := u.re) (lo := (9841 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC22, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
    · have hs' : (177 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (133 / 500 : ℝ)
      · exact ⟨m8_sphC23, m8_sphC23_ok, by
          have harc := m8_arc_bounds_pos (a := (177 / 1000 : ℝ)) (b := (133 / 500 : ℝ)) (t := u.im)
            (s := u.re) (lo := (4819 / 5000 : ℝ)) (hi := (2461 / 2500 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC23, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (133 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC24, m8_sphC24_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 500 : ℝ)) (b := (71 / 200 : ℝ)) (t := u.im)
            (s := u.re) (lo := (9347 / 10000 : ℝ)) (hi := (9641 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC24, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
  · have hs' : (71 / 200 : ℝ) ≤ u.re := le_of_not_ge hs
    by_cases hs : u.re ≤ (133 / 250 : ℝ)
    · by_cases hs : u.re ≤ (443 / 1000 : ℝ)
      · exact ⟨m8_sphC25, m8_sphC25_ok, by
          have harc := m8_arc_bounds_pos (a := (71 / 200 : ℝ)) (b := (443 / 1000 : ℝ)) (t := u.im)
            (s := u.re) (lo := (2241 / 2500 : ℝ)) (hi := (187 / 200 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC25, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (443 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC26, m8_sphC26_ok, by
          have harc := m8_arc_bounds_pos (a := (443 / 1000 : ℝ)) (b := (133 / 250 : ℝ)) (t := u.im)
            (s := u.re) (lo := (4233 / 5000 : ℝ)) (hi := (8967 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC26, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
    · have hs' : (133 / 250 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (621 / 1000 : ℝ)
      · exact ⟨m8_sphC27, m8_sphC27_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 250 : ℝ)) (b := (621 / 1000 : ℝ)) (t := u.im)
            (s := u.re) (lo := (7837 / 10000 : ℝ)) (hi := (8469 / 10000 : ℝ))
            (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC27, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
      · have hs' : (621 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        by_cases hs : u.re ≤ (133 / 200 : ℝ)
        · exact ⟨m8_sphC28, m8_sphC28_ok, by
            have harc := m8_arc_bounds_pos (a := (621 / 1000 : ℝ)) (b := (133 / 200 : ℝ))
              (t := u.im) (s := u.re) (lo := (7467 / 10000 : ℝ)) (hi := (98 / 125 : ℝ))
              (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
              (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
            norm_num [m8_sphC28, zqValR] at harc ⊢
            refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩
        · have hs' : (133 / 200 : ℝ) ≤ u.re := le_of_not_ge hs
          exact ⟨m8_sphC29, m8_sphC29_ok, by
            have harc := m8_arc_bounds_pos (a := (133 / 200 : ℝ)) (b := (71 / 100 : ℝ)) (t := u.im)
              (s := u.re) (lo := (7041 / 10000 : ℝ)) (hi := (747 / 1000 : ℝ))
              (by rw [add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ u.im) (by linarith)
              (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
            norm_num [m8_sphC29, zqValR] at harc ⊢
            refine ⟨by linarith, by linarith, by linarith [harc.1], by linarith [harc.2]⟩⟩

private lemma m8_sph_top (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (h1 : (7 / 10 : ℝ) ≤ u.im) (h2 : -(71 / 100 : ℝ) ≤ u.re) (h3 : u.re ≤ (71 / 100 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.re ≤ (-89 / 500 : ℝ)
  · exact m8_sph_top_a u hnorm_eq h1 h2 hs
  · exact m8_sph_top_b u hnorm_eq h1 (le_of_not_ge hs) h3

private lemma m8_sph_bottom_a (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hB : u.im ≤ -(7 / 10 : ℝ)) (_hx_lo : -(71 / 100 : ℝ) ≤ u.re) (_h_split : u.re ≤ (0 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.re ≤ (-71 / 200 : ℝ)
  · by_cases hs : u.re ≤ (-533 / 1000 : ℝ)
    · by_cases hs : u.re ≤ (-311 / 500 : ℝ)
      · exact ⟨m8_sphC44, m8_sphC44_ok, by
          have harc := m8_arc_bounds_pos (a := (-71 / 100 : ℝ)) (b := (-311 / 500 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (7041 / 10000 : ℝ)) (hi := (979 / 1250 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC44, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (-311 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC45, m8_sphC45_ok, by
          have harc := m8_arc_bounds_pos (a := (-311 / 500 : ℝ)) (b := (-533 / 1000 : ℝ))
            (t := -u.im) (s := u.re) (lo := (7829 / 10000 : ℝ)) (hi := (8463 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC45, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
    · have hs' : (-533 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (-111 / 250 : ℝ)
      · exact ⟨m8_sphC46, m8_sphC46_ok, by
          have harc := m8_arc_bounds_pos (a := (-533 / 1000 : ℝ)) (b := (-111 / 250 : ℝ))
            (t := -u.im) (s := u.re) (lo := (423 / 500 : ℝ)) (hi := (4481 / 5000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC46, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (-111 / 250 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC47, m8_sphC47_ok, by
          have harc := m8_arc_bounds_pos (a := (-111 / 250 : ℝ)) (b := (-71 / 200 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (8959 / 10000 : ℝ)) (hi := (187 / 200 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC47, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
  · have hs' : (-71 / 200 : ℝ) ≤ u.re := le_of_not_ge hs
    by_cases hs : u.re ≤ (-89 / 500 : ℝ)
    · by_cases hs : u.re ≤ (-267 / 1000 : ℝ)
      · exact ⟨m8_sphC48, m8_sphC48_ok, by
          have harc := m8_arc_bounds_pos (a := (-71 / 200 : ℝ)) (b := (-267 / 1000 : ℝ))
            (t := -u.im) (s := u.re) (lo := (9347 / 10000 : ℝ)) (hi := (4819 / 5000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC48, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (-267 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC49, m8_sphC49_ok, by
          have harc := m8_arc_bounds_pos (a := (-267 / 1000 : ℝ)) (b := (-89 / 500 : ℝ))
            (t := -u.im) (s := u.re) (lo := (1927 / 2000 : ℝ)) (hi := (4921 / 5000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC49, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
    · have hs' : (-89 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (-89 / 1000 : ℝ)
      · exact ⟨m8_sphC50, m8_sphC50_ok, by
          have harc := m8_arc_bounds_pos (a := (-89 / 500 : ℝ)) (b := (-89 / 1000 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (9839 / 10000 : ℝ)) (hi := (4981 / 5000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC50, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (-89 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC51, m8_sphC51_ok, by
          have harc := m8_arc_bounds_pos (a := (-89 / 1000 : ℝ)) (b := (0 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (9959 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC51, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩

private lemma m8_sph_bottom_b (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hB : u.im ≤ -(7 / 10 : ℝ)) (_h_split : (0 : ℝ) ≤ u.re) (_hx_hi : u.re ≤ (71 / 100 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.re ≤ (71 / 200 : ℝ)
  · by_cases hs : u.re ≤ (177 / 1000 : ℝ)
    · by_cases hs : u.re ≤ (11 / 125 : ℝ)
      · exact ⟨m8_sphC52, m8_sphC52_ok, by
          have harc := m8_arc_bounds_pos (a := (0 : ℝ)) (b := (11 / 125 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (249 / 250 : ℝ)) (hi := (10001 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC52, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (11 / 125 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC53, m8_sphC53_ok, by
          have harc := m8_arc_bounds_pos (a := (11 / 125 : ℝ)) (b := (177 / 1000 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (9841 / 10000 : ℝ)) (hi := (9963 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC53, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
    · have hs' : (177 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (133 / 500 : ℝ)
      · exact ⟨m8_sphC54, m8_sphC54_ok, by
          have harc := m8_arc_bounds_pos (a := (177 / 1000 : ℝ)) (b := (133 / 500 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (4819 / 5000 : ℝ)) (hi := (2461 / 2500 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC54, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (133 / 500 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC55, m8_sphC55_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 500 : ℝ)) (b := (71 / 200 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (9347 / 10000 : ℝ)) (hi := (9641 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC55, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
  · have hs' : (71 / 200 : ℝ) ≤ u.re := le_of_not_ge hs
    by_cases hs : u.re ≤ (133 / 250 : ℝ)
    · by_cases hs : u.re ≤ (443 / 1000 : ℝ)
      · exact ⟨m8_sphC56, m8_sphC56_ok, by
          have harc := m8_arc_bounds_pos (a := (71 / 200 : ℝ)) (b := (443 / 1000 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (2241 / 2500 : ℝ)) (hi := (187 / 200 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC56, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (443 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC57, m8_sphC57_ok, by
          have harc := m8_arc_bounds_pos (a := (443 / 1000 : ℝ)) (b := (133 / 250 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (4233 / 5000 : ℝ)) (hi := (8967 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC57, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
    · have hs' : (133 / 250 : ℝ) ≤ u.re := le_of_not_ge hs
      by_cases hs : u.re ≤ (621 / 1000 : ℝ)
      · exact ⟨m8_sphC58, m8_sphC58_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 250 : ℝ)) (b := (621 / 1000 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (7837 / 10000 : ℝ)) (hi := (8469 / 10000 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC58, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩
      · have hs' : (621 / 1000 : ℝ) ≤ u.re := le_of_not_ge hs
        exact ⟨m8_sphC59, m8_sphC59_ok, by
          have harc := m8_arc_bounds_pos (a := (621 / 1000 : ℝ)) (b := (71 / 100 : ℝ)) (t := -u.im)
            (s := u.re) (lo := (7041 / 10000 : ℝ)) (hi := (98 / 125 : ℝ))
            (by rw [neg_sq, add_comm]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.im) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC59, zqValR] at harc ⊢
          refine ⟨by linarith, by linarith, by linarith [harc.2], by linarith [harc.1]⟩⟩

private lemma m8_sph_bottom (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (h1 : u.im ≤ -(7 / 10 : ℝ)) (h2 : -(71 / 100 : ℝ) ≤ u.re) (h3 : u.re ≤ (71 / 100 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.re ≤ (0 : ℝ)
  · exact m8_sph_bottom_a u hnorm_eq h1 h2 hs
  · exact m8_sph_bottom_b u hnorm_eq h1 (le_of_not_ge hs) h3

private lemma m8_sphere_covered (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  have hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := Metric.mem_sphere.mp hu
    rw [dist_zero_right] at h
    have hsq : ‖u‖ ^ 2 = 1 := by rw [h]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    linarith
  by_cases hR : (71 / 100 : ℝ) ≤ u.re
  · exact m8_sph_right u hnorm_eq hR (by nlinarith) (by nlinarith)
  · by_cases hL : u.re ≤ -(71 / 100 : ℝ)
    · exact m8_sph_left u hnorm_eq hL (by nlinarith) (by nlinarith)
    · have hx_lo : -(71 / 100 : ℝ) ≤ u.re := by linarith
      have hx_hi : u.re ≤ (71 / 100 : ℝ) := by linarith
      by_cases hT : (7 / 10 : ℝ) ≤ u.im
      · exact m8_sph_top u hnorm_eq hT hx_lo hx_hi
      · exact m8_sph_bottom u hnorm_eq (by nlinarith) hx_lo hx_hi

theorem m8_gammaC_s1_zero_closedBall_mem_PET4 :
    ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      m8_gammaC (s1Phase4 0) u ∈ invariantPermutedTube4 := by
  intro u hu
  obtain ⟨c, hc, hx0, hx1, hy0, hy1⟩ := m8_closedBall_covered u hu
  exact (m8_box_cert_sound c false hc u hx0 hx1 hy0 hy1).1

theorem m8_gammaC_s1_sphere_mem_PET4 :
    ∀ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50),
    ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      m8_gammaC (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  intro t ht u hu
  obtain ⟨c, hc, hx0, hx1, hy0, hy1⟩ := m8_sphere_covered u hu
  exact (m8_box_cert_sound c true hc u hx0 hx1 hy0 hy1).2 rfl t ht

lemma m8_contDiff_gammaC :
    ContDiffOn ℂ 1 (Function.uncurry m8_gammaC) (Set.univ ×ˢ Set.univ) := by
  rw [Set.univ_prod_univ]
  refine (contDiff_pi.mpr fun k => ?_).contDiffOn
  change ContDiff ℂ 1 (fun p : (Fin 6 → ℂ) × ℂ => m8_gammaC p.1 p.2 k)
  by_cases hk : k = 1 ∨ k = 5
  · have heq : (fun p : (Fin 6 → ℂ) × ℂ => m8_gammaC p.1 p.2 k) =
        fun p => Complex.exp (zqValC m8_c11_Z * p.2 + zqValC m8_c21_Z * p.2 ^ 2 +
          zqValC m8_c31_Z * p.2 ^ 3) * p.1 k := by
      ext p; simp [m8_gammaC, m8_p1, hk]
    rw [heq]
    fun_prop
  · have heq : (fun p : (Fin 6 → ℂ) × ℂ => m8_gammaC p.1 p.2 k) =
        fun p => Complex.exp (zqValC m8_c10_Z * p.2 + zqValC m8_c20_Z * p.2 ^ 2 +
          zqValC m8_c30_Z * p.2 ^ 3) * p.1 k := by
      ext p; simp [m8_gammaC, m8_p0, hk]
    rw [heq]
    fun_prop

lemma m8_contDiff_gammaB_aux :
    ContDiffOn ℂ 1 (Function.uncurry m7_gammaB) (Set.univ ×ˢ Set.univ) := by
  rw [Set.univ_prod_univ]
  refine (contDiff_pi.mpr fun k => ?_).contDiffOn
  change ContDiff ℂ 1 (fun p : (Fin 6 → ℂ) × ℂ => m7_gammaB p.1 p.2 k)
  by_cases hk : k = 1 ∨ k = 5
  · have heq : (fun p : (Fin 6 → ℂ) × ℂ => m7_gammaB p.1 p.2 k) =
        fun p => Complex.exp (((-23 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) * p.2 +
          (9 / 200 : ℂ) * p.2 ^ 2) * p.1 k := by
      ext p; simp [m7_gammaB, m7_p1, hk]
    rw [heq]
    fun_prop
  · have heq : (fun p : (Fin 6 → ℂ) × ℂ => m7_gammaB p.1 p.2 k) =
        fun p => Complex.exp (((17 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) * p.2 +
          (9 / 200 : ℂ) * p.2 ^ 2) * p.1 k := by
      ext p; simp [m7_gammaB, m7_p0, hk]
    rw [heq]
    fun_prop

private lemma m8_continuous_gammaC : Continuous (Function.uncurry m8_gammaC) :=
  continuousOn_univ.mp (by simpa [Set.univ_prod_univ] using m8_contDiff_gammaC.continuousOn)

private lemma exists_m8_deltaW :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 500 ∧
      (∀ W ∈ Metric.ball (s1Phase4 0) δ, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        m8_gammaC W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50),
        ∀ W ∈ Metric.ball (s1Phase4 t) δ, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m8_gammaC W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 20),
        Metric.ball (s1Phase4 t) δ ⊆ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50),
        ∀ W ∈ Metric.ball (s1Phase4 t) δ, gramDet4 W ≠ 0) := by
  let U_gam : Set ((Fin 6 → ℂ) × ℂ) := Function.uncurry m8_gammaC ⁻¹' invariantPermutedTube4
  have hU_gam_open : IsOpen U_gam := isOpen_invariantPermutedTube4.preimage m8_continuous_gammaC
  let K₁ : Set ((Fin 6 → ℂ) × ℂ) := ({s1Phase4 0} : Set (Fin 6 → ℂ)) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK₁_comp : IsCompact K₁ := isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hK₁_ne : K₁.Nonempty := ⟨(s1Phase4 0, 0), rfl, Metric.mem_closedBall_self zero_le_one⟩
  have hK₁_sub : K₁ ⊆ U_gam := by
    rintro ⟨W, u⟩ ⟨rfl, hu⟩
    exact m8_gammaC_s1_zero_closedBall_mem_PET4 u hu
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := m7_compact_ball_radius hK₁_comp hK₁_ne hU_gam_open hK₁_sub
  let I_C : Set ℝ := Set.Icc 0 (11 * Real.pi / 50)
  let K₂ : Set ((Fin 6 → ℂ) × ℂ) := (s1Phase4 '' I_C) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_Icc.image m7_continuous_s1Phase4).prod (isCompact_sphere 0 1)
  have hK₂_ne : K₂.Nonempty :=
    ⟨(s1Phase4 0, 1), ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, Metric.mem_sphere.mpr (by simp)⟩
  have hK₂_sub : K₂ ⊆ U_gam := by
    rintro ⟨W, u⟩ ⟨⟨t, ht, rfl⟩, hu⟩
    exact m8_gammaC_s1_sphere_mem_PET4 t ht u hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := m7_compact_ball_radius hK₂_comp hK₂_ne hU_gam_open hK₂_sub
  let I_A : Set ℝ := Set.Icc 0 (3 * Real.pi / 20)
  let K₃ : Set (Fin 6 → ℂ) := s1Phase4 '' I_A
  have hK₃_comp : IsCompact K₃ := isCompact_Icc.image m7_continuous_s1Phase4
  have hK₃_ne : K₃.Nonempty := ⟨s1Phase4 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hK₃_sub : K₃ ⊆ invariantPermutedTube4 := by
    rintro _ ⟨t, ht, rfl⟩
    have hcos : (4 / 5 : ℝ) < Real.cos t := by
      have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hcos_lb := m7_one_sub_sq_div_two_le_cos ht.1
      have htsq : t ^ 2 ≤ (3 * 3.1416 / 20) ^ 2 :=
        pow_le_pow_left₀ ht.1 (by linarith [ht.2]) 2
      linarith
    exact s1Phase4_mem_invariantPermutedTube4_of_cos_gt
      (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos]) hcos
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ :=
    m7_compact_ball_radius hK₃_comp hK₃_ne isOpen_invariantPermutedTube4 hK₃_sub
  let K₄ : Set (Fin 6 → ℂ) := s1Phase4 '' I_C
  have hK₄_comp : IsCompact K₄ := isCompact_Icc.image m7_continuous_s1Phase4
  have hK₄_ne : K₄.Nonempty := ⟨s1Phase4 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hU₄_open : IsOpen {W : Fin 6 → ℂ | gramDet4 W ≠ 0} :=
    isOpen_ne.preimage m7_continuous_gramDet4
  have hK₄_sub : K₄ ⊆ {W : Fin 6 → ℂ | gramDet4 W ≠ 0} := by
    rintro _ ⟨t, _, rfl⟩
    exact gramDet4_s1Phase4_ne_zero t
  obtain ⟨δ₄, hδ₄_pos, hδ₄_sub⟩ := m7_compact_ball_radius hK₄_comp hK₄_ne hU₄_open hK₄_sub
  let δ : ℝ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (1 / 1000))))
  have hδ_pos : 0 < δ :=
    lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hδ₃_pos (lt_min hδ₄_pos (by norm_num))))
  refine ⟨δ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) (by norm_num)
  · intro W hW u hu
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have hp : (W, u) ∈ Metric.ball (s1Phase4 0, u) δ₁ := by
      rw [Metric.mem_ball] at hW ⊢
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hW.trans_le hδ_le) hδ₁_pos
    have hmem : (W, u) ∈ U_gam := hδ₁_sub (s1Phase4 0, u) ⟨rfl, hu⟩ hp
    exact hmem
  · intro t ht W hW u hu
    have hδ_le : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hp : (W, u) ∈ Metric.ball (s1Phase4 t, u) δ₂ := by
      rw [Metric.mem_ball] at hW ⊢
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hW.trans_le hδ_le) hδ₂_pos
    have hmem : (W, u) ∈ U_gam := hδ₂_sub (s1Phase4 t, u) ⟨⟨t, ht, rfl⟩, hu⟩ hp
    exact hmem
  · intro t ht W hW
    have hδ_le : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact hδ₃_sub (s1Phase4 t) ⟨t, ht, rfl⟩ (Metric.ball_subset_ball hδ_le hW)
  · intro t ht W hW
    have hδ_le : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    exact hδ₄_sub (s1Phase4 t) ⟨t, ht, rfl⟩ (Metric.ball_subset_ball hδ_le hW)

def m8_deltaW : ℝ := Classical.choose exists_m8_deltaW

lemma m8_deltaW_spec :
    0 < m8_deltaW ∧ m8_deltaW < 1 / 500 ∧
      (∀ W ∈ Metric.ball (s1Phase4 0) m8_deltaW, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        m8_gammaC W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50),
        ∀ W ∈ Metric.ball (s1Phase4 t) m8_deltaW, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m8_gammaC W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 20),
        Metric.ball (s1Phase4 t) m8_deltaW ⊆ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50),
        ∀ W ∈ Metric.ball (s1Phase4 t) m8_deltaW, gramDet4 W ≠ 0) :=
  Classical.choose_spec exists_m8_deltaW

def m8_WBase_new : Set (Fin 6 → ℂ) :=
  ⋃ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50), Metric.ball (s1Phase4 t) m8_deltaW

def m8_WCone_new : Set (Fin 6 → ℂ) :=
  ⋃ c ∈ Set.Ioi (0 : ℝ), (fun W : Fin 6 → ℂ => (c : ℂ) • W) '' m8_WBase_new

def m8_WCone : Set (Fin 6 → ℂ) := m7_WCone ∪ m8_WCone_new

lemma isOpen_m8_WBase_new : IsOpen m8_WBase_new :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

lemma s1Phase4_mem_m8_WBase_new {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50)) :
    s1Phase4 t ∈ m8_WBase_new :=
  Set.mem_biUnion ht (Metric.mem_ball_self m8_deltaW_spec.1)

private lemma m8_WBase_new_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WBase_new) : permInv4 π W ∈ m8_WBase_new := by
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

private lemma isConnected_m8_WBase_new : IsConnected m8_WBase_new := by
  have hx₀ : s1Phase4 0 ∈ m8_WBase_new := s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩
  refine ⟨⟨s1Phase4 0, hx₀⟩, m7_isPreconnected_of_point_cover hx₀ fun W hW => ?_⟩
  obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hW
  refine ⟨Metric.ball (s1Phase4 t) m8_deltaW ∪ s1Phase4 '' Set.Icc 0 (11 * Real.pi / 50),
    Set.union_subset (fun _ hz => Set.mem_biUnion ht hz)
      (fun _ ⟨s, hs, hse⟩ => hse ▸ s1Phase4_mem_m8_WBase_new hs),
    Or.inl hball, Or.inr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
  exact (convex_ball (s1Phase4 t) m8_deltaW).isPreconnected.union'
    ⟨s1Phase4 t, Metric.mem_ball_self m8_deltaW_spec.1, ⟨t, ht, rfl⟩⟩
    (isPreconnected_Icc.image s1Phase4 m7_continuous_s1Phase4.continuousOn)

lemma m8_WBase_new_subset_m8_WCone_new : m8_WBase_new ⊆ m8_WCone_new := fun W hW =>
  Set.mem_biUnion (Set.mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) ⟨W, hW, by simp⟩

lemma isOpen_m8_WCone_new : IsOpen m8_WCone_new := by
  refine isOpen_biUnion fun c (hc : 0 < c) => ?_
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsmul : ((fun W : Fin 6 → ℂ => (c : ℂ) • W) '' m8_WBase_new) =
      (fun W : Fin 6 → ℂ => (c : ℂ)⁻¹ • W) ⁻¹' m8_WBase_new := by
    ext W
    constructor
    · rintro ⟨V, hV, rfl⟩
      change (c : ℂ)⁻¹ • (c : ℂ) • V ∈ m8_WBase_new
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    · intro hW
      refine ⟨(c : ℂ)⁻¹ • W, hW, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  rw [hsmul]
  exact isOpen_m8_WBase_new.preimage (continuous_id.const_smul (c : ℂ)⁻¹)

private lemma m8_WCone_new_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WCone_new) : permInv4 π W ∈ m8_WCone_new := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion hc ⟨permInv4 π V, m8_WBase_new_perm_invariant π hV, ?_⟩
  ext k; rfl

private lemma m8_WCone_new_scale_invariant {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WCone_new) : (r : ℂ) • W ∈ m8_WCone_new := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion (mul_pos hr hc) ⟨V, hV, ?_⟩
  change (((r * c : ℝ) : ℂ) • V) = (r : ℂ) • ((c : ℂ) • V)
  rw [smul_smul, Complex.ofReal_mul]

lemma m8_WCone_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WCone) : permInv4 π W ∈ m8_WCone := by
  rcases hW with h | h
  · exact Or.inl (m7_WCone_perm_invariant π h)
  · exact Or.inr (m8_WCone_new_perm_invariant π h)

lemma m8_WCone_scale_invariant {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WCone) : (r : ℂ) • W ∈ m8_WCone := by
  rcases hW with h | h
  · exact Or.inl (m7_WCone_scale_invariant hr h)
  · exact Or.inr (m8_WCone_new_scale_invariant hr h)

lemma isConnected_m8_WCone_new : IsConnected m8_WCone_new := by
  have hx₀ : s1Phase4 0 ∈ m8_WCone_new :=
    m8_WBase_new_subset_m8_WCone_new (s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩)
  refine ⟨⟨s1Phase4 0, hx₀⟩, m7_isPreconnected_of_point_cover hx₀ fun W hW => ?_⟩
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  let ray : Set (Fin 6 → ℂ) := (fun r : ℝ => (r : ℂ) • s1Phase4 0) '' Set.Ioi 0
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ioi.image _ ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
  have hray_sub : ray ⊆ m8_WCone_new := by
    rintro _ ⟨r, hr, rfl⟩
    exact Set.mem_biUnion hr ⟨s1Phase4 0, s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩, rfl⟩
  let S_c : Set (Fin 6 → ℂ) := (fun U : Fin 6 → ℂ => (c : ℂ) • U) '' m8_WBase_new
  have hscaled_pre : IsPreconnected S_c :=
    isConnected_m8_WBase_new.isPreconnected.image _ (continuous_id.const_smul (c : ℂ)).continuousOn
  have hscaled_sub : S_c ⊆ m8_WCone_new := fun _ hx => Set.mem_biUnion hc hx
  refine ⟨S_c ∪ ray, Set.union_subset hscaled_sub hray_sub,
    Or.inl ⟨V, hV, rfl⟩, Or.inr ⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  exact hscaled_pre.union'
    ⟨(c : ℂ) • s1Phase4 0, ⟨s1Phase4 0, s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩, rfl⟩,
      ⟨c, hc, rfl⟩⟩
    hray_pre

private lemma isPreconnected_m8_WBase_new_inter_PET4 :
    IsPreconnected (m8_WBase_new ∩ invariantPermutedTube4) := by
  have h0_mem : s1Phase4 0 ∈ m8_WBase_new ∩ invariantPermutedTube4 :=
    ⟨s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩,
      m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m8_deltaW_spec.1)⟩
  refine m7_isPreconnected_of_point_cover h0_mem fun W ⟨hW_base, hW_pet⟩ => ?_
  obtain ⟨t, ht, hW_ball⟩ := Set.mem_iUnion₂.mp hW_base
  by_cases ht_le : t ≤ 3 * Real.pi / 20
  · refine ⟨Metric.ball (s1Phase4 t) m8_deltaW ∪ s1Phase4 '' Set.Icc 0 (3 * Real.pi / 20),
      Set.union_subset
        (fun V hV => ⟨Set.mem_biUnion ht hV, m8_deltaW_spec.2.2.2.2.1 t ⟨ht.1, ht_le⟩ hV⟩)
        (fun _ ⟨s, hs, hse⟩ => hse ▸ ⟨s1Phase4_mem_m8_WBase_new ⟨hs.1, hs.2.trans
          (by linarith [Real.pi_pos])⟩,
            m8_deltaW_spec.2.2.2.2.1 s hs (Metric.mem_ball_self m8_deltaW_spec.1)⟩),
      Or.inl hW_ball, Or.inr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
    exact (convex_ball (s1Phase4 t) m8_deltaW).isPreconnected.union'
      ⟨s1Phase4 t, Metric.mem_ball_self m8_deltaW_spec.1, ⟨t, ⟨ht.1, ht_le⟩, rfl⟩⟩
      (isPreconnected_Icc.image s1Phase4 m7_continuous_s1Phase4.continuousOn)
  · have ht_lo : 3 * Real.pi / 20 ≤ t := le_of_not_ge ht_le
    have ht_hi : t ≤ 11 * Real.pi / 50 := ht.2
    have hW_ball_500 : dist W (s1Phase4 t) < 1 / 500 :=
      (Metric.mem_ball.mp hW_ball).trans m8_deltaW_spec.2.1
    let arc : Set (Fin 6 → ℂ) :=
      (fun s : ℝ => Complex.exp (-((s : ℂ) * Complex.I)) • W) '' Set.Icc 0 t
    have harc_cont : Continuous (fun s : ℝ => Complex.exp (-((s : ℂ) * Complex.I)) • W) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg).smul
        continuous_const
    have harc_pre : IsPreconnected arc := isPreconnected_Icc.image _ harc_cont.continuousOn
    have hrot_ball : ∀ s ∈ Set.Icc 0 t,
        Complex.exp (-((s : ℂ) * Complex.I)) • W ∈ Metric.ball (s1Phase4 (t - s)) m8_deltaW := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm] at hW_ball ⊢
      have hs1_rot : Complex.exp (-((s : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 (t - s) := by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
        rw [mul_neg, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [← hs1_rot, ← smul_sub, norm_smul]
      have hnorm1 : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-s)
      rwa [hnorm1, one_mul]
    have harc_sub : arc ⊆ m8_WBase_new ∩ invariantPermutedTube4 := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨Set.mem_biUnion ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ (hrot_ball s hs), ?_⟩
      exact s1Phase4_ball_phase_retract_mem_PET4 ht_lo ht_hi hW_ball_500 hW_pet s hs
    have hball0_sub : Metric.ball (s1Phase4 0) m8_deltaW ⊆ m8_WBase_new ∩ invariantPermutedTube4 :=
      fun V hV => ⟨Set.mem_biUnion ⟨le_rfl, by positivity⟩ hV,
        m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
    refine ⟨arc ∪ Metric.ball (s1Phase4 0) m8_deltaW, Set.union_subset harc_sub hball0_sub,
      Or.inl ⟨0, ⟨le_rfl, ht.1⟩, by simp⟩, Or.inr (Metric.mem_ball_self m8_deltaW_spec.1), ?_⟩
    exact harc_pre.union'
      ⟨Complex.exp (-((t : ℂ) * Complex.I)) • W, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩,
        by simpa [sub_self] using hrot_ball t ⟨ht.1, le_rfl⟩⟩
      (convex_ball (s1Phase4 0) m8_deltaW).isPreconnected

lemma isPreconnected_m8_WCone_new_inter_PET4 :
    IsPreconnected (m8_WCone_new ∩ invariantPermutedTube4) := by
  have h0_mem : s1Phase4 0 ∈ m8_WCone_new ∩ invariantPermutedTube4 :=
    ⟨m8_WBase_new_subset_m8_WCone_new (s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩),
      m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m8_deltaW_spec.1)⟩
  refine m7_isPreconnected_of_point_cover h0_mem fun W ⟨hW_cone, hW_pet⟩ => ?_
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW_cone
  have hc_pos : 0 < c := hc
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hV_pet : V ∈ invariantPermutedTube4 := by
    have hinv := invariantPermutedTube4_pos_smul (inv_pos.mpr hc_pos) hW_pet
    rwa [Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
  let S_c : Set (Fin 6 → ℂ) :=
    (fun U : Fin 6 → ℂ => (c : ℂ) • U) '' (m8_WBase_new ∩ invariantPermutedTube4)
  have hSc_pre : IsPreconnected S_c :=
    isPreconnected_m8_WBase_new_inter_PET4.image _ (continuous_id.const_smul (c : ℂ)).continuousOn
  have hSc_sub : S_c ⊆ m8_WCone_new ∩ invariantPermutedTube4 := by
    rintro _ ⟨U, ⟨hU_b, hU_p⟩, rfl⟩
    exact ⟨Set.mem_biUnion hc ⟨U, hU_b, rfl⟩, invariantPermutedTube4_pos_smul hc hU_p⟩
  let ray : Set (Fin 6 → ℂ) := (fun r : ℝ => (r : ℂ) • s1Phase4 0) '' Set.Ioi 0
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ioi.image _ ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
  have hray_sub : ray ⊆ m8_WCone_new ∩ invariantPermutedTube4 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨Set.mem_biUnion hr ⟨s1Phase4 0, s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩, rfl⟩,
      invariantPermutedTube4_pos_smul hr h0_mem.2⟩
  refine ⟨S_c ∪ ray, Set.union_subset hSc_sub hray_sub,
    Or.inl ⟨V, ⟨hV, hV_pet⟩, rfl⟩, Or.inr ⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  exact hSc_pre.union'
    ⟨(c : ℂ) • s1Phase4 0,
      ⟨s1Phase4 0, ⟨s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩, h0_mem.2⟩, rfl⟩,
      ⟨c, hc, rfl⟩⟩
    hray_pre

private lemma isHolomorphicExtensionDomainC_PET4_union_m8_WCone :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 (invariantPermutedTube4 ∪ m8_WCone) := by
  let B7 : Set (Fin 6 → ℂ) := Metric.ball (s1Phase4 0) m7_deltaW
  let B8 : Set (Fin 6 → ℂ) := Metric.ball (s1Phase4 0) m8_deltaW
  let P : Bool → HartogsPatchDataC 6 invariantPermutedTube4
    | false =>
      { W := m7_WCone
        W' := m7_WCone
        B₀ := B7
        U_z := Set.univ
        U_u := Set.univ
        γ := m7_gammaB
        hW_open := isOpen_m7_WCone
        hW_conn := isConnected_m7_WCone
        h_inter_pre := isPreconnected_m7_WCone_inter_PET4
        hB₀_open := Metric.isOpen_ball
        hB₀_ne := ⟨s1Phase4 0, Metric.mem_ball_self m7_deltaW_spec.1⟩
        hB₀_sub := fun V hV => ⟨m7_WBase_subset_m7_WCone (Set.mem_biUnion ⟨le_rfl, by
          positivity⟩ hV),
          m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
        hUz_open := isOpen_univ
        hUu_open := isOpen_univ
        hW_sub := Set.subset_univ _
        hcb_sub := Set.subset_univ _
        hγ := m8_contDiff_gammaB_aux
        hγ0 := fun W _ => m7_gammaB_zero W
        h_sphere := by
          intro W hW u hu
          obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
          obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
          rw [m7_gammaB_smul]
          exact invariantPermutedTube4_pos_smul hc (m7_deltaW_spec.2.2.2.1 t ht V hV_ball u hu)
        h_closed := fun W hW u hu => m7_deltaW_spec.2.2.1 W hW u hu
        hW'_open := isOpen_m7_WCone
        hW'_sub := Set.Subset.rfl }
    | true =>
      { W := m8_WCone_new
        W' := m8_WCone_new
        B₀ := B8
        U_z := Set.univ
        U_u := Set.univ
        γ := m8_gammaC
        hW_open := isOpen_m8_WCone_new
        hW_conn := isConnected_m8_WCone_new
        h_inter_pre := isPreconnected_m8_WCone_new_inter_PET4
        hB₀_open := Metric.isOpen_ball
        hB₀_ne := ⟨s1Phase4 0, Metric.mem_ball_self m8_deltaW_spec.1⟩
        hB₀_sub := fun V hV => ⟨m8_WBase_new_subset_m8_WCone_new (Set.mem_biUnion ⟨le_rfl, by
          positivity⟩ hV),
          m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
        hUz_open := isOpen_univ
        hUu_open := isOpen_univ
        hW_sub := Set.subset_univ _
        hcb_sub := Set.subset_univ _
        hγ := m8_contDiff_gammaC
        hγ0 := fun W _ => m8_gammaC_zero W
        h_sphere := by
          intro W hW u hu
          obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
          obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
          rw [m8_gammaC_smul]
          exact invariantPermutedTube4_pos_smul hc (m8_deltaW_spec.2.2.2.1 t ht V hV_ball u hu)
        h_closed := fun W hW u hu => m8_deltaW_spec.2.2.1 W hW u hu
        hW'_open := isOpen_m8_WCone_new
        hW'_sub := Set.Subset.rfl }
  have hunion : (invariantPermutedTube4 ∪ ⋃ i : Bool,
    (P i).W') = invariantPermutedTube4 ∪ m8_WCone := by
    ext W
    simp [P, m8_WCone, Bool.exists_bool]
  rw [← hunion]
  refine isHolomorphicExtensionDomainC_simultaneous_patches isOpen_invariantPermutedTube4 P ?_ ?_
  · have hx0_p : s1Phase4 0 ∈ invariantPermutedTube4 :=
      m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m7_deltaW_spec.1)
    have hx0_7 : s1Phase4 0 ∈ m7_WCone :=
      m7_WBase_subset_m7_WCone (s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩)
    have hx0_8 : s1Phase4 0 ∈ m8_WCone_new :=
      m8_WBase_new_subset_m8_WCone_new (s1Phase4_mem_m8_WBase_new ⟨le_rfl, by positivity⟩)
    have hΩ1 : IsConnected (invariantPermutedTube4 ∪ m7_WCone) :=
      ⟨⟨s1Phase4 0, Or.inl hx0_p⟩,
        isConnected_invariantPermutedTube4.isPreconnected.union'
          ⟨s1Phase4 0, hx0_p, hx0_7⟩ isConnected_m7_WCone.isPreconnected⟩
    have hΩ2 : IsConnected ((invariantPermutedTube4 ∪ m7_WCone) ∪ m8_WCone_new) :=
      ⟨⟨s1Phase4 0, Or.inl (Or.inl hx0_p)⟩,
        hΩ1.isPreconnected.union'
          ⟨s1Phase4 0, Or.inl hx0_p, hx0_8⟩ isConnected_m8_WCone_new.isPreconnected⟩
    convert hΩ2 using 1
    ext W
    simp [P, Bool.exists_bool]
    tauto
  · intro i j x ⟨hxi, hxj⟩
    have hdecomp : ∀ b : Bool, x ∈ (P b).W →
        ∃ (c t : ℝ) (V : Fin 6 → ℂ), 0 < c ∧ 0 ≤ t ∧ x = (c : ℂ) • V ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t,
            Complex.exp (-((s : ℂ) * Complex.I)) • x ∈ (P b).W) ∧
          (Complex.exp (-((t : ℂ) * Complex.I)) • x ∈ invariantPermutedTube4) := by
      intro b hx
      cases b with
      | false =>
        obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hV
        refine ⟨c, t, V, hc, ht.1, rfl, ?_, ?_⟩
        · intro s hs
          refine Set.mem_biUnion hc ⟨Complex.exp (-((s : ℂ) * Complex.I)) • V, ?_, ?_⟩
          · refine Set.mem_biUnion (x := t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ ?_
            rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
            have hs1_rot : Complex.exp (-((s : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 (t - s) :=
              by
              ext k; simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
              rw [mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [← hs1_rot, ← smul_sub, norm_smul]
            have hnorm1 : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
              rw [show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I (-s)
            rwa [hnorm1, one_mul]
          · ext k; simp [smul_eq_mul]; ring
        · have hrot0 : Complex.exp (-((t : ℂ) *
            Complex.I)) • V ∈ Metric.ball (s1Phase4 0) m7_deltaW := by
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
          exact invariantPermutedTube4_pos_smul hc
            (m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hrot0)
      | true =>
        obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hV
        refine ⟨c, t, V, hc, ht.1, rfl, ?_, ?_⟩
        · intro s hs
          refine Set.mem_biUnion hc ⟨Complex.exp (-((s : ℂ) * Complex.I)) • V, ?_, ?_⟩
          · refine Set.mem_biUnion (x := t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ ?_
            rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
            have hs1_rot : Complex.exp (-((s : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 (t - s) :=
              by
              ext k; simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
              rw [mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [← hs1_rot, ← smul_sub, norm_smul]
            have hnorm1 : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
              rw [show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I (-s)
            rwa [hnorm1, one_mul]
          · ext k; simp [smul_eq_mul]; ring
        · have hrot0 : Complex.exp (-((t : ℂ) *
            Complex.I)) • V ∈ Metric.ball (s1Phase4 0) m8_deltaW := by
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
          exact invariantPermutedTube4_pos_smul hc
            (m8_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hrot0)
    obtain ⟨_, t₁, _, _, ht₁0, _, hrot₁, hpet₁⟩ := hdecomp i (P i |>.hW'_sub hxi)
    obtain ⟨_, t₂, _, _, ht₂0, _, hrot₂, hpet₂⟩ := hdecomp j (P j |>.hW'_sub hxj)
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

private lemma isHolomorphicExtensionDomainC_PET4_union_conj_m8_WCone :
    IsHolomorphicExtensionDomainC invariantPermutedTube4
      (invariantPermutedTube4 ∪ conjInv4 '' m8_WCone) := by
  have h_eq : invariantPermutedTube4 ∪ conjInv4 '' m8_WCone =
      conjInv4 '' (invariantPermutedTube4 ∪ m8_WCone) := by
    rw [Set.image_union]
    congr 1
    ext W
    constructor
    · intro hW
      exact ⟨conjInv4 W, invariantPermutedTube4_conj_invariant hW, conjInv4_conjInv4 W⟩
    · rintro ⟨V, hV, rfl⟩
      exact invariantPermutedTube4_conj_invariant hV
  rw [h_eq]
  exact isHolomorphicExtensionDomainC_conjInv4 isOpen_invariantPermutedTube4
    (fun _ hW => invariantPermutedTube4_conj_invariant hW)
    isHolomorphicExtensionDomainC_PET4_union_m8_WCone

lemma m8_WCone_new_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WCone_new \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ (W k).im < 0 ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im| ∧ |(W k).im| < |(W k).re|) ∧
    gramDet4 W ≠ 0 := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW.1
  obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
  have ht_gt : 3 * Real.pi / 20 < t := by
    by_contra hle
    exact hW.2 (invariantPermutedTube4_pos_smul hc
      (m8_deltaW_spec.2.2.2.2.1 t ⟨ht.1, le_of_not_gt hle⟩ hV_ball))
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have ht_lo : (0.4712 : ℝ) ≤ t := by linarith
  have ht_hi : t ≤ (0.6912 : ℝ) := by linarith [ht.2]
  have hcos_lb : (0.76 : ℝ) < Real.cos t := by
    have h1 := m7_one_sub_sq_div_two_le_cos ht.1
    have h2 : t ^ 2 ≤ (0.6912 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 ht_hi 2
    linarith
  have hcos_ub : Real.cos t < (0.897 : ℝ) := by
    have hsin2 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ t / 2 by linarith)
    have h2_lo : (0.2356 : ℝ) ≤ t / 2 := by linarith
    have h2_ub : (t / 2) ^ 3 ≤ (0.3456 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hs_lb : (0.228 : ℝ) < Real.sin (t / 2) := by linarith
    have hsin_sq : (0.228 : ℝ) ^ 2 < Real.sin (t / 2) ^ 2 := by nlinarith
    have hd := Real.cos_two_mul' (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at hd
    linarith
  have hsin_lb : (0.415 : ℝ) < Real.sin t := by
    have h1 := m7_sub_cube_div_six_le_sin ht.1
    have h3 : t ^ 3 ≤ (0.6912 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht_hi 3
    linarith
  have hsin_ub : Real.sin t < (0.651 : ℝ) := by
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hV_prop : ∀ k : Fin 6, (V k).re < 0 ∧ (V k).im < 0 ∧
      (1 / 8 : ℝ) * |(V k).re| < |(V k).im| ∧ |(V k).im| < |(V k).re| := by
    intro k
    have hk_norm : ‖(V - s1Phase4 t) k‖ < 1 / 500 := by
      have h1 : ‖(V - s1Phase4 t) k‖ ≤ ‖V - s1Phase4 t‖ := norm_le_pi_norm (V - s1Phase4 t) k
      have h2 : ‖V - s1Phase4 t‖ < m8_deltaW := by simpa [dist_eq_norm] using hV_ball
      exact h1.trans_lt (h2.trans m8_deltaW_spec.2.1)
    have hre_err := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hk_norm)
    have him_err := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hk_norm)
    have hs1_re : (s1Phase4 t k).re = -Real.cos t := by simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
    have hs1_im : (s1Phase4 t k).im = -Real.sin t := by simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, hs1_re, hs1_im] at hre_err him_err
    have hre_lt : (V k).re < -(0.758 : ℝ) := by linarith [hre_err.2]
    have hre_gt : -(0.899 : ℝ) < (V k).re := by linarith [hre_err.1]
    have him_lt : (V k).im < -(0.413 : ℝ) := by linarith [him_err.2]
    have him_gt : -(0.653 : ℝ) < (V k).im := by linarith [him_err.1]
    have hre_neg : (V k).re < 0 := by linarith
    have him_neg : (V k).im < 0 := by linarith
    rw [abs_of_neg hre_neg, abs_of_neg him_neg]
    exact ⟨hre_neg, him_neg, by linarith, by linarith⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨hre, him, h1, h2⟩ := hV_prop k
    rw [abs_of_neg hre, abs_of_neg him] at h1 h2
    have hre_c : (((c : ℝ) : ℂ) • V) k = (c : ℂ) * V k := rfl
    have hre_val : ((((c : ℝ) : ℂ) • V) k).re = c * (V k).re := by simp [hre_c]
    have him_val : ((((c : ℝ) : ℂ) • V) k).im = c * (V k).im := by simp [hre_c]
    rw [hre_val, him_val]
    have hcre : c * (V k).re < 0 := mul_neg_of_pos_of_neg hc hre
    have hcim : c * (V k).im < 0 := mul_neg_of_pos_of_neg hc him
    rw [abs_of_neg hcre, abs_of_neg hcim]
    exact ⟨hcre, hcim, by nlinarith, by nlinarith⟩
  · rw [gramDet4_smul]
    exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc.ne'))
      (m8_deltaW_spec.2.2.2.2.2 t ht V hV_ball)

lemma m8_WCone_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ m8_WCone \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ (W k).im < 0 ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im| ∧ |(W k).im| < |(W k).re|) ∧
    gramDet4 W ≠ 0 := by
  rcases hW.1 with h7 | h8
  · exact m7_WCone_diff_PET4_props ⟨h7, hW.2⟩
  · exact m8_WCone_new_diff_PET4_props ⟨h8, hW.2⟩

lemma m8_conj_WCone_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ conjInv4 '' m8_WCone \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ 0 < (W k).im ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im| ∧ |(W k).im| < |(W k).re|) ∧
    gramDet4 W ≠ 0 := by
  obtain ⟨V, hV_cone, rfl⟩ := hW.1
  have hV_not_pet : V ∉ invariantPermutedTube4 := fun h =>
    hW.2 (invariantPermutedTube4_conj_invariant h)
  obtain ⟨hV_p, hV_det⟩ := m8_WCone_diff_PET4_props ⟨hV_cone, hV_not_pet⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨hre, him, h1, h2⟩ := hV_p k
    have hcre : (conjInv4 V k).re = (V k).re := by simp [conjInv4, conjVecC]
    have hcim : (conjInv4 V k).im = -(V k).im := by simp [conjInv4, conjVecC]
    rw [hcre, hcim, abs_neg]
    exact ⟨hre, by linarith, h1, h2⟩
  · rw [gramDet4_conjInv4]
    exact star_ne_zero.mpr hV_det

def m8InvExtDomain4 : Set (Fin 6 → ℂ) :=
  (m4InvExtDomain4 ∪ m8_WCone) ∪ conjInv4 '' m8_WCone

def m8ConfigExtDomain4 : Set (Fin 4 → Fin 4 → ℂ) :=
  invariantMap4 ⁻¹' m8InvExtDomain4

private lemma m8_WCone_disj_m4_diff_PET4 :
    Disjoint m8_WCone (m4InvExtDomain4 \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  intro W hW_cone hW_m4
  obtain ⟨hW_p, _⟩ := m8_WCone_diff_PET4_props ⟨hW_cone, hW_m4.2⟩
  rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm hW_m4 with ⟨hcone, -⟩ | ⟨k, hk⟩
  · exact absurd (hW_p 0).2.2.1 (not_lt.mpr (hcone 0).2.le)
  · exact absurd (hW_p k).2.2.2 (not_lt.mpr hk.le)

private lemma m8_conj_WCone_disj_m4WCone_diff_PET4 :
    Disjoint (conjInv4 '' m8_WCone) ((m4InvExtDomain4 ∪ m8_WCone) \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  intro W hW_conj hW_m4c
  obtain ⟨hW_p, _⟩ := m8_conj_WCone_diff_PET4_props ⟨hW_conj, hW_m4c.2⟩
  rcases hW_m4c.1 with hW_m4 | hW_cone
  · rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm ⟨hW_m4, hW_m4c.2⟩ with ⟨hcone, -⟩ | ⟨k, hk⟩
    · exact absurd (hW_p 0).2.2.1 (not_lt.mpr (hcone 0).2.le)
    · exact absurd (hW_p k).2.2.2 (not_lt.mpr hk.le)
  · obtain ⟨hW_p2, _⟩ := m8_WCone_diff_PET4_props ⟨hW_cone, hW_m4c.2⟩
    linarith [(hW_p 0).2.1, (hW_p2 0).2.1]

theorem isHolomorphicExtensionDomainC_m8InvExtDomain4 :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m8InvExtDomain4 := by
  have hstep1 : IsHolomorphicExtensionDomainC m4InvExtDomain4 (m4InvExtDomain4 ∪ m8_WCone) :=
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      isOpen_m4InvExtDomain4 isConnected_m4InvExtDomain4
      isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1
      m8_WCone_disj_m4_diff_PET4
      isHolomorphicExtensionDomainC_PET4_union_m8_WCone
  have hstep2 : IsHolomorphicExtensionDomainC (m4InvExtDomain4 ∪ m8_WCone) m8InvExtDomain4 :=
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      hstep1.1 hstep1.2.1
      (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1.trans Set.subset_union_left)
      m8_conj_WCone_disj_m4WCone_diff_PET4
      isHolomorphicExtensionDomainC_PET4_union_conj_m8_WCone
  exact isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_m4InvExtDomain4
    (isHolomorphicExtensionDomainC_trans hstep1 hstep2)

theorem isOpen_m8InvExtDomain4 : IsOpen m8InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m8InvExtDomain4.1

theorem isConnected_m8InvExtDomain4 : IsConnected m8InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m8InvExtDomain4.2.1

theorem m4InvExtDomain4_subset_m8InvExtDomain4 : m4InvExtDomain4 ⊆ m8InvExtDomain4 :=
  fun _ h => Or.inl (Or.inl h)

theorem m7InvExtDomain4_subset_m8InvExtDomain4 : m7InvExtDomain4 ⊆ m8InvExtDomain4 := by
  rintro W ((hm4 | h7) | ⟨V, hV, rfl⟩)
  · exact Or.inl (Or.inl hm4)
  · exact Or.inl (Or.inr (Or.inl h7))
  · exact Or.inr ⟨V, Or.inl hV, rfl⟩

theorem s1Phase4_11pi50_mem_m8InvExtDomain4 :
    s1Phase4 (11 * Real.pi / 50) ∈ m8InvExtDomain4 :=
  Or.inl (Or.inr (Or.inr (m8_WBase_new_subset_m8_WCone_new
    (s1Phase4_mem_m8_WBase_new ⟨by positivity, le_rfl⟩))))

theorem s1Phase4_neg_11pi50_mem_m8InvExtDomain4 :
    s1Phase4 (-(11 * Real.pi / 50)) ∈ m8InvExtDomain4 := by
  rw [← s1Phase4_conjInv4]
  exact Or.inr ⟨s1Phase4 (11 * Real.pi / 50),
    Or.inr (m8_WBase_new_subset_m8_WCone_new (s1Phase4_mem_m8_WBase_new ⟨by positivity, le_rfl⟩)),
      rfl⟩

theorem s1Phase4_11pi50_notMem_closure_PET4 :
    s1Phase4 (11 * Real.pi / 50) ∉ closure invariantPermutedTube4 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have ht_lo : (0.6911 : ℝ) ≤ 11 * Real.pi / 50 := by linarith
  have hsin2 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ (11 * Real.pi / 50) / 2 by positivity)
  have h2_lo : (0.3455 : ℝ) ≤ (11 * Real.pi / 50) / 2 := by linarith
  have h2_ub : ((11 * Real.pi / 50) / 2) ^ 3 ≤ (0.35 : ℝ) ^ 3 := by
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hs_lb : (0.338 : ℝ) < Real.sin ((11 * Real.pi / 50) / 2) := by linarith
  have hsin_sq : (0.338 : ℝ) ^ 2 < Real.sin ((11 * Real.pi / 50) / 2) ^ 2 := by nlinarith
  have hd := Real.cos_two_mul' ((11 * Real.pi / 50) / 2)
  have hsc := Real.sin_sq_add_cos_sq ((11 * Real.pi / 50) / 2)
  have h2 : 2 * ((11 * Real.pi / 50) / 2) = 11 * Real.pi / 50 := by ring
  rw [h2] at hd
  have hcos_lt : Real.cos (11 * Real.pi / 50) < (4 / 5 : ℝ) := by linarith
  exact s1Phase4_notMem_closure_PET4_of_cos_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hcos_lt

private lemma s1Phase4_11pi50_notMem_PET4 :
    s1Phase4 (11 * Real.pi / 50) ∉ invariantPermutedTube4 :=
  fun h => s1Phase4_11pi50_notMem_closure_PET4 (subset_closure h)

theorem s1Phase4_11pi50_notMem_m7InvExtDomain4 :
    s1Phase4 (11 * Real.pi / 50) ∉ m7InvExtDomain4 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let t8 : ℝ := 11 * Real.pi / 50
  have ht8_lo : (0.6911 : ℝ) ≤ t8 := by dsimp [t8]; linarith
  have ht8_hi : t8 ≤ (0.6912 : ℝ) := by dsimp [t8]; linarith
  have hcos8_lb : (0.76 : ℝ) < Real.cos t8 := by
    have h1 := m7_one_sub_sq_div_two_le_cos (show (0 : ℝ) ≤ t8 by linarith)
    have h2 : t8 ^ 2 ≤ (0.6912 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) ht8_hi 2
    linarith
  have hcos8_ub : Real.cos t8 < (0.772 : ℝ) := by
    have hsin2 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ t8 / 2 by linarith)
    have h2_ub : (t8 / 2) ^ 3 ≤ (0.3456 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hs_lb : (0.338 : ℝ) < Real.sin (t8 / 2) := by linarith
    have hsin_sq : (0.338 : ℝ) ^ 2 < Real.sin (t8 / 2) ^ 2 := by nlinarith
    have hd := Real.cos_two_mul' (t8 / 2)
    have hsc := Real.sin_sq_add_cos_sq (t8 / 2)
    have h2 : 2 * (t8 / 2) = t8 := by ring
    rw [h2] at hd
    linarith
  have hcos8_pos : 0 < Real.cos t8 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [t8]; linarith [Real.pi_pos]⟩
  have hsin8_lb : (0.636 : ℝ) < Real.sin t8 := by
    have h1 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ t8 by linarith)
    have h3 : t8 ^ 3 ≤ (0.6912 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht8_hi 3
    linarith
  have hsin8_ub : Real.sin t8 < (0.651 : ℝ) := by
    have hsin_nn : 0 ≤ Real.sin t8 :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by dsimp [t8]; linarith [Real.pi_pos])
    have hsc := Real.sin_sq_add_cos_sq t8
    nlinarith
  rintro ((hm4 | h7) | hconj)
  · rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm ⟨hm4, s1Phase4_11pi50_notMem_PET4⟩ with
        ⟨hcone, -⟩ | ⟨k, hk⟩
    · have him : (s1Phase4 t8 0).im = -Real.sin t8 := by
        simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
      have hre : (s1Phase4 t8 0).re = -Real.cos t8 := by
        simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
      have hratio : |(s1Phase4 t8 0).im| < (1 / 8 : ℝ) * |(s1Phase4 t8 0).re| := (hcone 0).2
      rw [him, hre, abs_neg, abs_neg, abs_of_pos (by linarith), abs_of_pos hcos8_pos] at hratio
      linarith
    · have him : (s1Phase4 t8 k).im = -Real.sin t8 := by
        simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
      have hre : (s1Phase4 t8 k).re = -Real.cos t8 := by
        simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
      change |(s1Phase4 t8 k).re| < |(s1Phase4 t8 k).im| at hk
      rw [him, hre, abs_neg, abs_neg, abs_of_pos hcos8_pos,
        abs_of_pos (show 0 < Real.sin t8 by linarith)] at hk
      linarith
  · obtain ⟨c, hc, V, hV, hW_eq⟩ := Set.mem_iUnion₂.mp h7
    obtain ⟨t7, ht7, hV_ball⟩ := Set.mem_iUnion₂.mp hV
    dsimp only at hW_eq
    have hV_not_pet : V ∉ invariantPermutedTube4 := by
      intro hV_pet
      have hmem : ((c : ℂ) • V) ∈ invariantPermutedTube4 :=
        invariantPermutedTube4_pos_smul hc hV_pet
      rw [hW_eq] at hmem
      exact s1Phase4_11pi50_notMem_PET4 hmem
    have ht7_gt : 3 * Real.pi / 20 < t7 := by
      by_contra hle
      exact hV_not_pet (m7_deltaW_spec.2.2.2.2.1 t7 ⟨ht7.1, le_of_not_gt hle⟩ hV_ball)
    have ht7_hi : t7 ≤ (0.6598 : ℝ) := by linarith [ht7.2]
    have hcos7_lb : (0.782 : ℝ) < Real.cos t7 := by
      have h1 := m7_one_sub_sq_div_two_le_cos ht7.1
      have h2 : t7 ^ 2 ≤ (0.6598 : ℝ) ^ 2 := pow_le_pow_left₀ ht7.1 ht7_hi 2
      linarith
    have hsin7_ub : Real.sin t7 < (0.624 : ℝ) := by
      have hsin_nn : 0 ≤ Real.sin t7 :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht7.1 (by linarith [ht7.2, Real.pi_pos])
      have hsc := Real.sin_sq_add_cos_sq t7
      nlinarith
    have hk_norm : ‖(V - s1Phase4 t7) 0‖ < 1 / 500 := by
      have h1 : ‖(V - s1Phase4 t7) 0‖ ≤ ‖V - s1Phase4 t7‖ := norm_le_pi_norm (V - s1Phase4 t7) 0
      have h2 : ‖V - s1Phase4 t7‖ < m7_deltaW := by simpa [dist_eq_norm] using hV_ball
      exact h1.trans_lt (h2.trans m7_deltaW_spec.2.1)
    have hre_err := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hk_norm)
    have him_err := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hk_norm)
    have hs1_re : (s1Phase4 t7 0).re = -Real.cos t7 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
    have hs1_im : (s1Phase4 t7 0).im = -Real.sin t7 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, hs1_re, hs1_im] at hre_err him_err
    have hV_re_lt : (V 0).re < -(0.780 : ℝ) := by linarith [hre_err.2]
    have hV_im_gt : -(0.626 : ℝ) < (V 0).im := by linarith [him_err.1]
    have hre_eq : (s1Phase4 t8 0).re = c * (V 0).re := by
      have h0 := congr_fun hW_eq 0
      simpa [smul_eq_mul] using (congrArg Complex.re h0).symm
    have him_eq : (s1Phase4 t8 0).im = c * (V 0).im := by
      have h0 := congr_fun hW_eq 0
      simpa [smul_eq_mul] using (congrArg Complex.im h0).symm
    have hs18_re : (s1Phase4 t8 0).re = -Real.cos t8 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
    have hs18_im : (s1Phase4 t8 0).im = -Real.sin t8 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    have hcos_eq : Real.cos t8 = c * (-(V 0).re) := by linarith
    have hsin_eq : Real.sin t8 = c * (-(V 0).im) := by linarith
    nlinarith
  · obtain ⟨hWp, _⟩ := m7_conj_WCone_diff_PET4_props ⟨hconj, s1Phase4_11pi50_notMem_PET4⟩
    have him : (s1Phase4 t8 0).im = -Real.sin t8 := by
      simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    linarith [(hWp 0).2.1]

theorem s1Phase4_neg_11pi50_notMem_m7InvExtDomain4 :
    s1Phase4 (-(11 * Real.pi / 50)) ∉ m7InvExtDomain4 := by
  intro hm7
  exact s1Phase4_11pi50_notMem_m7InvExtDomain4
    (by simpa [s1Phase4_conjInv4] using m7InvExtDomain4_conj_invariant hm7)

theorem m7InvExtDomain4_ssubset_m8InvExtDomain4 : m7InvExtDomain4 ⊂ m8InvExtDomain4 :=
  ⟨m7InvExtDomain4_subset_m8InvExtDomain4, fun h =>
    s1Phase4_11pi50_notMem_m7InvExtDomain4 (h s1Phase4_11pi50_mem_m8InvExtDomain4)⟩

theorem m8InvExtDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m8InvExtDomain4) : permInv4 π W ∈ m8InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_perm_invariant π hW))
  · exact Or.inl (Or.inr (m8_WCone_perm_invariant π hW))
  · refine Or.inr ⟨permInv4 π V, m8_WCone_perm_invariant π hV, ?_⟩
    ext k; rfl

theorem m8InvExtDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ m8InvExtDomain4) : conjInv4 W ∈ m8InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_conj_invariant hW))
  · exact Or.inr ⟨W, hW, rfl⟩
  · rw [conjInv4_conjInv4]
    exact Or.inl (Or.inr hV)

theorem m8InvExtDomain4_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : W ∈ m8InvExtDomain4) : (c : ℂ) • W ∈ m8InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_scale_invariant hc hW))
  · exact Or.inl (Or.inr (m8_WCone_scale_invariant hc hW))
  · refine Or.inr ⟨(c : ℂ) • V, m8_WCone_scale_invariant hc hV, ?_⟩
    ext k
    simp only [conjInv4, conjVecC, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem negRealOrthant4_subset_m8InvExtDomain4 :
    negRealOrthant4 ⊆ m8InvExtDomain4 :=
  negRealOrthant4_subset_m4InvExtDomain4.trans m4InvExtDomain4_subset_m8InvExtDomain4

theorem realSpacelikeInv4_subset_m8InvExtDomain4 :
    realSpacelikeInv4 ⊆ m8InvExtDomain4 :=
  realSpacelikeInv4_subset_m4InvExtDomain4.trans m4InvExtDomain4_subset_m8InvExtDomain4

theorem m8InvExtDomain4_gramDet4_ne_zero_of_notMem_pet {W : Fin 6 → ℂ}
    (hW : W ∈ m8InvExtDomain4) (hnot : W ∉ invariantPermutedTube4) :
    gramDet4 W ≠ 0 := by
  rcases hW with (hW | hW) | hW
  · exact m4InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot
  · exact (m8_WCone_diff_PET4_props ⟨hW, hnot⟩).2
  · exact (m8_conj_WCone_diff_PET4_props ⟨hW, hnot⟩).2

theorem tetThreeQuarterPi4_notMem_m8InvExtDomain4 :
    tetThreeQuarterPi4 ∉ m8InvExtDomain4 := by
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
    linarith [(m8_WCone_diff_PET4_props ⟨hcone, hnot_pet⟩).1 0]
  · have hnot_pet : tetThreeQuarterPi4 ∉ invariantPermutedTube4 := fun h =>
      tetThreeQuarterPi4_notMem_m4InvExtDomain4
        (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1 h)
    linarith [(m8_conj_WCone_diff_PET4_props ⟨hconj, hnot_pet⟩).1 0]

theorem m8InvExtDomain4_subset_kw4OuterDomain4 :
    m8InvExtDomain4 ⊆ kw4OuterDomain4 :=
  holomorphicExtensionC_subset_kw4OuterDomain4 isHolomorphicExtensionDomainC_m8InvExtDomain4

theorem m8InvExtDomain4_subset_invariantCutDomain4 :
    m8InvExtDomain4 ⊆ invariantCutDomain4 :=
  m8InvExtDomain4_subset_kw4OuterDomain4.trans kw4OuterDomain4_subset_invariantCutDomain4

theorem m8InvExtDomain4_ssubset_kw4OuterDomain4 : m8InvExtDomain4 ⊂ kw4OuterDomain4 :=
  ⟨m8InvExtDomain4_subset_kw4OuterDomain4, fun h =>
    tetThreeQuarterPi4_notMem_m8InvExtDomain4 (h tetThreeQuarterPi4_mem_kw4OuterDomain4)⟩

end

end QFT
