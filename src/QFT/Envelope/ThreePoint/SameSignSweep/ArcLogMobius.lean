import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.SameSignSweep.DomainInit

noncomputable section
namespace QFT
open Complex Real Set Metric Filter Topology

lemma rotShiftUnion_subset_MO {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D) (hD_sub : D ⊆ m5D1Domain3 ∪ O_ppp_KW58)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) :
    rotShiftUnion D hD_open hm5_sub hD_rot specs ⊆ m5D1Domain3 ∪ O_ppp_KW58 := by
  rintro W (hD | hU)
  · exact hD_sub hD
  · rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
    exact (mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)).hW'_sub_MO hi

lemma isOpen_rotShiftUnion {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) :
    IsOpen (rotShiftUnion D hD_open hm5_sub hD_rot specs) :=
  hD_open.union (isOpen_iUnion fun i =>
    (mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)).patch.hW'_open)

lemma isConnected_rotShiftUnion {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) :
    IsConnected (rotShiftUnion D hD_open hm5_sub hD_rot specs) := by
  obtain ⟨W₀, hW₀⟩ := hD_conn.nonempty
  by_cases hι : Nonempty ι
  · refine ⟨⟨W₀, Or.inl hW₀⟩, ?_⟩
    rw [rotShiftUnion, Set.union_iUnion]
    refine isPreconnected_iUnion ⟨W₀, Set.mem_iInter.mpr fun _ => Or.inl hW₀⟩ fun i => ?_
    let built := mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)
    have hS_conn : IsConnected built.patch.W' := by
      rw [built.hW'_eq]
      exact isConnected_rotShiftStrip (specs i).W_star (by linarith only [built.hδ0, Real.pi_pos])
        built.hρ0
    have h_inter : (D ∩ built.patch.W').Nonempty := by
      let s := Real.pi / 3 - built.δ_s / 2
      have hs_mem : s ∈ Ioo (-built.δ_s) (Real.pi / 3) := by
        dsimp [s]
        exact ⟨by linarith only [built.hδ_lt, built.hδ0, Real.pi_pos], by linarith only [built.hδ0]⟩
      have hs_B0 : s ∈ Ioo (Real.pi / 3 - built.δ_s) (Real.pi / 3 + built.δ_s) := by
        dsimp [s]
        exact ⟨by linarith only [built.hδ0], by linarith only [built.hδ0]⟩
      have h_W' : rotShift3 s (specs i).W_star ∈ built.patch.W' := by
        rw [built.hW'_eq]
        exact Set.mem_biUnion hs_mem (Metric.mem_ball_self built.hρ0)
      have h_B0 : rotShift3 s (specs i).W_star ∈ built.patch.B₀ := by
        rw [built.hB₀_eq]
        exact Set.mem_biUnion hs_B0 (Metric.mem_ball_self built.hρ0)
      exact ⟨rotShift3 s (specs i).W_star, hm5_sub (Or.inr (built.hB₀_ballX h_B0)), h_W'⟩
    exact hD_conn.isPreconnected.union' h_inter hS_conn.isPreconnected
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hι
    have heq : rotShiftUnion D hD_open hm5_sub hD_rot specs = D := by
      dsimp [rotShiftUnion]
      simp [Set.iUnion_of_empty]
    rw [heq]
    exact hD_conn

lemma isHolomorphicExtensionDomainC_rotShiftUnion {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) :
    IsHolomorphicExtensionDomainC D (rotShiftUnion D hD_open hm5_sub hD_rot specs) := by
  let P : ι → HartogsPatchDataC 3 D := fun i =>
    (mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)).patch
  change IsHolomorphicExtensionDomainC D (D ∪ ⋃ i : ι, (P i).W')
  refine isHolomorphicExtensionDomainC_simultaneous_patches hD_open P
    (isConnected_rotShiftUnion hD_open hD_conn hm5_sub hD_rot specs) fun i j x hx => ?_
  let bi := mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)
  let bj := mkRotShiftPatch hD_open hm5_sub hD_rot (specs j)
  have hxi : x ∈ bi.patch.W' := hx.1
  have hxj : x ∈ bj.patch.W' := hx.2
  rw [bi.hW'_eq] at hxi
  rw [bj.hW'_eq] at hxj
  rcases Set.mem_iUnion₂.mp hxi with ⟨si, hsi, hx_bi⟩
  rcases Set.mem_iUnion₂.mp hxj with ⟨sj, hsj, hx_bj⟩
  let τmax : ℝ := min (Real.pi / 3 - si) (Real.pi / 3 - sj)
  have hτ_pos : 0 < τmax := lt_min (sub_pos.mpr hsi.2) (sub_pos.mpr hsj.2)
  let σ : ℝ → Fin 3 → ℂ := fun t => rotShift3 (t * τmax) x
  have hσ_cont : Continuous σ := by
    simpa only [Function.comp_def, Pi.mul_apply, id_eq, σ] using
      continuous_rotShift3.comp
        ((continuous_id.mul (continuous_const (y := τmax))).prodMk (continuous_const (y := x)))
  refine ⟨⟨fun t => σ t.1, hσ_cont.comp continuous_subtype_val⟩, fun t => ?_, ?_, ?_⟩
  · have htτ0 : 0 ≤ t.1 * τmax := mul_nonneg t.2.1 hτ_pos.le
    have htτ_le1 : t.1 * τmax ≤ Real.pi / 3 - si :=
      (mul_le_of_le_one_left hτ_pos.le t.2.2).trans (min_le_left _ _)
    have htτ_le2 : t.1 * τmax ≤ Real.pi / 3 - sj :=
      (mul_le_of_le_one_left hτ_pos.le t.2.2).trans (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · rw [bi.hW_eq]
      refine Set.mem_iUnion₂.mpr ⟨si + t.1 * τmax,
        ⟨by linarith only [hsi.1, htτ0], by linarith only [htτ_le1, bi.hδ0]⟩, ?_⟩
      change dist (σ t.1) _ < _
      dsimp [σ]
      rw [← rotShift3_comp si (t.1 * τmax) (specs i).W_star, rotShift3_isometry]
      exact hx_bi
    · rw [bj.hW_eq]
      refine Set.mem_iUnion₂.mpr ⟨sj + t.1 * τmax,
        ⟨by linarith only [hsj.1, htτ0], by linarith only [htτ_le2, bj.hδ0]⟩, ?_⟩
      change dist (σ t.1) _ < _
      dsimp [σ]
      rw [← rotShift3_comp sj (t.1 * τmax) (specs j).W_star, rotShift3_isometry]
      exact hx_bj
  · change σ 0 = x
    ext k; simp [σ, rotShift3]
  · change σ 1 ∈ D
    dsimp [σ]
    rw [one_mul]
    rcases min_cases (Real.pi / 3 - si) (Real.pi / 3 - sj) with ⟨hτ, _⟩ | ⟨hτ, _⟩
    · have hB0 : rotShift3 τmax x ∈ bi.patch.B₀ := by
        rw [bi.hB₀_eq]
        refine Set.mem_iUnion₂.mpr ⟨Real.pi / 3,
          ⟨by linarith only [bi.hδ0], by linarith only [bi.hδ0]⟩, ?_⟩
        have h_eq : si + τmax = Real.pi / 3 := by linarith only [hτ]
        rw [Metric.mem_ball, ← h_eq, ← rotShift3_comp si τmax (specs i).W_star, rotShift3_isometry]
        exact hx_bi
      exact bi.patch.hB₀_sub hB0 |>.2
    · have hB0 : rotShift3 τmax x ∈ bj.patch.B₀ := by
        rw [bj.hB₀_eq]
        refine Set.mem_iUnion₂.mpr ⟨Real.pi / 3,
          ⟨by linarith only [bj.hδ0], by linarith only [bj.hδ0]⟩, ?_⟩
        have h_eq : sj + τmax = Real.pi / 3 := by linarith only [hτ]
        rw [Metric.mem_ball, ← h_eq, ← rotShift3_comp sj τmax (specs j).W_star, rotShift3_isometry]
        exact hx_bj
      exact bj.patch.hB₀_sub hB0 |>.2

lemma rotShift3_maps_rotShiftUnion {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D)
    {W : Fin 3 → ℂ} (hW : W ∈ rotShiftUnion D hD_open hm5_sub hD_rot specs ∩ O_ppp_KW58)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτpi : τ ≤ Real.pi / 2) :
    rotShift3 τ W ∈ rotShiftUnion D hD_open hm5_sub hD_rot specs := by
  rcases hW with ⟨hW_U, hW_O⟩
  rcases hW_U with hW_D | hW_iU
  · exact Or.inl (hD_rot W ⟨hW_D, hW_O⟩ τ ⟨hτ0, hτpi⟩)
  · rcases Set.mem_iUnion.mp hW_iU with ⟨i, hi⟩
    let bi := mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)
    have hi' : W ∈ bi.patch.W' := hi
    rw [bi.hW'_eq] at hi'
    rcases Set.mem_iUnion₂.mp hi' with ⟨s, hs, hW_ball⟩
    rcases lt_or_ge (s + τ) (Real.pi / 3) with hlt | hge
    · refine Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      rw [bi.hW'_eq]
      refine Set.mem_iUnion₂.mpr ⟨s + τ, ⟨by linarith only [hs.1, hτ0], hlt⟩, ?_⟩
      rw [Metric.mem_ball, ← rotShift3_comp s τ (specs i).W_star, rotShift3_isometry]
      exact hW_ball
    · by_cases h_some : ∃ k : Fin 3, cutArg (W k) ≤ τ
      · exact Or.inl (hm5_sub (Or.inr (rotShift3_mem_ballX_of_O_ppp_of_le hW_O hτ0 hτpi h_some)))
      · push Not at h_some
        let τ₀ : ℝ := Real.pi / 3 - s
        have hτ₀_pos : 0 < τ₀ := sub_pos.mpr hs.2
        have hτ₀_le : τ₀ ≤ τ := by dsimp [τ₀]; linarith only [hge]
        have h_rem0 : 0 ≤ τ - τ₀ := sub_nonneg.mpr hτ₀_le
        have h_rem_pi : τ - τ₀ ≤ Real.pi / 2 := by linarith only [hτpi, hτ₀_pos]
        have hB0 : rotShift3 τ₀ W ∈ bi.patch.B₀ := by
          rw [bi.hB₀_eq]
          refine Set.mem_iUnion₂.mpr ⟨Real.pi / 3,
            ⟨by linarith only [bi.hδ0], by linarith only [bi.hδ0]⟩, ?_⟩
          have h_eq : s + τ₀ = Real.pi / 3 := by dsimp [τ₀]; ring
          rw [Metric.mem_ball, ← h_eq, ← rotShift3_comp s τ₀ (specs i).W_star, rotShift3_isometry]
          exact hW_ball
        have h_ballX0 : rotShift3 τ₀ W ∈ invExpMap3 '' TubeDomain ballXBase3 :=
          bi.hB₀_ballX hB0
        have hca_O := cutArg_O_ppp_KW58_mem_Ioo hW_O
        have h_rot0_cut : ∀ k : Fin 3,
            cutArg (rotShift3 τ₀ W k) = cutArg (W k) - τ₀ := fun k =>
          (rotShift3_cutArg (hW_O.1.1 k)
            ⟨by linarith only [(hca_O k).1, hτ₀_le, hτpi, Real.pi_pos],
             by linarith only [(hca_O k).2, hτ₀_pos]⟩).2
        have h_rot_eq : rotShift3 τ W = rotShift3 (τ - τ₀) (rotShift3 τ₀ W) := by
          rw [rotShift3_comp]; congr 1; ring
        rw [h_rot_eq]
        refine Or.inl (hm5_sub (Or.inr (rotShift3_maps_ballX_of_two_gt h_ballX0 h_rem0 h_rem_pi
          (fun k => ?_) ?_)))
        · rw [h_rot0_cut k]
          exact ⟨by linarith only [h_some k, hτ₀_le, hτpi, Real.pi_pos],
            by linarith only [(hca_O k).2, hτ₀_pos]⟩
        · refine ⟨0, 1, Fin.ne_of_val_ne (by norm_num), ?_, ?_⟩
          · rw [h_rot0_cut 0]; linarith only [h_some 0]
          · rw [h_rot0_cut 1]; linarith only [h_some 1]

noncomputable def mobiusVal (w : ℂ) : ℂ :=
  Complex.exp w / (Complex.exp w - 1)

def mobiusW (R₀ ε : ℝ) (ζ : Fin 3 → ℂ) : Fin 3 → ℂ := fun k =>
  (R₀ : ℂ) * Complex.exp (-((ε : ℂ) * Complex.I)) * mobiusVal (ζ k)

def sigmaPole (ε : ℝ) : ℝ := Real.exp (-domM (ε / 4) - 4)

def eta1 (ε c M : ℝ) : ℝ :=
  min (1 / 100)
    (ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / (10000 * (1 + Real.exp M)))

private lemma mobiusVal_exp_im_pos {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    0 < (Complex.exp w).im := by
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)

lemma mobiusVal_denom_ne {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    Complex.exp w - 1 ≠ 0 := by
  intro h
  have him : (Complex.exp w - 1).im = 0 := by rw [h]; simp
  rw [Complex.sub_im, Complex.one_im, sub_zero] at him
  linarith only [mobiusVal_exp_im_pos hw, him]

private lemma mobiusVal_im_neg {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    (mobiusVal w).im < 0 := by
  have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne hw
  have hns : 0 < Complex.normSq (Complex.exp w - 1) := Complex.normSq_pos.mpr hd
  have him_eq : (mobiusVal w).im =
      -(Complex.exp w).im / Complex.normSq (Complex.exp w - 1) := by
    rw [mobiusVal, Complex.div_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  rw [him_eq]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mobiusVal_exp_im_pos hw)) hns

private lemma mobiusVal_ne_zero {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    mobiusVal w ≠ 0 := by
  intro h
  have : (mobiusVal w).im = 0 := by rw [h]; simp
  linarith only [mobiusVal_im_neg hw, this]

private lemma one_sub_mobiusVal {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    1 - mobiusVal w = -1 / (Complex.exp w - 1) := by
  have hd := mobiusVal_denom_ne hw
  rw [mobiusVal]
  field_simp [hd]
  ring

private lemma one_sub_mobiusVal_im_pos {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    0 < (1 - mobiusVal w).im := by
  have hd := mobiusVal_denom_ne hw
  have hns : 0 < Complex.normSq (Complex.exp w - 1) := Complex.normSq_pos.mpr hd
  have him_eq : (1 - mobiusVal w).im =
      (Complex.exp w).im / Complex.normSq (Complex.exp w - 1) := by
    rw [one_sub_mobiusVal hw, Complex.div_im, Complex.normSq_apply]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
      Complex.sub_re, Complex.sub_im, sub_zero]
    ring
  rw [him_eq]
  exact div_pos (mobiusVal_exp_im_pos hw) hns

private lemma neg_mobiusVal_div_one_sub {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    (-mobiusVal w) / (1 - mobiusVal w) = Complex.exp w := by
  have hd := mobiusVal_denom_ne hw
  rw [one_sub_mobiusVal hw, mobiusVal]
  field_simp [hd]

private lemma mobiusVal_log_sub {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    Complex.log (-mobiusVal w) - Complex.log (1 - mobiusVal w) = w := by
  have ha_im : 0 < (-mobiusVal w).im := by simpa using mobiusVal_im_neg hw
  have hb_im : 0 < (1 - mobiusVal w).im := one_sub_mobiusVal_im_pos hw
  have ha_ne : -mobiusVal w ≠ 0 := by intro h; rw [h] at ha_im; simp at ha_im
  have hb_ne : 1 - mobiusVal w ≠ 0 := by intro h; rw [h] at hb_im; simp at hb_im
  have ha_arg := arg_mem_Ioo_zero_pi_of_im_pos ha_im
  have hb_arg := arg_mem_Ioo_zero_pi_of_im_pos hb_im
  have hexp : Complex.exp (Complex.log (-mobiusVal w) - Complex.log (1 - mobiusVal w)) =
      Complex.exp w := by
    rw [Complex.exp_sub, Complex.exp_log ha_ne, Complex.exp_log hb_ne,
      neg_mobiusVal_div_one_sub hw]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : (Complex.log (-mobiusVal w) - Complex.log (1 - mobiusVal w)).im =
      w.im + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im] using this
  have hlog_im : (Complex.log (-mobiusVal w) - Complex.log (1 - mobiusVal w)).im =
      (-mobiusVal w).arg - (1 - mobiusVal w).arg := by
    simp [Complex.log_im]
  have hk0 : k = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hk_neg | hk_pos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith only [hk_le, him, hlog_im, ha_arg.1, ha_arg.2, hb_arg.1, hb_arg.2, hw.1, hw.2,
        Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk_pos
      nlinarith only [hk_ge, him, hlog_im, ha_arg.1, ha_arg.2, hb_arg.1, hb_arg.2, hw.1, hw.2,
        Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact hk

private lemma mobiusVal_arg_gt {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
    w.im < (-mobiusVal w).arg := by
  have hb_im : 0 < (1 - mobiusVal w).im := one_sub_mobiusVal_im_pos hw
  have hb_arg := arg_mem_Ioo_zero_pi_of_im_pos hb_im
  have him := congrArg Complex.im (mobiusVal_log_sub hw)
  simp only [Complex.sub_im, Complex.log_im] at him
  linarith only [him, hb_arg.1]

private lemma complex_log_ofReal_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    Complex.log ((r : ℂ) * z) = (Real.log r : ℂ) + Complex.log z := by
  apply Complex.ext
  · rw [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.log_re, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz)]
  · rw [Complex.log_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im,
      Complex.arg_real_mul _ hr]

private lemma mobiusVal_log_sub_scale {R₀ : ℝ} (hR : 0 < R₀) {w : ℂ}
    (hw : w.im ∈ Ioo 0 Real.pi) :
    Complex.log (-((R₀ : ℂ) * mobiusVal w)) -
      Complex.log ((R₀ : ℂ) - (R₀ : ℂ) * mobiusVal w) = w := by
  have ha_im : 0 < (-mobiusVal w).im := by simpa using mobiusVal_im_neg hw
  have hb_im : 0 < (1 - mobiusVal w).im := one_sub_mobiusVal_im_pos hw
  have ha_ne : -mobiusVal w ≠ 0 := by intro h; rw [h] at ha_im; simp at ha_im
  have hb_ne : 1 - mobiusVal w ≠ 0 := by intro h; rw [h] at hb_im; simp at hb_im
  have h1 : -((R₀ : ℂ) * mobiusVal w) = (R₀ : ℂ) * (-mobiusVal w) := by ring
  have h2 : (R₀ : ℂ) - (R₀ : ℂ) * mobiusVal w = (R₀ : ℂ) * (1 - mobiusVal w) := by ring
  rw [h1, h2, complex_log_ofReal_mul hR ha_ne, complex_log_ofReal_mul hR hb_ne]
  have hsub : ((Real.log R₀ : ℂ) + Complex.log (-mobiusVal w)) -
      ((Real.log R₀ : ℂ) + Complex.log (1 - mobiusVal w)) =
      Complex.log (-mobiusVal w) - Complex.log (1 - mobiusVal w) := by ring
  rw [hsub, mobiusVal_log_sub hw]

private lemma mobiusW_zero (R₀ : ℝ) (ζ : Fin 3 → ℂ) (k : Fin 3) :
    mobiusW R₀ 0 ζ k = (R₀ : ℂ) * mobiusVal (ζ k) := by
  simp [mobiusW]

lemma mobiusW_rotShift3 (R₀ ε s : ℝ) (ζ : Fin 3 → ℂ) :
    rotShift3 s (mobiusW R₀ ε ζ) = mobiusW R₀ (ε + s) ζ := by
  ext k
  dsimp [rotShift3, mobiusW]
  have h1 : Complex.exp (-(s : ℂ) * Complex.I) *
      ((R₀ : ℂ) * Complex.exp (-((ε : ℂ) * Complex.I)) * mobiusVal (ζ k)) =
      (R₀ : ℂ) * (Complex.exp (-(s : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * Complex.I))) *
        mobiusVal (ζ k) := by ring
  rw [h1, ← Complex.exp_add,
    show -(s : ℂ) * Complex.I + -((ε : ℂ) * Complex.I) =
      -(((ε + s : ℝ) : ℂ) * Complex.I) by push_cast; ring]

lemma mobiusW_perm (R₀ ε : ℝ) (σ : Equiv.Perm (Fin 3)) (ζ : Fin 3 → ℂ) :
    permInv3 σ (mobiusW R₀ ε ζ) = mobiusW R₀ ε (fun k => ζ (permInv3Equiv σ k)) := by
  ext k; rw [permInv3_eq_comp]; rfl

private lemma mobiusW_scale (r R₀ ε : ℝ) (ζ : Fin 3 → ℂ) (k : Fin 3) :
    (r : ℂ) * mobiusW R₀ ε ζ k = mobiusW (r * R₀) ε ζ k := by
  dsimp [mobiusW]; push_cast; ring

private lemma mobiusW_im_neg {R₀ : ℝ} (hR : 0 < R₀) {ζ : Fin 3 → ℂ}
    (hζ : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi) (k : Fin 3) :
    (mobiusW R₀ 0 ζ k).im < 0 := by
  rw [mobiusW_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_neg_of_pos_of_neg hR (mobiusVal_im_neg (hζ k))

private lemma mobiusW_kw58SumLog {R₀ : ℝ} (hR : 0 < R₀) {ζ : Fin 3 → ℂ}
    (hζ : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi) :
    kw58SumLog R₀ (mobiusW R₀ 0 ζ) = ∑ k : Fin 3, ζ k := by
  rw [kw58SumLog]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mobiusW_zero, mobiusVal_log_sub_scale hR (hζ k)]

lemma mobiusW_mem_O_ppp_KW58 {R₀ c : ℝ} (hR : 0 < R₀) (hc : c < 0) {ζ : Fin 3 → ℂ}
    (hζ : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    (hsum : ∑ k : Fin 3, ζ k = (c : ℂ) + 2 * Real.pi * Complex.I) :
    mobiusW R₀ 0 ζ ∈ O_ppp_KW58 ∧ R_star_W (mobiusW R₀ 0 ζ) = R₀ ∧
      F_KW58_W (mobiusW R₀ 0 ζ) = c := by
  have hneg := mobiusW_im_neg hR hζ
  have hlog := mobiusW_kw58SumLog hR hζ
  rw [hsum] at hlog
  have him : (kw58SumLog R₀ (mobiusW R₀ 0 ζ)).im = 2 * Real.pi := by
    rw [hlog]; simp
  have hre : (kw58SumLog R₀ (mobiusW R₀ 0 ζ)).re = c := by
    rw [hlog]; simp
  have hR_eq : R_star_W (mobiusW R₀ 0 ζ) = R₀ := R_star_W_unique hneg hR him
  have hF_eq : F_KW58_W (mobiusW R₀ 0 ζ) = c := by
    rw [F_KW58_W, hR_eq, hre]
  have hgt := neg_arg_sum_gt_two_pi_of_kw58SumLog_im_eq hneg him
  have hO : mobiusW R₀ 0 ζ ∈ O_ppp_KW58 :=
    (F_KW58_W_lt_zero_iff hneg hgt).mpr (by rw [hF_eq]; exact hc)
  exact ⟨hO, hR_eq, hF_eq⟩

lemma mobiusW_cutArg_mem {R₀ : ℝ} (hR : 0 < R₀) {ζ : Fin 3 → ℂ}
    (hζ : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi) (k : Fin 3) :
    cutArg (mobiusW R₀ 0 ζ k) ∈ Ioo 0 Real.pi ∧ (ζ k).im < cutArg (mobiusW R₀ 0 ζ k) ∧
      mobiusW R₀ 0 ζ k ∉ nonnegRealRay := by
  have hneg := mobiusW_im_neg hR hζ k
  have hca_pos : 0 < (-mobiusW R₀ 0 ζ k).im := by simpa using hneg
  have hmem := arg_mem_Ioo_zero_pi_of_im_pos hca_pos
  have hnr : mobiusW R₀ 0 ζ k ∉ nonnegRealRay := by
    intro h
    have := h.1
    linarith only [hneg, this]
  have hca_eq : cutArg (mobiusW R₀ 0 ζ k) = (-mobiusVal (ζ k)).arg := by
    dsimp [cutArg]
    rw [mobiusW_zero, show -((R₀ : ℂ) * mobiusVal (ζ k)) = (R₀ : ℂ) * (-mobiusVal (ζ k)) by ring,
      Complex.arg_real_mul _ hR]
  refine ⟨by simpa [cutArg] using hmem, ?_, hnr⟩
  rw [hca_eq]
  exact mobiusVal_arg_gt (hζ k)

lemma mobiusW_inv_from_O_ppp {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58)
    (hgt : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg) :
    let R₀ := R_star_W W
    let ζ := fun k : Fin 3 => Complex.log ((-W k) / ((R₀ : ℂ) - W k))
    0 < R₀ ∧ F_KW58_W W < 0 ∧ (∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi) ∧
      ∑ k : Fin 3, ζ k = (F_KW58_W W : ℂ) + 2 * Real.pi * Complex.I ∧
      mobiusW R₀ 0 ζ = W := by
  intro R₀ ζ
  have hneg : ∀ k : Fin 3, (W k).im < 0 := hW.2
  have hsp := R_star_W_spec hneg hgt
  have hR₀ : 0 < R₀ := hsp.1
  have hF : F_KW58_W W < 0 := (F_KW58_W_lt_zero_iff hneg hgt).mp hW
  have h_quot : ∀ k : Fin 3, 0 < ((-W k) / ((R₀ : ℂ) - W k)).im := by
    intro k
    have hd : (R₀ : ℂ) - W k ≠ 0 := by
      intro h
      have : ((R₀ : ℂ) - W k).im = 0 := by rw [h]; simp
      simp at this
      linarith only [hneg k, this]
    have hns : 0 < Complex.normSq ((R₀ : ℂ) - W k) := Complex.normSq_pos.mpr hd
    have him_eq : ((-W k) / ((R₀ : ℂ) - W k)).im =
        (-R₀ * (W k).im) / Complex.normSq ((R₀ : ℂ) - W k) := by
      rw [Complex.div_im, Complex.normSq_apply]
      simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, zero_sub]
      ring
    rw [him_eq]
    exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR₀) (hneg k)) hns
  have hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi := fun k => by
    dsimp [ζ]; rw [Complex.log_im]; exact arg_mem_Ioo_zero_pi_of_im_pos (h_quot k)
  have hζ_eq : ∀ k : Fin 3, ζ k = Complex.log (-W k) - Complex.log ((R₀ : ℂ) - W k) := by
    intro k
    have ha_im : 0 < (-W k).im := by simpa using hneg k
    have hb_im : 0 < ((R₀ : ℂ) - W k).im := by simpa using hneg k
    have ha_arg := arg_mem_Ioo_zero_pi_of_im_pos ha_im
    have hb_arg := arg_mem_Ioo_zero_pi_of_im_pos hb_im
    have ha_ne : -W k ≠ 0 := by intro h; rw [h] at ha_im; simp at ha_im
    have hb_ne : (R₀ : ℂ) - W k ≠ 0 := by intro h; rw [h] at hb_im; simp at hb_im
    have hq_ne : (-W k) / ((R₀ : ℂ) - W k) ≠ 0 := div_ne_zero ha_ne hb_ne
    have hexp : Complex.exp (ζ k) =
        Complex.exp (Complex.log (-W k) - Complex.log ((R₀ : ℂ) - W k)) := by
      rw [Complex.exp_sub, Complex.exp_log ha_ne, Complex.exp_log hb_ne]
      exact Complex.exp_log hq_ne
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : (ζ k).im = (-W k).arg - ((R₀ : ℂ) - W k).arg + (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.log_im,
        Complex.re_ofNat, Complex.im_ofNat] using this
    have him_ζ := hζ_im k
    have hm0 : m = 0 := by
      by_contra hne
      rcases Int.lt_or_lt_of_ne hne with hm_neg | hm_pos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
        nlinarith only [this, him, him_ζ.1, him_ζ.2, ha_arg.1, ha_arg.2, hb_arg.1, hb_arg.2,
          Real.pi_pos]
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm_pos
        nlinarith only [this, him, him_ζ.1, him_ζ.2, ha_arg.1, ha_arg.2, hb_arg.1, hb_arg.2,
          Real.pi_pos]
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact hm
  have hsum : ∑ k : Fin 3, ζ k = (F_KW58_W W : ℂ) + 2 * Real.pi * Complex.I := by
    have hs : ∑ k : Fin 3, ζ k = kw58SumLog R₀ W := by
      rw [kw58SumLog]
      exact Finset.sum_congr rfl fun k _ => hζ_eq k
    rw [hs]
    apply Complex.ext
    · simp [F_KW58_W, R₀]
    · simp [hsp.2, R₀]
  have hmob : mobiusW R₀ 0 ζ = W := by
    ext k
    rw [mobiusW_zero, mobiusVal]
    have hq_ne : (-W k) / ((R₀ : ℂ) - W k) ≠ 0 := by
      intro h
      have : ((-W k) / ((R₀ : ℂ) - W k)).im = 0 := by rw [h]; simp
      linarith only [h_quot k, this]
    have hexp_ζ : Complex.exp (ζ k) = (-W k) / ((R₀ : ℂ) - W k) := Complex.exp_log hq_ne
    have hd : (R₀ : ℂ) - W k ≠ 0 := by
      intro h
      have : ((R₀ : ℂ) - W k).im = 0 := by rw [h]; simp
      simp at this
      linarith only [hneg k, this]
    have hR₀_c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
    rw [hexp_ζ]
    field_simp [hd]
    rw [show -W k - ((R₀ : ℂ) - W k) = -(R₀ : ℂ) by ring, div_neg, neg_neg,
      mul_div_cancel_left₀ _ hR₀_c]
  exact ⟨hR₀, hF, hζ_im, hsum, hmob⟩

lemma rotShift3_ballX_of_one_cutArg_le {W₀ : Fin 3 → ℂ}
    (hca : ∀ k : Fin 3, cutArg (W₀ k) ∈ Ioo 0 Real.pi)
    (hnr : ∀ k : Fin 3, W₀ k ∉ nonnegRealRay)
    {α : ℝ} (hα0 : 0 < α) (hα_ub : α ≤ 7 * Real.pi / 12)
    {k₀ : Fin 3} (hk₀ : cutArg (W₀ k₀) ≤ 3 * α / 2) :
    rotShift3 α W₀ ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hca_shift : ∀ k : Fin 3, cutArg (W₀ k) - α ∈ Ioo (-Real.pi) Real.pi := fun k =>
    ⟨by linarith only [(hca k).1, hα_ub, Real.pi_pos], by linarith only [(hca k).2, hα0]⟩
  have hrot_nr : ∀ k : Fin 3, rotShift3 α W₀ k ∉ nonnegRealRay := fun k =>
    (rotShift3_cutArg (hnr k) (hca_shift k)).1
  have hrot_ca : ∀ k : Fin 3, cutArg (rotShift3 α W₀ k) = cutArg (W₀ k) - α := fun k =>
    (rotShift3_cutArg (hnr k) (hca_shift k)).2
  have hk₀_abs : |cutArg (rotShift3 α W₀ k₀)| < α := by
    rw [hrot_ca k₀]
    exact abs_lt.mpr ⟨by linarith only [(hca k₀).1], by linarith only [hk₀, hα0]⟩
  have h_other : ∀ k : Fin 3, |cutArg (rotShift3 α W₀ k)| < max α (Real.pi - α) := fun k => by
    rw [hrot_ca k]
    exact abs_lt.mpr ⟨by linarith only [(hca k).1, le_max_left α (Real.pi - α)],
      by linarith only [(hca k).2, le_max_right α (Real.pi - α)]⟩
  have hsum_max : α + 2 * max α (Real.pi - α) ≤ 2 * Real.pi := by
    rcases le_total α (Real.pi / 2) with h | h
    · rw [max_eq_right (by linarith only [h])]
      linarith only [hα0]
    · rw [max_eq_left (by linarith only [h])]
      linarith only [hα_ub, Real.pi_pos]
  have hsum : ∑ k : Fin 3, |cutArg (rotShift3 α W₀ k)| < 2 * Real.pi := by
    have hsplit : ∑ k : Fin 3, |cutArg (rotShift3 α W₀ k)| =
        |cutArg (rotShift3 α W₀ k₀)| +
          ∑ k ∈ Finset.univ.erase k₀, |cutArg (rotShift3 α W₀ k)| :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
    have hcard : (Finset.univ.erase k₀ : Finset (Fin 3)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
    have herase : ∑ k ∈ Finset.univ.erase k₀, |cutArg (rotShift3 α W₀ k)| ≤
        2 * max α (Real.pi - α) := by
      calc ∑ k ∈ Finset.univ.erase k₀, |cutArg (rotShift3 α W₀ k)|
          ≤ ∑ _k ∈ Finset.univ.erase k₀, max α (Real.pi - α) :=
            Finset.sum_le_sum fun k _ => (h_other k).le
        _ = 2 * max α (Real.pi - α) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    linarith only [hsplit, hk₀_abs, herase, hsum_max]
  have hsum_abs : |cutArg (rotShift3 α W₀ 0)| + |cutArg (rotShift3 α W₀ 1)| +
      |cutArg (rotShift3 α W₀ 2)| < 2 * Real.pi := by
    calc |cutArg (rotShift3 α W₀ 0)| + |cutArg (rotShift3 α W₀ 1)| +
          |cutArg (rotShift3 α W₀ 2)|
        = ∑ k : Fin 3, |cutArg (rotShift3 α W₀ k)| := by simp [Fin.sum_univ_three, add_assoc]
      _ < 2 * Real.pi := hsum
  have h_all_lt_pi : ∀ k : Fin 3, |cutArg (rotShift3 α W₀ k)| < Real.pi := fun k => by
    rw [hrot_ca k]
    exact abs_lt.mpr ⟨by linarith only [(hca k).1, hα_ub, Real.pi_pos],
      by linarith only [(hca k).2, hα0, Real.pi_pos]⟩
  rw [invExpMap3_ballX_eq_cutArg]
  exact ⟨hrot_nr, h_all_lt_pi, hsum_abs⟩

lemma mobiusW_pi_div_three_mem_ballX {R₀ ε : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) {ζ : Fin 3 → ℂ}
    (hζ : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi) :
    mobiusW R₀ (ε + Real.pi / 3) ζ ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hα0 : 0 < ε + Real.pi / 3 := by linarith only [hε.1, Real.pi_pos]
  have hα_ub : ε + Real.pi / 3 ≤ 7 * Real.pi / 12 := by linarith only [hε.2]
  rw [show mobiusW R₀ (ε + Real.pi / 3) ζ = rotShift3 (ε + Real.pi / 3) (mobiusW R₀ 0 ζ) by
    rw [mobiusW_rotShift3, zero_add]]
  have hca : ∀ k : Fin 3, cutArg (mobiusW R₀ 0 ζ k) ∈ Ioo 0 Real.pi := fun k =>
    (mobiusW_cutArg_mem hR hζ k).1
  have hnr : ∀ k : Fin 3, mobiusW R₀ 0 ζ k ∉ nonnegRealRay := fun k =>
    (mobiusW_cutArg_mem hR hζ k).2.2
  have hshift : ∀ k : Fin 3, cutArg (mobiusW R₀ 0 ζ k) - (ε + Real.pi / 3) ∈
      Ioo (-Real.pi) Real.pi := fun k =>
    ⟨by linarith only [(hca k).1, hα_ub, Real.pi_pos], by linarith only [(hca k).2, hα0]⟩
  have hlt : ∀ k : Fin 3, |cutArg (rotShift3 (ε + Real.pi / 3) (mobiusW R₀ 0 ζ) k)| <
      2 * Real.pi / 3 := fun k => by
    dsimp [rotShift3]
    rw [(rotShift3_cutArg (hnr k) (hshift k)).2]
    exact abs_lt.mpr ⟨by linarith only [(hca k).1, hα_ub, Real.pi_pos],
      by linarith only [(hca k).2, hε.1, Real.pi_pos]⟩
  rw [invExpMap3_ballX_eq_cutArg]
  refine ⟨fun k => (rotShift3_cutArg (hnr k) (hshift k)).1, fun k => ?_, ?_⟩
  · linarith only [hlt k, Real.pi_pos]
  · change |cutArg (rotShift3 (ε + Real.pi / 3) (mobiusW R₀ 0 ζ) 0)| +
      |cutArg (rotShift3 (ε + Real.pi / 3) (mobiusW R₀ 0 ζ) 1)| +
      |cutArg (rotShift3 (ε + Real.pi / 3) (mobiusW R₀ 0 ζ) 2)| < 2 * Real.pi
    linarith only [hlt 0, hlt 1, hlt 2]

private lemma mobiusVal_norm_lt_one_of_im_gt {w : ℂ}
    (hw : w.im ∈ Ioo (Real.pi / 2) Real.pi) :
    ‖mobiusVal w‖ < 1 := by
  have hw0 : w.im ∈ Ioo 0 Real.pi := ⟨by linarith only [hw.1, Real.pi_pos], hw.2⟩
  have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne hw0
  rw [mobiusVal, norm_div]
  refine div_lt_one (norm_pos_iff.mpr hd) |>.mpr ?_
  have hcos : Real.cos w.im < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hw.1 (by linarith only [hw.2, Real.pi_pos])
  have hre : (Complex.exp w).re < 0 := by
    rw [Complex.exp_re]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcos
  have hsq : ‖Complex.exp w‖ ^ 2 < ‖Complex.exp w - 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith only [hre]
  have hn1 : 0 ≤ ‖Complex.exp w‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖Complex.exp w - 1‖ := norm_nonneg _
  nlinarith only [hsq, hn1, hn2]

lemma blaschke_norm_sq_identity (v u : ℂ) :
    ‖1 + starRingEnd ℂ v * u‖ ^ 2 - ‖u + v‖ ^ 2 =
      (1 - ‖v‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
  have h1 : ‖1 + starRingEnd ℂ v * u‖ ^ 2 =
      1 + 2 * (starRingEnd ℂ v * u).re + ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul,
      Complex.normSq_conj, ← Complex.sq_norm, ← Complex.sq_norm, one_mul, Complex.conj_re]
    ring
  have h2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re + ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm]
    ring
  have hre : (starRingEnd ℂ v * u).re = (u * starRingEnd ℂ v).re := by
    rw [mul_comm]
  rw [h1, h2, hre]
  ring

private lemma cayley_norm_lt_one_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ‖(w - 1) / (w + 1)‖ < 1 := by
  have hd : w + 1 ≠ 0 := by
    intro h
    have : (w + 1).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.one_re] at this
    linarith only [hw, this]
  rw [norm_div]
  refine (div_lt_one (norm_pos_iff.mpr hd)).mpr ?_
  have hsq : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im, sub_zero, add_zero]
    nlinarith only [hw]
  have hn1 : 0 ≤ ‖w - 1‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖w + 1‖ := norm_nonneg _
  nlinarith only [hsq, hn1, hn2]

lemma cayley_inv_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hd : 1 - w ≠ 0 := by
    intro h
    have h1 : w = 1 := sub_eq_zero.mp h |>.symm
    rw [h1, norm_one] at hw
    linarith only [hw]
  have hns : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hd
  have hre_eq : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
    rw [Complex.div_re, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, zero_add, zero_sub]
    ring
  rw [hre_eq]
  exact div_pos (by nlinarith only [hw, norm_nonneg w]) hns

private lemma cayley_inv_im_eq (w : ℂ) :
    ((1 + w) / (1 - w)).im = 2 * w.im / ‖1 - w‖ ^ 2 := by
  rw [Complex.div_im, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, zero_add, zero_sub]
  ring

structure EdgeDiscSetup where
  x_mid : ℝ
  δ : ℝ
  φ_max : ℝ
  v_star : ℂ
  t_b : ℝ
  r : ℝ
  U_u : Set ℂ
  hδ_pos : 0 < δ
  hδ_le : δ ≤ 1
  hφ_lo : Real.pi / 3 < φ_max
  hφ_hi : φ_max < Real.pi / 2
  htb : t_b ∈ Ioo (0 : ℝ) (1 / 4)
  hr_eq : r = 1 - t_b ^ 4
  hr_pos : 1 / 2 < r
  hr_lt : r < 1
  hv_lt : ‖v_star‖ < 1
  hUu_open : IsOpen U_u
  hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u
  hm_denom_ne : ∀ u ∈ U_u, 1 + starRingEnd ℂ v_star * u ≠ 0
  hm_norm_lt : ∀ u ∈ U_u, r * ‖(u + v_star) / (1 + starRingEnd ℂ v_star * u)‖ < 1

noncomputable def mkEdgeDiscSetup {c M η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / 100) (ε : ℝ)
    {ζ_star : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ_star k).im ∈ Ioo 0 Real.pi)
    (hζ2_im : (ζ_star 2).im = Real.pi - η)
    (hsum : ∑ k : Fin 3, ζ_star k = (c : ℂ) + 2 * Real.pi * Complex.I) :
    { S : EdgeDiscSetup //
      S.x_mid = (c - (ζ_star 2).re) / 2 ∧
      S.δ ≤ η / 2 ∧
      S.φ_max = (Real.pi - η) / 2 - S.δ ∧
      Real.pi * S.t_b ^ 3 < S.δ / 2 ∧
      (Real.pi - η) / 2 - S.δ + S.δ = (Real.pi - η) / 2 ∧
      (2 / 3) * Real.log (1 / (2 * S.t_b)) ≥
        |S.x_mid| + 3 * M + |Real.log (min S.δ (min η ε))| + 20 ∧
      S.x_mid + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) +
        ((2 * S.φ_max / Real.pi : ℝ) : ℂ) *
          Complex.log ((1 + (S.r : ℂ) * ((0 + S.v_star) / (1 + starRingEnd ℂ S.v_star * 0))) /
            (1 - (S.r : ℂ) * ((0 + S.v_star) / (1 + starRingEnd ℂ S.v_star * 0)))) =
        ζ_star 0 ∧
      S.x_mid + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) -
        ((2 * S.φ_max / Real.pi : ℝ) : ℂ) *
          Complex.log ((1 + (S.r : ℂ) * ((0 + S.v_star) / (1 + starRingEnd ℂ S.v_star * 0))) /
            (1 - (S.r : ℂ) * ((0 + S.v_star) / (1 + starRingEnd ℂ S.v_star * 0)))) =
        ζ_star 1 } := by
  have hsum_re : (ζ_star 0).re + (ζ_star 1).re + (ζ_star 2).re = c := by
    have hr := congrArg Complex.re hsum
    simpa [Fin.sum_univ_three] using hr
  have hsum_im : (ζ_star 0).im + (ζ_star 1).im + (ζ_star 2).im = 2 * Real.pi := by
    have hi := congrArg Complex.im hsum
    simpa [Fin.sum_univ_three] using hi
  let x_mid : ℝ := (c - (ζ_star 2).re) / 2
  let z_star : ℂ := (((ζ_star 0).re - (ζ_star 1).re) / 2 : ℝ) +
    Complex.I * (((ζ_star 0).im - (Real.pi + η) / 2 : ℝ) : ℂ)
  have hz_abs : |z_star.im| < (Real.pi - η) / 2 := by
    have him : z_star.im = (ζ_star 0).im - (Real.pi + η) / 2 := by
      dsimp [z_star]; simp
    rw [him]
    have h0_gt : η < (ζ_star 0).im := by linarith only [hsum_im, hζ2_im, (hζ_im 1).2]
    exact abs_lt.mpr ⟨by linarith only [h0_gt], by linarith only [(hζ_im 0).2]⟩
  let δ : ℝ := min (η / 2) (((Real.pi - η) / 2 - |z_star.im|) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith only [hη_pos]) (by linarith only [hz_abs])
  have hδ_le_eta : δ ≤ η / 2 := min_le_left _ _
  have hδ_le_z : δ ≤ ((Real.pi - η) / 2 - |z_star.im|) / 2 := min_le_right _ _
  let φ_max : ℝ := (Real.pi - η) / 2 - δ
  have hφ_gt_z : |z_star.im| < φ_max := by dsimp [φ_max]; linarith only [hδ_pos, hδ_le_z]
  have hφ_lo : Real.pi / 3 < φ_max := by
    dsimp [φ_max]; linarith only [hδ_le_eta, hη_lt, Real.pi_gt_three]
  have hφ_hi : φ_max < Real.pi / 2 := by dsimp [φ_max]; linarith only [hη_pos, hδ_pos]
  have hφ_pos : 0 < φ_max := by linarith only [hφ_lo, Real.pi_pos]
  let w_star : ℂ := ((Real.pi / (2 * φ_max) : ℝ) : ℂ) * z_star
  have hw_im_lt : |w_star.im| < Real.pi / 2 := by
    have him : w_star.im = (Real.pi / (2 * φ_max)) * z_star.im := by
      dsimp [w_star]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [him, abs_mul, abs_of_pos (div_pos Real.pi_pos (by linarith only [hφ_pos]))]
    have : (Real.pi / (2 * φ_max)) * |z_star.im| < (Real.pi / (2 * φ_max)) * φ_max :=
      mul_lt_mul_of_pos_left hφ_gt_z (div_pos Real.pi_pos (by linarith only [hφ_pos]))
    have heq : (Real.pi / (2 * φ_max)) * φ_max = Real.pi / 2 := by
      field_simp [hφ_pos.ne']
    linarith only [this, heq]
  have hw_re : 0 < (Complex.exp w_star).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw_im_lt))
  let q_star : ℂ := (Complex.exp w_star - 1) / (Complex.exp w_star + 1)
  have hq_lt : ‖q_star‖ < 1 := cayley_norm_lt_one_of_re_pos hw_re
  let K_L : ℝ := |x_mid| + 3 * M + |Real.log (min δ (min η ε))| + 20
  let t_b : ℝ := min (1 / 8) (min ((1 - ‖q_star‖) / 4)
    (min (δ / 16) (Real.exp (-(3 / 2) * K_L) / 4)))
  have htb_pos : 0 < t_b :=
    lt_min (by norm_num) (lt_min (by linarith only [hq_lt])
      (lt_min (by linarith only [hδ_pos]) (by positivity)))
  have htb_le8 : t_b ≤ 1 / 8 := min_le_left _ _
  have htb_lt4 : t_b < 1 / 4 := by linarith only [htb_le8]
  have htb_q : t_b ≤ (1 - ‖q_star‖) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have htb_δ : t_b ≤ δ / 16 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have htb_exp : t_b ≤ Real.exp (-(3 / 2) * K_L) / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let r : ℝ := 1 - t_b ^ 4
  have htb2_le : t_b ^ 2 ≤ 1 / 64 := by rw [sq]; nlinarith only [htb_pos, htb_le8]
  have htb3_le : t_b ^ 3 ≤ 1 / 512 := by rw [pow_succ]; nlinarith only [htb_pos, htb_le8, htb2_le]
  have htb4_le : t_b ^ 4 ≤ t_b := by rw [pow_succ]; nlinarith only [htb_pos, htb3_le]
  have htb4_lt : t_b ^ 4 < 1 / 2 := by rw [pow_succ]; nlinarith only [htb_pos, htb_le8, htb3_le]
  have hr_gt_q : ‖q_star‖ < r := by
    have : ‖q_star‖ < 1 - t_b := by linarith only [hq_lt, htb_q, htb_pos]
    dsimp [r]; linarith only [this, htb4_le]
  have hr_pos : 1 / 2 < r := by dsimp [r]; linarith only [htb4_lt]
  have hr_lt : r < 1 := by
    have : 0 < t_b ^ 4 := pow_pos htb_pos 4
    dsimp [r]; linarith only [this]
  let v_star : ℂ := ((r⁻¹ : ℝ) : ℂ) * q_star
  have hv_lt : ‖v_star‖ < 1 := by
    dsimp [v_star]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hr_pos]))]
    have hr0 : 0 < r := by linarith only [hr_pos]
    rw [inv_mul_lt_one₀ hr0]
    exact hr_gt_q
  let U_u : Set ℂ := {u : ℂ | r * ‖u + v_star‖ < ‖1 + starRingEnd ℂ v_star * u‖}
  have hUu_open : IsOpen U_u :=
    isOpen_lt
      (continuous_const.mul (continuous_id.add continuous_const).norm)
      (continuous_const.add (continuous_const.mul continuous_id)).norm
  have hm_denom_ne : ∀ u ∈ U_u, 1 + starRingEnd ℂ v_star * u ≠ 0 := by
    intro u hu h0
    change r * ‖u + v_star‖ < ‖1 + starRingEnd ℂ v_star * u‖ at hu
    rw [h0, norm_zero] at hu
    have : 0 ≤ r * ‖u + v_star‖ := mul_nonneg (by linarith only [hr_pos]) (norm_nonneg _)
    linarith only [hu, this]
  have hm_norm_lt : ∀ u ∈ U_u,
      r * ‖(u + v_star) / (1 + starRingEnd ℂ v_star * u)‖ < 1 := by
    intro u hu
    have hd := hm_denom_ne u hu
    have hd_pos : 0 < ‖1 + starRingEnd ℂ v_star * u‖ := norm_pos_iff.mpr hd
    rw [norm_div, mul_div_assoc', div_lt_one hd_pos]
    exact hu
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u := by
    intro u hu
    have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hsq : ‖u + v_star‖ ^ 2 ≤ ‖1 + starRingEnd ℂ v_star * u‖ ^ 2 := by
      have hid := blaschke_norm_sq_identity v_star u
      have h1 : 0 ≤ (1 - ‖v_star‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
        mul_nonneg (by nlinarith only [hv_lt, norm_nonneg v_star])
          (by nlinarith only [hu_le, norm_nonneg u])
      linarith only [hid, h1]
    have hle : ‖u + v_star‖ ≤ ‖1 + starRingEnd ℂ v_star * u‖ := by
      nlinarith only [hsq, norm_nonneg (u + v_star), norm_nonneg (1 + starRingEnd ℂ v_star * u)]
    have hden_pos : 0 < ‖1 + starRingEnd ℂ v_star * u‖ := by
      have htri : 1 - ‖starRingEnd ℂ v_star * u‖ ≤ ‖1 + starRingEnd ℂ v_star * u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(starRingEnd ℂ v_star * u))
        simpa [sub_neg_eq_add, norm_one] using this
      have hm_le : ‖starRingEnd ℂ v_star * u‖ ≤ ‖v_star‖ := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith only [hu_le, norm_nonneg v_star]
      linarith only [htri, hm_le, hv_lt]
    change r * ‖u + v_star‖ < ‖1 + starRingEnd ℂ v_star * u‖
    calc r * ‖u + v_star‖ ≤ r * ‖1 + starRingEnd ℂ v_star * u‖ :=
          mul_le_mul_of_nonneg_left hle (by linarith only [hr_pos])
      _ < 1 * ‖1 + starRingEnd ℂ v_star * u‖ := mul_lt_mul_of_pos_right hr_lt hden_pos
      _ = ‖1 + starRingEnd ℂ v_star * u‖ := one_mul _
  have hzero_val : ((r : ℂ) * ((0 + v_star) / (1 + starRingEnd ℂ v_star * 0))) = q_star := by
    simp only [zero_add, mul_zero, add_zero, div_one, v_star]
    have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
      norm_cast
      exact mul_inv_cancel₀ (by linarith only [hr_pos])
    rw [← mul_assoc, hrr, one_mul]
  have hq_norm : ‖q_star‖ < 1 := hq_lt
  have hlog_eq : Complex.log ((1 + q_star) / (1 - q_star)) = w_star := by
    have he_re : 0 < (Complex.exp w_star).re := hw_re
    have he1_ne : Complex.exp w_star + 1 ≠ 0 := by
      intro h
      have : (Complex.exp w_star + 1).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.one_re] at this
      linarith only [he_re, this]
    have h_cay : (1 + q_star) / (1 - q_star) = Complex.exp w_star := by
      dsimp [q_star]
      field_simp [he1_ne]
      ring
    rw [h_cay]
    have hw_strip : w_star.im ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith only [(abs_lt.mp hw_im_lt).1, Real.pi_pos],
        by linarith only [(abs_lt.mp hw_im_lt).2, Real.pi_pos]⟩
    exact Complex.log_exp hw_strip.1 hw_strip.2.le
  have hψ0 : ((2 * φ_max / Real.pi : ℝ) : ℂ) *
      Complex.log ((1 + (r : ℂ) * ((0 + v_star) / (1 + starRingEnd ℂ v_star * 0))) /
        (1 - (r : ℂ) * ((0 + v_star) / (1 + starRingEnd ℂ v_star * 0)))) = z_star := by
    rw [hzero_val, hlog_eq]
    dsimp [w_star]
    rw [← mul_assoc]
    have hc : ((2 * φ_max / Real.pi : ℝ) : ℂ) * ((Real.pi / (2 * φ_max) : ℝ) : ℂ) = 1 := by
      norm_cast
      field_simp [Real.pi_ne_zero, hφ_pos.ne']
    rw [hc, one_mul]
  have hz_mid_add : (x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) + z_star =
      ζ_star 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, z_star]
      dsimp [x_mid]; linarith only [hsum_re]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, mul_zero, zero_add, z_star]
      ring
  have hz_mid_sub : (x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) - z_star =
      ζ_star 1 := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, z_star]
      dsimp [x_mid]; linarith only [hsum_re]
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, one_mul, mul_zero, zero_add, z_star]
      linarith only [hsum_im, hζ2_im]
  have hpi_tb3 : Real.pi * t_b ^ 3 < δ / 2 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have htb3_lt : t_b ^ 3 ≤ t_b / 64 := by
      rw [pow_succ']; nlinarith only [htb_pos, htb2_le]
    have htb3_nn : 0 ≤ t_b ^ 3 := pow_nonneg htb_pos.le 3
    calc Real.pi * t_b ^ 3 ≤ 4 * t_b ^ 3 := mul_le_mul_of_nonneg_right hpi4.le htb3_nn
      _ ≤ 4 * (t_b / 64) := by linarith only [htb3_lt]
      _ < δ / 2 := by linarith only [htb_pos, htb_δ]
  have hlog_tb : (2 / 3) * Real.log (1 / (2 * t_b)) ≥ K_L := by
    have h2tb_pos : 0 < 2 * t_b := by linarith only [htb_pos]
    have h2tb_le : 2 * t_b ≤ Real.exp (-(3 / 2) * K_L) / 2 := by linarith only [htb_exp]
    have hinv_ge : 2 * Real.exp ((3 / 2) * K_L) ≤ 1 / (2 * t_b) := by
      have hdiv := one_div_le_one_div_of_le h2tb_pos h2tb_le
      rw [one_div_div, div_eq_mul_inv, show -(3 / 2) * K_L = -((3 / 2) * K_L) by ring,
        Real.exp_neg, inv_inv, mul_comm] at hdiv
      linarith only [hdiv]
    have hgt_exp : Real.exp ((3 / 2) * K_L) ≤ 1 / (2 * t_b) := by
      have : 0 < Real.exp ((3 / 2) * K_L) := Real.exp_pos _
      linarith only [hinv_ge, this]
    have hlog_ge : (3 / 2) * K_L ≤ Real.log (1 / (2 * t_b)) := by
      rw [← Real.log_exp ((3 / 2) * K_L)]
      exact Real.log_le_log (Real.exp_pos _) hgt_exp
    linarith only [hlog_ge]
  have hδ_le1 : δ ≤ 1 := by linarith only [hδ_le_eta, hη_lt]
  refine ⟨⟨x_mid, δ, φ_max, v_star, t_b, r, U_u, hδ_pos, hδ_le1, hφ_lo, hφ_hi,
    ⟨htb_pos, htb_lt4⟩, rfl, hr_pos, hr_lt, hv_lt, hUu_open, hcb_sub, hm_denom_ne,
    hm_norm_lt⟩, rfl, hδ_le_eta, rfl, hpi_tb3, by dsimp [φ_max]; ring, ?_, ?_, ?_⟩
  · simpa [K_L] using hlog_tb
  · rw [hψ0]; exact hz_mid_add
  · rw [hψ0]; exact hz_mid_sub

noncomputable def edgePsi (S : EdgeDiscSetup) (u : ℂ) : ℂ :=
  let m := (u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)
  ((2 * S.φ_max / Real.pi : ℝ) : ℂ) *
    Complex.log ((1 + (S.r : ℂ) * m) / (1 - (S.r : ℂ) * m))

noncomputable def edgeZeta (S : EdgeDiscSetup) (η : ℝ) (ζ2 : ℂ) (u : ℂ) : Fin 3 → ℂ
  | 0 => (S.x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) + edgePsi S u
  | 1 => (S.x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) - edgePsi S u
  | 2 => ζ2

lemma edgePsi_im_abs_lt (S : EdgeDiscSetup) {u : ℂ} (hu : u ∈ S.U_u) :
    |(edgePsi S u).im| < S.φ_max := by
  dsimp [edgePsi]
  set m := (u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)
  set ξ := (1 + (S.r : ℂ) * m) / (1 - (S.r : ℂ) * m)
  have hrm_lt : ‖(S.r : ℂ) * m‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [S.hr_pos])]
    exact S.hm_norm_lt u hu
  have hξ_re : 0 < ξ.re := cayley_inv_re_pos hrm_lt
  have hξ_arg : |ξ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hξ_re)
  have him : (((2 * S.φ_max / Real.pi : ℝ) : ℂ) * Complex.log ξ).im =
      (2 * S.φ_max / Real.pi) * ξ.arg := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
  rw [him, abs_mul]
  have hφ_pos : 0 < S.φ_max := by linarith only [S.hφ_lo, Real.pi_pos]
  have hc_pos : 0 < 2 * S.φ_max / Real.pi := div_pos (by linarith only [hφ_pos]) Real.pi_pos
  rw [abs_of_pos hc_pos]
  calc (2 * S.φ_max / Real.pi) * |ξ.arg|
      < (2 * S.φ_max / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left hξ_arg hc_pos
    _ = S.φ_max := by field_simp [Real.pi_ne_zero]

lemma edgeZeta_im_mem (S : EdgeDiscSetup) {η : ℝ} (hη_pos : 0 < η)
    (hφ_eq : S.φ_max = (Real.pi - η) / 2 - S.δ) {ζ2 : ℂ} (hζ2 : ζ2.im ∈ Ioo 0 Real.pi)
    {u : ℂ} (hu : u ∈ S.U_u) (k : Fin 3) :
    (edgeZeta S η ζ2 u k).im ∈ Ioo 0 Real.pi := by
  have hψ := abs_lt.mp (edgePsi_im_abs_lt S hu)
  have hδ0 := S.hδ_pos
  fin_cases k
  · change (((S.x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) + edgePsi S u)).im ∈
      Ioo 0 Real.pi
    have him : ((S.x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) + edgePsi S u).im =
        (Real.pi + η) / 2 + (edgePsi S u).im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him]
    exact ⟨by linarith only [hψ.1, hφ_eq, hη_pos, hδ0], by linarith only [hψ.2, hφ_eq, hδ0]⟩
  · change (((S.x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) - edgePsi S u)).im ∈
      Ioo 0 Real.pi
    have him : ((S.x_mid : ℂ) + Complex.I * (((Real.pi + η) / 2 : ℝ) : ℂ) - edgePsi S u).im =
        (Real.pi + η) / 2 - (edgePsi S u).im := by
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
    rw [him]
    exact ⟨by linarith only [hψ.2, hφ_eq, hη_pos, hδ0], by linarith only [hψ.1, hφ_eq, hδ0]⟩
  · simpa [edgeZeta] using hζ2

lemma edgeZeta_sum (S : EdgeDiscSetup) {c η : ℝ} {ζ2 : ℂ}
    (hx : S.x_mid = (c - ζ2.re) / 2) (hζ2_im : ζ2.im = Real.pi - η) (u : ℂ) :
    ∑ k : Fin 3, edgeZeta S η ζ2 u k = (c : ℂ) + 2 * Real.pi * Complex.I := by
  rw [Fin.sum_univ_three]
  dsimp [edgeZeta]
  apply Complex.ext
  · simp [hx]
  · simp [hζ2_im]; ring

lemma contDiffOn_edgeDiscW (S : EdgeDiscSetup) (R₀ ε η : ℝ) {ζ2 : ℂ}
    (hη_pos : 0 < η) (hφ_eq : S.φ_max = (Real.pi - η) / 2 - S.δ)
    (hζ2 : ζ2.im ∈ Ioo 0 Real.pi) :
    ContDiffOn ℂ 1 (fun u => mobiusW R₀ ε (edgeZeta S η ζ2 u)) S.U_u := by
  have hψ_diff : DifferentiableOn ℂ (edgePsi S) S.U_u := by
    intro u hu
    have hm_den : 1 + starRingEnd ℂ S.v_star * u ≠ 0 := S.hm_denom_ne u hu
    have hm_diff : DifferentiableAt ℂ
        (fun w => (w + S.v_star) / (1 + starRingEnd ℂ S.v_star * w)) u := by
      fun_prop (disch := exact hm_den)
    set m := (u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)
    have hrm_lt : ‖(S.r : ℂ) * m‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [S.hr_pos])]
      exact S.hm_norm_lt u hu
    have h1m_ne : 1 - (S.r : ℂ) * m ≠ 0 := by
      intro h
      have h1 : (S.r : ℂ) * m = 1 := (sub_eq_zero.mp h).symm
      rw [h1, norm_one] at hrm_lt
      linarith only [hrm_lt]
    have hξ_diff : DifferentiableAt ℂ
        (fun w => (1 + (S.r : ℂ) * ((w + S.v_star) / (1 + starRingEnd ℂ S.v_star * w))) /
          (1 - (S.r : ℂ) * ((w + S.v_star) / (1 + starRingEnd ℂ S.v_star * w)))) u := by
      fun_prop (disch := exact h1m_ne)
    have hξ_slit :
        ((1 + (S.r : ℂ) * m) / (1 - (S.r : ℂ) * m)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (cayley_inv_re_pos hrm_lt))
    have hlog_diff : DifferentiableAt ℂ
        (fun w => Complex.log ((1 + (S.r : ℂ) * ((w + S.v_star) /
          (1 + starRingEnd ℂ S.v_star * w))) /
          (1 - (S.r : ℂ) * ((w + S.v_star) / (1 + starRingEnd ℂ S.v_star * w))))) u :=
      DifferentiableAt.clog hξ_diff hξ_slit
    exact ((differentiableAt_const _).mul hlog_diff).differentiableWithinAt
  have hζ_diff : ∀ k : Fin 3, DifferentiableOn ℂ (fun u => edgeZeta S η ζ2 u k) S.U_u := by
    intro k
    fin_cases k
    · exact ((differentiableOn_const _).add hψ_diff)
    · exact ((differentiableOn_const _).sub hψ_diff)
    · exact differentiableOn_const _
  have hW_diff : DifferentiableOn ℂ (fun u => mobiusW R₀ ε (edgeZeta S η ζ2 u)) S.U_u := by
    refine differentiableOn_pi.mpr fun k u hu => ?_
    have him : (edgeZeta S η ζ2 u k).im ∈ Ioo 0 Real.pi :=
      edgeZeta_im_mem S hη_pos hφ_eq hζ2 hu k
    have hden : Complex.exp (edgeZeta S η ζ2 u k) - 1 ≠ 0 := mobiusVal_denom_ne him
    have hk_diff := (hζ_diff k u hu).differentiableAt (S.hUu_open.mem_nhds hu)
    have hexp_diff : DifferentiableAt ℂ (fun w => Complex.exp (edgeZeta S η ζ2 w k)) u :=
      Complex.differentiableAt_exp.comp u hk_diff
    have hmob_diff : DifferentiableAt ℂ (fun w => mobiusVal (edgeZeta S η ζ2 w k)) u :=
      hexp_diff.div (hexp_diff.sub_const 1) hden
    exact ((differentiableAt_const _).mul hmob_diff).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun u => mobiusW R₀ ε (edgeZeta S η ζ2 u)) S.U_u :=
    S.hUu_open.analyticOn_iff_analyticOnNhd.mp (hW_diff.analyticOn S.hUu_open)
  intro u hu
  exact ((han u hu).contDiffAt (n := 1)).contDiffWithinAt

noncomputable def permFor (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  Classical.choose (permInv3Equiv_surj p)

private lemma permInv3_permFor (p : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) (k : Fin 3) :
    permInv3 (permFor p) W k = W (p k) := by
  rw [permInv3_eq_comp]
  have hp : permInv3Equiv (permFor p) = p := Classical.choose_spec (permInv3Equiv_surj p)
  rw [hp]

private lemma m5DomExtSet_subset_D_dom {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) (1 / 4)) :
    m5DomExtSet α ⊆ D_dom := by
  rintro W (hW | hW)
  · exact m5D1Domain3_subset_D_dom hW
  · obtain ⟨⟨j, ⟨θc, hθ⟩⟩, _, ⟨Z, hZ, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hW
    exact mem_D_dom_of_domW' hα hθ j hZ

private lemma real_exp_two_gt_six : (6 : ℝ) < Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith only [h]

private lemma real_exp_sub_one_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have h1 : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx
  have h2 := Complex.norm_exp_sub_one_le h1
  have h_eq : Complex.exp (x : ℂ) - 1 = ((Real.exp x - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; ring
  rw [h_eq, Complex.norm_real, Complex.norm_real] at h2
  simpa using h2

private lemma real_one_sub_cos_le (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at this
    linarith only [this]
  have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact sq_le_sq' (by linarith only [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2), hs]) hs
  linarith only [hcos, hsq]

private lemma complex_abs_arg_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |(1 + z).arg| ≤ 4 * ‖z‖ := by
  have hre_ge : 1 / 2 ≤ (1 + z).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1
    simp only [Complex.add_re, Complex.one_re]
    linarith only [this, hz]
  have hnorm_ge : 1 / 2 ≤ ‖1 + z‖ := le_trans hre_ge (Complex.re_le_norm _)
  have harg_lt : |(1 + z).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [hre_ge]))
  have hmul := Real.mul_le_sin (abs_nonneg (1 + z).arg) harg_lt.le
  have hsin_eq : Real.sin |(1 + z).arg| = |(1 + z).im| / ‖1 + z‖ := by
    have h1 : Real.sin |(1 + z).arg| = |Real.sin (1 + z).arg| := by
      rcases lt_trichotomy 0 (1 + z).arg with h | h | h
      · rw [abs_of_pos h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.le
          (Complex.arg_le_pi _))]
      · rw [← h, abs_zero, Real.sin_zero, abs_zero]
      · have hsin_pos : 0 < Real.sin (-(1 + z).arg) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith only [h])
            (by linarith only [(abs_lt.mp harg_lt).1, Real.pi_pos])
        rw [abs_of_neg h, ← neg_neg (Real.sin (1 + z).arg), ← Real.sin_neg, abs_neg,
          abs_of_pos hsin_pos]
    rw [h1, Complex.sin_arg, abs_div, abs_of_pos (by linarith only [hnorm_ge] : 0 < ‖1 + z‖)]
  have him_le : |(1 + z).im| ≤ ‖z‖ := by
    have : (1 + z).im = z.im := by simp
    rw [this]
    exact Complex.abs_im_le_norm z
  have hsin_le : Real.sin |(1 + z).arg| ≤ 2 * ‖z‖ := by
    rw [hsin_eq, div_le_iff₀ (by linarith only [hnorm_ge])]
    nlinarith only [him_le, hnorm_ge, norm_nonneg z]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h2_pos : 0 ≤ |(1 + z).arg| := abs_nonneg _
  have hle_pi : |(1 + z).arg| ≤ Real.pi * ‖z‖ := by
    have : 2 * |(1 + z).arg| ≤ Real.pi * (2 * ‖z‖) := by
      have h3 : (2 / Real.pi) * |(1 + z).arg| ≤ 2 * ‖z‖ := le_trans hmul hsin_le
      have h4 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero] at h4
      exact h4
    linarith only [this]
  nlinarith only [hle_pi, hpi4, norm_nonneg z]

private lemma complex_sqrt_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    let w := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z))
    w ^ 2 = 1 + z ∧ ‖w - 1‖ ≤ 6 * ‖z‖ := by
  intro w
  have hre_pos : 0 < (1 + z).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1
    simp only [Complex.add_re, Complex.one_re]
    linarith only [this, hz]
  have h1z_ne : 1 + z ≠ 0 := by
    intro h; rw [h] at hre_pos; simp at hre_pos
  have hw2 : w ^ 2 = 1 + z := by
    dsimp [w]
    rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (1 + z) +
      (1 / 2 : ℂ) * Complex.log (1 + z) = Complex.log (1 + z) by ring,
      Complex.exp_log h1z_ne]
  have hnorm_lo : 1 - ‖z‖ ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    simpa [sub_neg_eq_add, norm_one] using this
  have hnorm_hi : ‖1 + z‖ ≤ 1 + ‖z‖ := by
    have := norm_add_le (1 : ℂ) z
    simpa [norm_one] using this
  have hlog_re_hi : Real.log ‖1 + z‖ ≤ ‖z‖ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith only [norm_nonneg z] : 0 < 1 + ‖z‖)
    exact le_trans (Real.log_le_log (by linarith only [hz, hnorm_lo]) hnorm_hi)
      (by linarith only [h1])
  have hlog_re_lo : -Real.log ‖1 + z‖ ≤ 2 * ‖z‖ := by
    rw [← Real.log_inv]
    have hinv_le : ‖1 + z‖⁻¹ ≤ 1 + 2 * ‖z‖ := by
      rw [inv_le_comm₀ (by linarith only [hz, hnorm_lo]) (by positivity)]
      calc (1 + 2 * ‖z‖)⁻¹ ≤ 1 - ‖z‖ := by
            rw [← one_div, div_le_iff₀ (by positivity)]
            nlinarith only [hz, norm_nonneg z]
        _ ≤ ‖1 + z‖ := hnorm_lo
    have hlog_inv : Real.log ‖1 + z‖⁻¹ ≤ (1 + 2 * ‖z‖) - 1 :=
      le_trans (Real.log_le_log (inv_pos.mpr (by linarith only [hz, hnorm_lo])) hinv_le)
        (Real.log_le_sub_one_of_pos (by positivity))
    linarith only [hlog_inv]
  have hlog_re_abs : |(Complex.log (1 + z)).re| ≤ 2 * ‖z‖ := by
    rw [Complex.log_re]
    exact abs_le.mpr ⟨by linarith only [hlog_re_lo], by linarith only [hlog_re_hi, norm_nonneg z]⟩
  have hlog_im_abs : |(Complex.log (1 + z)).im| ≤ 4 * ‖z‖ := by
    rw [Complex.log_im]
    exact complex_abs_arg_one_add_le (by linarith only [hz])
  have hlog_norm : ‖Complex.log (1 + z)‖ ≤ 6 * ‖z‖ := by
    calc ‖Complex.log (1 + z)‖ ≤ |(Complex.log (1 + z)).re| + |(Complex.log (1 + z)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * ‖z‖ + 4 * ‖z‖ := add_le_add hlog_re_abs hlog_im_abs
      _ = 6 * ‖z‖ := by ring
  have hhalf_norm : ‖(1 / 2 : ℂ) * Complex.log (1 + z)‖ ≤ 3 * ‖z‖ := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith only [hlog_norm]
  have hw_sub := Complex.norm_exp_sub_one_le (by linarith only [hhalf_norm, hz] :
    ‖(1 / 2 : ℂ) * Complex.log (1 + z)‖ ≤ 1)
  exact ⟨hw2, by linarith only [hw_sub, hhalf_norm]⟩

private lemma mobiusVal_upper_approx {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) (hx : 2 ≤ w.re) :
    ‖mobiusVal w - 1‖ ≤ 2 * Real.exp (-w.re) := by
  have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne hw
  have h_eq : mobiusVal w - 1 = 1 / (Complex.exp w - 1) := by
    rw [mobiusVal]; field_simp [hd]; ring
  have hexp_ge : 2 ≤ Real.exp w.re := by
    have h1 := Real.add_one_le_exp w.re
    linarith only [h1, hx]
  have hden_ge : Real.exp w.re / 2 ≤ ‖Complex.exp w - 1‖ := by
    have htri := norm_sub_norm_le (Complex.exp w) (1 : ℂ)
    rw [Complex.norm_exp, norm_one] at htri
    linarith only [htri, hexp_ge]
  have hden_pos : 0 < Real.exp w.re / 2 := by positivity
  rw [h_eq, norm_div, norm_one]
  calc 1 / ‖Complex.exp w - 1‖ ≤ 1 / (Real.exp w.re / 2) :=
        one_div_le_one_div_of_le hden_pos hden_ge
    _ = 2 * Real.exp (-w.re) := by rw [Real.exp_neg]; ring

private lemma mobiusVal_lower_approx {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) (hx : w.re ≤ -2) :
    ‖mobiusVal w‖ ≤ 2 * Real.exp w.re ∧
      ‖mobiusVal w / (-Complex.exp w) - 1‖ ≤ 2 * Real.exp w.re := by
  have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne hw
  have hexp_neg_le : Real.exp w.re ≤ 1 / 3 := by
    have h1 := Real.add_one_le_exp (-w.re)
    have h2 : 3 ≤ Real.exp (-w.re) := by linarith only [h1, hx]
    have h3 : Real.exp w.re = (Real.exp (-w.re))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h3, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith only [h2]
  have hden_ge : 1 / 2 ≤ ‖Complex.exp w - 1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp w)
    rw [norm_one, Complex.norm_exp, norm_sub_rev] at htri
    linarith only [htri, hexp_neg_le]
  have h1 : ‖mobiusVal w‖ ≤ 2 * Real.exp w.re := by
    rw [mobiusVal, norm_div, Complex.norm_exp]
    calc Real.exp w.re / ‖Complex.exp w - 1‖ ≤ Real.exp w.re / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden_ge
      _ = 2 * Real.exp w.re := by ring
  have h2_eq : mobiusVal w / (-Complex.exp w) - 1 = -Complex.exp w / (Complex.exp w - 1) := by
    rw [mobiusVal]
    field_simp [hd, Complex.exp_ne_zero w]
    ring
  have h2 : ‖mobiusVal w / (-Complex.exp w) - 1‖ ≤ 2 * Real.exp w.re := by
    rw [h2_eq, norm_div, norm_neg, Complex.norm_exp]
    calc Real.exp w.re / ‖Complex.exp w - 1‖ ≤ Real.exp w.re / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden_ge
      _ = 2 * Real.exp w.re := by ring
  exact ⟨h1, h2⟩

lemma mobiusVal_neg_pi_approx {s ψ : ℝ} (hψ : ψ ∈ Ioo 0 (1 / 20)) :
    let r := Real.exp s / (Real.exp s + 1)
    ‖mobiusVal (s + Complex.I * (Real.pi - ψ)) - (r : ℂ)‖ ≤ 4 * ψ * r * (1 - r) := by
  intro r
  set w := (s : ℂ) + Complex.I * ((Real.pi - ψ : ℝ) : ℂ)
  have hw_im : w.im ∈ Ioo 0 Real.pi := by
    have : w.im = Real.pi - ψ := by dsimp [w]; simp
    rw [this]
    exact ⟨by linarith only [hψ.2, Real.pi_gt_three], by linarith only [hψ.1]⟩
  have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne hw_im
  have he_eq : Complex.exp w = -(Real.exp s : ℂ) * Complex.exp (-((ψ : ℂ) * Complex.I)) := by
    dsimp [w]
    rw [Complex.exp_add, Complex.ofReal_exp, mul_comm Complex.I, Complex.ofReal_sub,
      sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_eq_mul_inv, ← Complex.exp_neg]
    ring
  have hcos_gt : 1 / 2 < Real.cos ψ := by
    have := real_one_sub_cos_le ψ
    nlinarith only [this, hψ.1, hψ.2]
  have hden_re : (1 + Real.exp s) / 2 ≤ (1 - Complex.exp w).re := by
    rw [he_eq]
    have hre : (1 - -(Real.exp s : ℂ) * Complex.exp (-((ψ : ℂ) * Complex.I))).re =
        1 + Real.exp s * Real.cos ψ := by
      rw [show -((ψ : ℂ) * Complex.I) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg]
      ring
    rw [hre]
    have hes : 0 < Real.exp s := Real.exp_pos s
    nlinarith only [hcos_gt, hes]
  have hden_norm : (1 + Real.exp s) / 2 ≤ ‖Complex.exp w - 1‖ := by
    rw [norm_sub_rev]
    exact le_trans hden_re (Complex.re_le_norm _)
  have hnum_norm : ‖1 - Complex.exp (-((ψ : ℂ) * Complex.I))‖ ≤ 2 * ψ := by
    have hle : ‖-((ψ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hψ.1.le]
      linarith only [hψ.2]
    have h := Complex.norm_exp_sub_one_le hle
    rw [norm_sub_rev]
    simpa [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg hψ.1.le] using h
  have hdiff_eq : mobiusVal w - (r : ℂ) =
      ((Real.exp s : ℂ) * (1 - Complex.exp (-((ψ : ℂ) * Complex.I)))) /
        ((Complex.exp w - 1) * ((Real.exp s + 1 : ℝ) : ℂ)) := by
    dsimp [mobiusVal, r]
    have hes1 : ((Real.exp s : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < Real.exp s + 1).ne'
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    field_simp [hd, hes1]
    rw [he_eq]
    ring
  rw [show (s : ℂ) + Complex.I * ((Real.pi : ℂ) - (ψ : ℂ)) = w by
    dsimp [w]; push_cast; ring]
  rw [hdiff_eq, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos s).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp s + 1)]
  have hden_prod : (Real.exp s + 1) ^ 2 / 2 ≤ ‖Complex.exp w - 1‖ * (Real.exp s + 1) := by
    have hes1 : 0 ≤ Real.exp s + 1 := by positivity
    nlinarith only [hden_norm, hes1]
  have hnum_le : Real.exp s * ‖1 - Complex.exp (-((ψ : ℂ) * Complex.I))‖ ≤
      Real.exp s * (2 * ψ) :=
    mul_le_mul_of_nonneg_left hnum_norm (Real.exp_pos s).le
  have hr_eq : r * (1 - r) = Real.exp s / (Real.exp s + 1) ^ 2 := by
    dsimp [r]
    have hes1 : Real.exp s + 1 ≠ 0 := by positivity
    field_simp [hes1]; ring
  rw [show 4 * ψ * r * (1 - r) = 4 * ψ * (r * (1 - r)) by ring, hr_eq]
  have hes1_ne : Real.exp s + 1 ≠ 0 := by positivity
  calc Real.exp s * ‖1 - Complex.exp (-((ψ : ℂ) * Complex.I))‖ /
        (‖Complex.exp w - 1‖ * (Real.exp s + 1))
      ≤ (Real.exp s * (2 * ψ)) / ((Real.exp s + 1) ^ 2 / 2) :=
        div_le_div₀ (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) hψ.1.le))
          hnum_le (by positivity) hden_prod
    _ = 4 * ψ * (Real.exp s / (Real.exp s + 1) ^ 2) := by
        field_simp [hes1_ne]; ring

lemma mobiusVal_pos_zero_approx {s φ : ℝ} (hs : 0 < s) (hφ : φ ∈ Ioo 0 (1 / 20)) :
    let r₁ := Real.exp s / (Real.exp s - 1)
    ‖mobiusVal (s + Complex.I * φ) - (r₁ : ℂ)‖ ≤ 2 * φ * r₁ * (r₁ - 1) := by
  intro r₁
  set w := (s : ℂ) + Complex.I * (φ : ℂ)
  have hw_im : w.im ∈ Ioo 0 Real.pi := by
    have : w.im = φ := by dsimp [w]; simp
    rw [this]
    exact ⟨hφ.1, by linarith only [hφ.2, Real.pi_gt_three]⟩
  have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne hw_im
  have hes_gt : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hes_ne : Real.exp s - 1 ≠ 0 := by linarith only [hes_gt]
  have hr₁_eq : mobiusVal w - (r₁ : ℂ) =
      (r₁ : ℂ) * ((1 - Complex.exp (Complex.I * (φ : ℂ))) / (Complex.exp w - 1)) := by
    dsimp [mobiusVal, r₁]
    have hesc : ((Real.exp s : ℂ) - 1) ≠ 0 := by
      exact_mod_cast hes_ne
    have hew : Complex.exp w = (Real.exp s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
      dsimp [w]; rw [Complex.exp_add, Complex.ofReal_exp]
    rw [hew]
    have hd' : (Real.exp s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1 ≠ 0 := by rwa [← hew]
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hd', hesc]
    ring
  have hden_ge : Real.exp s - 1 ≤ ‖Complex.exp w - 1‖ := by
    have htri := norm_sub_norm_le (Complex.exp w) (1 : ℂ)
    have hnorm_w : ‖Complex.exp w‖ = Real.exp s := by
      dsimp [w]; rw [Complex.norm_exp]; simp
    rw [hnorm_w, norm_one] at htri
    exact htri
  have hnum_le : ‖1 - Complex.exp (Complex.I * (φ : ℂ))‖ ≤ 2 * φ := by
    rw [norm_sub_rev]
    have hle : ‖Complex.I * (φ : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_of_nonneg hφ.1.le]
      linarith only [hφ.2]
    have h := Complex.norm_exp_sub_one_le hle
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hφ.1.le] using h
  have hr1_pos : 0 ≤ r₁ := div_nonneg (Real.exp_pos s).le (by linarith only [hes_gt])
  have hr1_sub : r₁ - 1 = 1 / (Real.exp s - 1) := by
    dsimp [r₁]; field_simp [hes_ne]; ring
  change ‖mobiusVal w - (r₁ : ℂ)‖ ≤ 2 * φ * r₁ * (r₁ - 1)
  rw [hr₁_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr1_pos, hr1_sub]
  calc r₁ * (‖1 - Complex.exp (Complex.I * (φ : ℂ))‖ / ‖Complex.exp w - 1‖)
      ≤ r₁ * ((2 * φ) / (Real.exp s - 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by linarith only [hφ.1]) hnum_le
            (by linarith only [hes_gt]) hden_ge) hr1_pos
    _ = 2 * φ * r₁ * (1 / (Real.exp s - 1)) := by ring

lemma edgeDisc_case1_core {R₀ α M η ε δ L_x : ℝ} (hR : 0 < R₀)
    (hα_lo : ε ≤ α) (hα_ub : α ≤ 7 * Real.pi / 12) (hε0 : 0 < ε)
    (hM : 0 ≤ M) (hη0 : 0 < η) (hη_lt : η < 1 / 100) (hη_eps : η ≤ ε / 1000)
    (hδ0 : 0 < δ) (hLx : 3 * M + |Real.log (min δ (min η ε))| + 20 ≤ L_x)
    {ζ : Fin 3 → ℂ} (hζ0_re : L_x ≤ (ζ 0).re) (hζ1_re : (ζ 1).re ≤ -L_x)
    (hζ0_im : (ζ 0).im ∈ Ioo 0 Real.pi)
    (hζ1_im : (ζ 1).im ∈ Ioo (η + δ) (Real.pi - δ))
    (hζ2_im : (ζ 2).im = Real.pi - η) (hζ2_re : |(ζ 2).re| ≤ M) :
    mobiusW R₀ α ζ ∈ D_dom := by
  refine m5D1Domain3_subset_D_dom (mem_m5D1Domain3_of_invariantPermutedTube3 ?_)
  have hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi := fun k => by
    fin_cases k
    · change (ζ 0).im ∈ Ioo 0 Real.pi; exact hζ0_im
    · change (ζ 1).im ∈ Ioo 0 Real.pi
      exact ⟨by linarith only [hζ1_im.1, hη0, hδ0], by linarith only [hζ1_im.2, hδ0]⟩
    · change (ζ 2).im ∈ Ioo 0 Real.pi
      rw [hζ2_im]; exact ⟨by linarith only [hη_lt, Real.pi_gt_three], by linarith only [hη0]⟩
  let V := mobiusW R₀ α ζ
  have hV_rot : V = rotShift3 α (mobiusW R₀ 0 ζ) := by
    dsimp [V]; rw [mobiusW_rotShift3, zero_add]
  have hV_nr : ∀ k : Fin 3, V k ∉ nonnegRealRay := fun k => by
    have hca := (mobiusW_cutArg_mem hR hζ_im k).1
    have hnr := (mobiusW_cutArg_mem hR hζ_im k).2.2
    rw [hV_rot]
    exact (rotShift3_cutArg hnr ⟨by linarith only [hca.1, hα_ub, Real.pi_pos],
      by linarith only [hca.2, hα_lo, hε0]⟩).1
  have hV2_ca : cutArg (V 2) ∈ Ioo (Real.pi - η - α) (Real.pi - α) := by
    have hca2 := mobiusW_cutArg_mem hR hζ_im 2
    rw [hV_rot]
    dsimp [rotShift3]
    rw [(rotShift3_cutArg hca2.2.2 ⟨by linarith only [hca2.1.1, hα_ub, Real.pi_pos],
      by linarith only [hca2.1.2, hα_lo, hε0]⟩).2]
    rw [hζ2_im] at hca2
    exact ⟨by linarith only [hca2.2.1], by linarith only [hca2.1.2]⟩
  let K : ℝ := min δ (min η ε)
  have hK_pos : 0 < K := lt_min hδ0 (lt_min hη0 hε0)
  have hK_lt : K < 1 / 100 :=
    lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) hη_lt)
  have hlogK_neg : Real.log K < 0 := Real.log_neg hK_pos (by linarith only [hK_lt])
  have hLx_ge20 : 20 ≤ L_x := by
    have : 0 ≤ 3 * M + |Real.log K| := by positivity
    linarith only [hLx, this]
  have hexp_Lx : Real.exp (-L_x) ≤ Real.exp (-3 * M - 20) * K := by
    have h_abs : |Real.log K| = -Real.log K := abs_of_neg hlogK_neg
    have h1 : -L_x ≤ -3 * M - 20 + Real.log K := by
      change 3 * M + |Real.log K| + 20 ≤ L_x at hLx
      linarith only [hLx, h_abs]
    calc Real.exp (-L_x) ≤ Real.exp (-3 * M - 20 + Real.log K) := Real.exp_le_exp.mpr h1
      _ = Real.exp (-3 * M - 20) * K := by rw [Real.exp_add, Real.exp_log hK_pos]
  let U : Fin 3 → ℂ := fun k => mobiusVal (ζ k)
  have hU0 : ‖U 0 - 1‖ ≤ 2 * Real.exp (-L_x) := by
    have h := mobiusVal_upper_approx hζ0_im (by linarith only [hζ0_re, hLx_ge20] : 2 ≤ (ζ 0).re)
    exact le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hζ0_re]))
      (by norm_num))
  have hU1 := mobiusVal_lower_approx (hζ_im 1) (by linarith only [hζ1_re, hLx_ge20] : (ζ 1).re ≤ -2)
  have hU1_norm : ‖U 1‖ ≤ 2 * Real.exp (-L_x) :=
    le_trans hU1.1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hζ1_re) (by norm_num))
  have hU1_rel : ‖U 1 / (-Complex.exp (ζ 1)) - 1‖ ≤ 2 * Real.exp (-L_x) :=
    le_trans hU1.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hζ1_re) (by norm_num))
  let s₂ : ℝ := (ζ 2).re
  have hs₂_abs : |s₂| ≤ M := hζ2_re
  let E₀ : ℂ := (Real.exp (-s₂) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)
  have hE₀_ne : E₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.exp_ne_zero _)
  have hE₀_norm : ‖E₀‖ = Real.exp (-s₂) := by
    dsimp [E₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hE₀_ge : Real.exp (-M) ≤ ‖E₀‖ := by
    rw [hE₀_norm]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hs₂_abs).2])
  have hE₀_le : ‖E₀‖ ≤ Real.exp M := by
    rw [hE₀_norm]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hs₂_abs).1])
  let U2_inv : ℂ := 1 + E₀
  have hU2_inv_eq : U 2 * U2_inv = 1 := by
    have he2 : -Complex.exp (-ζ 2) = E₀ := by
      have hζ2_eq : ζ 2 = (s₂ : ℂ) + Complex.I * ((Real.pi - η : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₂, hζ2_im]
      rw [hζ2_eq]
      have : -((s₂ : ℂ) + Complex.I * ((Real.pi - η : ℝ) : ℂ)) =
          (-s₂ : ℝ) + ((η : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
      dsimp [E₀]; rw [Complex.ofReal_exp]; ring
    have hd2 : Complex.exp (ζ 2) - 1 ≠ 0 := mobiusVal_denom_ne (hζ_im 2)
    have hinv : U2_inv = (Complex.exp (ζ 2) - 1) / Complex.exp (ζ 2) := by
      dsimp [U2_inv]; rw [← he2, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero (ζ 2)]; ring
    dsimp [U, mobiusVal]
    rw [hinv]
    field_simp [hd2, Complex.exp_ne_zero (ζ 2)]
  have hU2_ne : U 2 ≠ 0 := mobiusVal_ne_zero (hζ_im 2)
  have hU2_inv_ne : U2_inv ≠ 0 := by
    intro h; rw [h, mul_zero] at hU2_inv_eq; exact one_ne_zero hU2_inv_eq.symm
  have hU2_inv_norm : ‖U2_inv‖ ≤ 1 + Real.exp M := by
    calc ‖1 + E₀‖ ≤ 1 + ‖E₀‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) E₀
      _ ≤ 1 + Real.exp M := by linarith only [hE₀_le]
  have hU2_inv_arg : U2_inv.arg ∈ Ioo 0 η := by
    have hcos_pos : 0 < Real.cos η :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hη0, Real.pi_pos],
        by linarith only [hη_lt, Real.pi_gt_three]⟩
    have hsin_pos : 0 < Real.sin η :=
      Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith only [hη_lt, Real.pi_gt_three])
    have hre : 0 < U2_inv.re := by
      have : U2_inv.re = 1 + Real.exp (-s₂) * Real.cos η := by
        dsimp [U2_inv, E₀]
        rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [this]
      nlinarith only [Real.exp_pos (-s₂), hcos_pos]
    have him : 0 < U2_inv.im := by
      have : U2_inv.im = Real.exp (-s₂) * Real.sin η := by
        dsimp [U2_inv, E₀]
        rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_im, zero_add, Complex.mul_im, Complex.add_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          zero_mul, add_zero]
      rw [this]
      exact mul_pos (Real.exp_pos _) hsin_pos
    have harg_pos : 0 < U2_inv.arg := (arg_mem_Ioo_zero_pi_of_im_pos him).1
    have harg_half : U2_inv.arg < Real.pi / 2 :=
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)) |> fun h => (abs_lt.mp h).2
    have hprod_im : (U2_inv * Complex.exp (-((η : ℂ) * Complex.I))).im < 0 := by
      have heq : U2_inv * Complex.exp (-((η : ℂ) * Complex.I)) =
          Complex.exp (-((η : ℂ) * Complex.I)) + (Real.exp (-s₂) : ℂ) := by
        dsimp [U2_inv, E₀]
        rw [add_mul, one_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
          mul_one]
      rw [heq]
      have him_eq : (Complex.exp (-((η : ℂ) * Complex.I)) + (Real.exp (-s₂) : ℂ)).im =
          -Real.sin η := by
        rw [show -((η : ℂ) * Complex.I) = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I]
        simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
          Real.sin_neg]
      linarith only [him_eq, hsin_pos]
    have hprod_arg : (U2_inv * Complex.exp (-((η : ℂ) * Complex.I))).arg = U2_inv.arg - η := by
      have hpolar : U2_inv * Complex.exp (-((η : ℂ) * Complex.I)) =
          (‖U2_inv‖ : ℂ) * Complex.exp (((U2_inv.arg - η : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I U2_inv]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hpolar, Complex.arg_real_mul _ (norm_pos_iff.mpr hU2_inv_ne), Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith only [harg_pos, hη_lt, Real.pi_gt_three],
            by linarith only [harg_half, hη0, Real.pi_pos]⟩]
    have h_neg : (U2_inv * Complex.exp (-((η : ℂ) * Complex.I))).arg < 0 :=
      Complex.arg_neg_iff.mpr hprod_im
    exact ⟨harg_pos, by linarith only [hprod_arg, h_neg]⟩
  let S_c : ℂ := (U 0 - U 2 - U 1) / U 2
  let P_c : ℂ := U 1 / U 2
  have hS_eq : S_c = E₀ + (U 0 - 1 - U 1) * U2_inv := by
    dsimp [S_c]
    have hdiv : ∀ z : ℂ, z / U 2 = z * U2_inv := fun z => by
      rw [div_eq_iff hU2_ne, mul_assoc, mul_comm U2_inv, hU2_inv_eq, mul_one]
    rw [hdiv, show (U 0 - U 2 - U 1) * U2_inv =
        (U2_inv - 1) + (1 - U 2 * U2_inv) + (U 0 - 1 - U 1) * U2_inv by ring,
      hU2_inv_eq, sub_self, add_zero]
    dsimp [U2_inv]; ring
  have hP_eq : P_c = U 1 * U2_inv := by
    dsimp [P_c]; rw [div_eq_iff hU2_ne, mul_assoc, mul_comm U2_inv, hU2_inv_eq, mul_one]
  have h_rexp : 1 + Real.exp M ≤ 2 * Real.exp M := by
    have : 1 ≤ Real.exp M := Real.one_le_exp hM
    linarith only [this]
  have h_e20 : 10000 * Real.exp (-20) ≤ 1 / 1000 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num) 12
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have h_gt : (10000000 : ℝ) ≤ Real.exp 20 := by linarith only [hsum]
    rw [Real.exp_neg]
    have h_inv : (Real.exp 20)⁻¹ ≤ (10000000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h_gt
    linarith only [h_inv]
  have hES_norm : ‖S_c / E₀ - 1‖ ≤ K / 2000 := by
    have hsub : S_c / E₀ - 1 = (U 0 - 1 - U 1) * U2_inv / E₀ := by
      rw [hS_eq, add_div, div_self hE₀_ne]; ring
    rw [hsub, norm_div, norm_mul]
    have hdiff_u : ‖U 0 - 1 - U 1‖ ≤ 4 * Real.exp (-L_x) := by
      calc ‖(U 0 - 1) - U 1‖ ≤ ‖U 0 - 1‖ + ‖U 1‖ := norm_sub_le _ _
        _ ≤ 2 * Real.exp (-L_x) + 2 * Real.exp (-L_x) := add_le_add hU0 hU1_norm
        _ = 4 * Real.exp (-L_x) := by ring
    calc ‖U 0 - 1 - U 1‖ * ‖U2_inv‖ / ‖E₀‖
        ≤ (4 * Real.exp (-L_x)) * (2 * Real.exp M) / Real.exp (-M) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul hdiff_u (le_trans hU2_inv_norm h_rexp) (norm_nonneg _) (by positivity))
            (Real.exp_pos _) hE₀_ge
      _ = 8 * Real.exp (2 * M) * Real.exp (-L_x) := by
          rw [div_eq_mul_inv, ← Real.exp_neg (-M), neg_neg, show (2 : ℝ) * M = M + M by ring,
            Real.exp_add]; ring
      _ ≤ 8 * Real.exp (2 * M) * (Real.exp (-3 * M - 20) * K) := by gcongr
      _ = 8 * Real.exp (-M) * (Real.exp (-20) * K) := by
          calc 8 * Real.exp (2 * M) * (Real.exp (-3 * M - 20) * K)
              = 8 * (Real.exp (2 * M) * Real.exp (-3 * M - 20)) * K := by ring
            _ = 8 * Real.exp (-M + (-20)) * K := by
                rw [← Real.exp_add, show 2 * M + (-3 * M - 20) = -M + (-20) by ring]
            _ = 8 * Real.exp (-M) * (Real.exp (-20) * K) := by rw [Real.exp_add]; ring
      _ ≤ 8 * 1 * (Real.exp (-20) * K) := by
          have h1 : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hM])
          gcongr
      _ ≤ K / 2000 := by nlinarith only [h_e20, hK_pos]
  have hP_norm : ‖4 * P_c / E₀ ^ 2‖ ≤ K / 2000 := by
    rw [hP_eq, norm_div, norm_mul, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc 4 * (‖U 1‖ * ‖U2_inv‖) / ‖E₀‖ ^ 2
        ≤ 4 * ((2 * Real.exp (-L_x)) * (2 * Real.exp M)) / (Real.exp (-M)) ^ 2 := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
          · gcongr; exact le_trans hU2_inv_norm h_rexp
          · exact sq_le_sq' (by linarith only [hE₀_ge, Real.exp_pos (-M)]) hE₀_ge
      _ = 16 * Real.exp (3 * M) * Real.exp (-L_x) := by
          have h_sq : (Real.exp (-M)) ^ 2 = Real.exp (-2 * M) := by
            rw [sq, ← Real.exp_add, show -M + -M = -2 * M by ring]
          rw [h_sq, div_eq_mul_inv, ← Real.exp_neg (-2 * M),
            show -(-2 * M) = 2 * M by ring,
            show (3 : ℝ) * M = M + 2 * M by ring, Real.exp_add]; ring
      _ ≤ 16 * Real.exp (3 * M) * (Real.exp (-3 * M - 20) * K) := by gcongr
      _ = 16 * Real.exp (-20) * K := by
          calc 16 * Real.exp (3 * M) * (Real.exp (-3 * M - 20) * K)
              = 16 * (Real.exp (3 * M) * Real.exp (-3 * M - 20)) * K := by ring
            _ = 16 * Real.exp (-20) * K := by
                rw [← Real.exp_add, show 3 * M + (-3 * M - 20) = -20 by ring]
      _ ≤ K / 2000 := by nlinarith only [h_e20, hK_pos]
  let z_disc : ℂ := (S_c / E₀) ^ 2 - 1 - 4 * P_c / E₀ ^ 2
  have hz_disc : ‖z_disc‖ ≤ K / 500 := by
    let eS := S_c / E₀ - 1
    have h1 : (S_c / E₀) ^ 2 - 1 = eS * (eS + 2) := by dsimp [eS]; ring
    have heS_le : ‖eS‖ ≤ K / 2000 := hES_norm
    have heS2_le : ‖eS + 2‖ ≤ 3 := by
      calc ‖eS + 2‖ ≤ ‖eS‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ K / 2000 + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith only [heS_le]
        _ ≤ 3 := by linarith only [hK_lt]
    calc ‖z_disc‖ ≤ ‖(S_c / E₀) ^ 2 - 1‖ + ‖4 * P_c / E₀ ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖eS‖ * ‖eS + 2‖ + K / 2000 := by rw [h1, norm_mul]; linarith only [hP_norm]
      _ ≤ (K / 2000) * 3 + K / 2000 := by gcongr
      _ ≤ K / 500 := by linarith only [hK_pos]
  obtain ⟨hsq_w, hsub_w⟩ :=
    complex_sqrt_one_add (by linarith only [hz_disc, hK_lt] : ‖z_disc‖ ≤ 1 / 8)
  set w_sqrt := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z_disc))
  let q_root : ℂ := E₀ * w_sqrt
  have hq_sq : q_root ^ 2 = S_c ^ 2 - 4 * P_c := by
    dsimp [q_root]
    rw [mul_pow, hsq_w]
    dsimp [z_disc]
    field_simp [hE₀_ne]
    ring
  let t₁ : ℂ := (S_c + q_root) / 2
  let e_t1 : ℂ := ((S_c / E₀ - 1) + (w_sqrt - 1)) / 2
  have ht1_eq : t₁ = E₀ * (1 + e_t1) := by
    dsimp [t₁, q_root, e_t1]; field_simp [hE₀_ne]; ring
  have het1_norm : ‖e_t1‖ ≤ K / 80 := by
    dsimp [e_t1]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖(S_c / E₀ - 1) + (w_sqrt - 1)‖ ≤ K / 2000 + 6 * (K / 500) :=
      le_trans (norm_add_le _ _) (add_le_add hES_norm (by linarith only [hsub_w, hz_disc]))
    linarith only [h1, hK_pos]
  have het1_half : ‖e_t1‖ ≤ 1 / 2 := by linarith only [het1_norm, hK_lt]
  have h1et1_ne : 1 + e_t1 ≠ 0 := by
    intro h
    have := norm_sub_norm_le (1 : ℂ) (-e_t1)
    rw [sub_neg_eq_add, h, norm_zero, norm_neg, norm_one] at this
    linarith only [this, het1_half]
  have ht1_ne : t₁ ≠ 0 := by rw [ht1_eq]; exact mul_ne_zero hE₀_ne h1et1_ne
  let t₂ : ℂ := P_c / t₁
  have ht12_sum : t₁ + t₂ = S_c := by
    have hmul_sum : (t₁ + t₂) * t₁ = S_c * t₁ := by
      dsimp [t₂]; rw [add_mul, div_mul_cancel₀ _ ht1_ne]; dsimp [t₁]
      rw [show ((S_c + q_root) / 2) * ((S_c + q_root) / 2) + P_c =
          (2 * S_c * (S_c + q_root) - (S_c ^ 2 - 4 * P_c - q_root ^ 2)) / 4 by ring,
        hq_sq, sub_self, sub_zero]
      ring
    exact mul_right_cancel₀ ht1_ne hmul_sum
  have ht12_prod : t₁ * t₂ = P_c := by
    dsimp [t₂]; exact mul_div_cancel₀ P_c ht1_ne
  have ht1_arg_eq : t₁.arg = η + (1 + e_t1).arg ∧ t₁.arg ∈ Ioo 0 (ε / 4) := by
    have harg_e := complex_abs_arg_one_add_le het1_half
    have h_e_ub : |(1 + e_t1).arg| ≤ K / 20 := by
      have : ‖e_t1‖ ≤ K / 80 := het1_norm
      linarith only [harg_e, this]
    have hK_eta : K ≤ η := le_trans (min_le_right _ _) (min_le_left _ _)
    have hK_eps : K ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
    have ha := abs_le.mp h_e_ub
    have hθ_mem : η + (1 + e_t1).arg ∈ Ioo 0 (ε / 4) :=
      ⟨by linarith only [ha.1, hK_eta, hη0], by linarith only [ha.2, hη_eps, hK_eps, hη0]⟩
    have h1et1_pos : 0 < ‖1 + e_t1‖ := norm_pos_iff.mpr h1et1_ne
    have ht1_polar : t₁ = ((Real.exp (-s₂) * ‖1 + e_t1‖ : ℝ) : ℂ) *
        Complex.exp (((η + (1 + e_t1).arg : ℝ) : ℂ) * Complex.I) := by
      rw [ht1_eq]
      conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I (1 + e_t1)]
      dsimp [E₀]
      rw [mul_assoc, mul_left_comm (Complex.exp ((η : ℂ) * Complex.I)) (‖1 + e_t1‖ : ℂ)]
      have h1 : (Real.exp (-s₂) : ℂ) * ((‖1 + e_t1‖ : ℂ) *
          (Complex.exp ((η : ℂ) * Complex.I) * Complex.exp (((1 + e_t1).arg : ℂ) * Complex.I))) =
          ((Real.exp (-s₂) * ‖1 + e_t1‖ : ℝ) : ℂ) *
            Complex.exp (((η + (1 + e_t1).arg : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, Complex.ofReal_mul]
        rw [show ((η : ℂ) * Complex.I + ((1 + e_t1).arg : ℂ) * Complex.I) =
            (((η + (1 + e_t1).arg : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        ring
      exact h1
    have hR_pos : 0 < Real.exp (-s₂) * ‖1 + e_t1‖ := mul_pos (Real.exp_pos _) h1et1_pos
    have harg_eq : t₁.arg = η + (1 + e_t1).arg := by
      rw [ht1_polar, Complex.arg_real_mul _ hR_pos, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith only [hθ_mem.1, Real.pi_pos],
            by linarith only [hθ_mem.2, hα_ub, hα_lo, Real.pi_pos]⟩]
    exact ⟨harg_eq, by rw [harg_eq]; exact hθ_mem⟩
  let e_u1 : ℂ := U 1 / (-Complex.exp (ζ 1)) - 1
  have heu1_norm : ‖e_u1‖ ≤ K / 2000 := by
    calc ‖e_u1‖ ≤ 2 * Real.exp (-L_x) := hU1_rel
      _ ≤ 2 * (Real.exp (-3 * M - 20) * K) := by gcongr
      _ = 2 * Real.exp (-3 * M) * (Real.exp (-20) * K) := by
          rw [show (-3 : ℝ) * M - 20 = -3 * M + (-20) by ring, Real.exp_add]; ring
      _ ≤ 2 * 1 * (Real.exp (-20) * K) := by
          have : Real.exp (-3 * M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hM])
          gcongr
      _ ≤ K / 2000 := by nlinarith only [h_e20, hK_pos]
  have heu1_half : ‖e_u1‖ ≤ 1 / 2 := by linarith only [heu1_norm, hK_lt]
  have h1eu1_ne : 1 + e_u1 ≠ 0 := by
    intro h
    have := norm_sub_norm_le (1 : ℂ) (-e_u1)
    rw [sub_neg_eq_add, h, norm_zero, norm_neg, norm_one] at this
    linarith only [this, heu1_half]
  let θ₂ : ℝ := ((ζ 1).im - Real.pi) + (1 + e_u1).arg + U2_inv.arg - t₁.arg
  have hθ₂_mem : θ₂ ∈ Ioo (-Real.pi + δ / 2) (-δ / 2) := by
    have hK_δ : K ≤ δ := min_le_left _ _
    have h_eu1 : |(1 + e_u1).arg| ≤ δ / 500 := by
      have h1 := complex_abs_arg_one_add_le heu1_half
      have h2 : ‖e_u1‖ ≤ K / 2000 := heu1_norm
      linarith only [h1, h2, hK_δ]
    have h_et1 : |(1 + e_t1).arg| ≤ δ / 20 := by
      have h1 := complex_abs_arg_one_add_le het1_half
      have h2 : ‖e_t1‖ ≤ K / 80 := het1_norm
      linarith only [h1, h2, hK_δ]
    have heu1_b := abs_le.mp h_eu1
    have het1_b := abs_le.mp h_et1
    dsimp [θ₂]
    rw [ht1_arg_eq.1]
    exact ⟨by linarith only [hζ1_im.1, hU2_inv_arg.1, heu1_b.1, het1_b.2, hδ0],
      by linarith only [hζ1_im.2, hU2_inv_arg.2, heu1_b.2, het1_b.1, hδ0]⟩
  have hθ₂_strip : θ₂ ∈ Ioo (-Real.pi) 0 :=
    ⟨by linarith only [hθ₂_mem.1, hδ0], by linarith only [hθ₂_mem.2, hδ0]⟩
  let R₂ : ℝ := Real.exp (ζ 1).re * ‖1 + e_u1‖ * ‖U2_inv‖ / ‖t₁‖
  have hR₂_pos : 0 < R₂ :=
    div_pos (mul_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h1eu1_ne))
      (norm_pos_iff.mpr hU2_inv_ne)) (norm_pos_iff.mpr ht1_ne)
  have ht2_polar : t₂ = (R₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    have hU1_eq : U 1 = (-Complex.exp (ζ 1)) * (1 + e_u1) := by
      dsimp [e_u1]
      have hne : -Complex.exp (ζ 1) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
      field_simp [hne]; ring
    have hneg_exp1 : -Complex.exp (ζ 1) =
        (Real.exp (ζ 1).re : ℂ) * Complex.exp ((((ζ 1).im - Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hz1 : ζ 1 = ((ζ 1).re : ℂ) + ((ζ 1).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hz1, Complex.exp_add, ← Complex.ofReal_exp]
      rw [show (((ζ 1).im - Real.pi : ℝ) : ℂ) * Complex.I =
          ((ζ 1).im : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    have ht1_pol : t₁ = (‖t₁‖ : ℂ) * Complex.exp ((t₁.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I t₁).symm
    have hU2_pol : U2_inv = (‖U2_inv‖ : ℂ) * Complex.exp ((U2_inv.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I U2_inv).symm
    have heu1_pol : 1 + e_u1 = (‖1 + e_u1‖ : ℂ) * Complex.exp (((1 + e_u1).arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (1 + e_u1)).symm
    dsimp [t₂]
    rw [hP_eq, hU1_eq, hneg_exp1, heu1_pol, hU2_pol]
    conv_lhs => rhs; rw [ht1_pol]
    have ht1n : (‖t₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ht1_ne).ne'
    have hmul : ((Real.exp (ζ 1).re : ℂ) *
          Complex.exp ((((ζ 1).im - Real.pi : ℝ) : ℂ) * Complex.I)) *
          ((‖1 + e_u1‖ : ℂ) * Complex.exp (((1 + e_u1).arg : ℂ) * Complex.I)) *
          ((‖U2_inv‖ : ℂ) * Complex.exp ((U2_inv.arg : ℂ) * Complex.I)) /
          ((‖t₁‖ : ℂ) * Complex.exp ((t₁.arg : ℂ) * Complex.I)) =
        (((Real.exp (ζ 1).re * ‖1 + e_u1‖ * ‖U2_inv‖ / ‖t₁‖ : ℝ) : ℂ)) *
          (Complex.exp ((((ζ 1).im - Real.pi : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((1 + e_u1).arg : ℂ) * Complex.I) *
            Complex.exp ((U2_inv.arg : ℂ) * Complex.I) /
            Complex.exp ((t₁.arg : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    have hθ₂_eq : (((ζ 1).im - Real.pi : ℝ) : ℂ) * Complex.I +
        ((1 + e_u1).arg : ℂ) * Complex.I + (U2_inv.arg : ℂ) * Complex.I -
        (t₁.arg : ℂ) * Complex.I = (θ₂ : ℂ) * Complex.I := by
      dsimp [θ₂]; push_cast; ring
    exact congrArg (fun a : ℂ => (R₂ : ℂ) * Complex.exp a) hθ₂_eq
  have ht2_ne : t₂ ≠ 0 := by
    rw [ht2_polar]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR₂_pos.ne') (Complex.exp_ne_zero _)
  have ht2_arg_eq : t₂.arg = θ₂ := by
    rw [ht2_polar, Complex.arg_real_mul _ hR₂_pos, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨hθ₂_strip.1, by linarith only [hθ₂_strip.2, Real.pi_pos]⟩]
  let πp := permFor (Equiv.swap 0 2)
  have hperm0 : permInv3 πp V 0 = V 2 := by
    rw [permInv3_permFor]; simp only [Equiv.swap_apply_left]
  have hperm1 : permInv3 πp V 1 = V 1 := by
    rw [permInv3_permFor]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by norm_num))
      (Fin.ne_of_val_ne (by norm_num))]
  have hperm2 : permInv3 πp V 2 = V 0 := by
    rw [permInv3_permFor]; simp only [Equiv.swap_apply_right]
  have hscale_ne : (R₀ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hV_sum : (permInv3 πp V 2 - permInv3 πp V 0 - permInv3 πp V 1) / permInv3 πp V 0 = S_c := by
    rw [hperm0, hperm1, hperm2]
    have hV_eq : ∀ k : Fin 3, V k = ((R₀ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) * U k :=
      fun _ => rfl
    simp only [hV_eq]
    dsimp [S_c]
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.exp_ne_zero, hU2_ne]
  have hV_prod : permInv3 πp V 1 / permInv3 πp V 0 = P_c := by
    rw [hperm0, hperm1]
    have hV_eq : ∀ k : Fin 3, V k = ((R₀ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) * U k :=
      fun _ => rfl
    simp only [hV_eq]
    dsimp [P_c]
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.exp_ne_zero, hU2_ne]
  refine mem_invariantPermutedTube3_of_perm_quadRoots_phase πp
    (by rw [hperm0]; exact hV_nr 2) (by rw [hperm1]; exact hV_nr 1) ht1_ne ht2_ne
    t₁.arg t₂.arg (Complex.norm_mul_exp_arg_mul_I t₁).symm
    (Complex.norm_mul_exp_arg_mul_I t₂).symm
    (ht12_sum.trans hV_sum.symm) (ht12_prod.trans hV_prod.symm) ?_ ?_ ?_ ?_
  · rw [max_eq_right ht1_arg_eq.2.1.le, min_eq_left (by linarith only [ht1_arg_eq.2.1])]
    linarith only [ht1_arg_eq.2.2, hα_lo, hα_ub, Real.pi_pos]
  · rw [ht2_arg_eq, max_eq_left hθ₂_strip.2.le, min_eq_right (by linarith only [hθ₂_strip.2])]
    linarith only [hθ₂_strip.1]
  · rw [ht2_arg_eq, max_eq_right ht1_arg_eq.2.1.le, max_eq_left hθ₂_strip.2.le, add_zero, hperm0]
    linarith only [ht1_arg_eq.2.2, hε0, hα_lo, hV2_ca.2]
  · rw [ht2_arg_eq, min_eq_left (by linarith only [ht1_arg_eq.2.1]),
      min_eq_right (by linarith only [hθ₂_strip.2]), hperm0]
    linarith only [hV2_ca.1, hα_ub, hη_lt, hθ₂_strip.1, Real.pi_gt_three]

lemma domM_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : 0 < domM α := by
  dsimp [domM, domDelta]
  have h1 : 1 < 1024 / α := by rw [one_lt_div hα0]; linarith only [hα1]
  have hlog : 0 < Real.log (1024 / α) := Real.log_pos h1
  have habs : 0 ≤ 2 * |Real.log (α / (16 * Real.pi))| + 2 * |Real.log (α / (32 * Real.pi))| := by
    positivity
  linarith only [hlog, habs]

lemma sigmaPole_lt_half {ε : ℝ} (hε : ε ∈ Ioo 0 (Real.pi / 4)) :
    sigmaPole ε < 1 / 2 := by
  dsimp [sigmaPole]
  have hdom : 0 < domM (ε / 4) :=
    domM_pos (by linarith only [hε.1]) (by linarith only [hε.2, Real.pi_lt_four])
  have hlt : -domM (ε / 4) - 4 < -1 := by linarith only [hdom]
  have hexp1 : Real.exp (-1) < 1 / 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith only [h]
  exact lt_trans (Real.exp_lt_exp.mpr hlt) hexp1

lemma edgeDisc_case2_im_bound (S : EdgeDiscSetup) {u : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (hm_im : S.t_b < |((u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)).im|)
    (hpi_tb3 : Real.pi * S.t_b ^ 3 < S.δ / 2) :
    S.φ_max - S.δ / 2 < |(edgePsi S u).im| := by
  have hu_cb : u ∈ S.U_u := S.hcb_sub (by
    simpa [Metric.mem_closedBall, Metric.mem_sphere] using (mem_sphere_iff_norm.mp hu).le)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  set m := (u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)
  have hm_den : 1 + starRingEnd ℂ S.v_star * u ≠ 0 := S.hm_denom_ne u hu_cb
  have hm_norm : ‖m‖ = 1 := by
    have hid := blaschke_norm_sq_identity S.v_star u
    rw [hu_norm, one_pow, sub_self, mul_zero, sub_eq_zero] at hid
    have hsq : ‖m‖ ^ 2 = 1 := by
      dsimp [m]; rw [norm_div, div_pow, ← hid, div_self]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hm_den)
    nlinarith only [hsq, norm_nonneg m]
  set ξ := (1 + (S.r : ℂ) * m) / (1 - (S.r : ℂ) * m)
  have hrm_lt : ‖(S.r : ℂ) * m‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [S.hr_pos]), hm_norm,
      mul_one]
    exact S.hr_lt
  have hξ_re_pos : 0 < ξ.re := cayley_inv_re_pos hrm_lt
  have hξ_ne : ξ ≠ 0 := by intro h; rw [h] at hξ_re_pos; simp at hξ_re_pos
  have h1rm_ne : 1 - (S.r : ℂ) * m ≠ 0 := by
    intro h
    have h1 : (S.r : ℂ) * m = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hrm_lt
    linarith only [hrm_lt]
  have hξ_re_eq : ξ.re = (1 - S.r ^ 2) / ‖1 - (S.r : ℂ) * m‖ ^ 2 := by
    have hrm2 : ((S.r : ℂ) * m).re * ((S.r : ℂ) * m).re +
        ((S.r : ℂ) * m).im * ((S.r : ℂ) * m).im = S.r ^ 2 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [S.hr_pos]), hm_norm, mul_one]
    have hnum : (1 + (S.r : ℂ) * m).re * (1 - (S.r : ℂ) * m).re +
        (1 + (S.r : ℂ) * m).im * (1 - (S.r : ℂ) * m).im = 1 - S.r ^ 2 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
        Complex.one_im, zero_add, zero_sub]
      linear_combination -hrm2
    dsimp [ξ]
    rw [Complex.div_re, ← add_div, ← Complex.sq_norm, hnum]
  have hξ_im_eq : |ξ.im| = 2 * S.r * |m.im| / ‖1 - (S.r : ℂ) * m‖ ^ 2 := by
    dsimp [ξ]
    rw [cayley_inv_im_eq ((S.r : ℂ) * m), abs_div,
      abs_of_pos (pow_pos (norm_pos_iff.mpr h1rm_ne) 2)]
    have hrm_im : ((S.r : ℂ) * m).im = S.r * m.im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hrm_im, mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith only [S.hr_pos])]
  have hξ_im_pos : 0 < |ξ.im| := by
    rw [hξ_im_eq]
    exact div_pos (mul_pos (by linarith only [S.hr_pos]) (lt_trans S.htb.1 hm_im))
      (pow_pos (norm_pos_iff.mpr h1rm_ne) 2)
  have hratio : ξ.re / |ξ.im| ≤ 2 * S.t_b ^ 3 := by
    rw [hξ_re_eq, hξ_im_eq, div_div_div_cancel_right₀
      (pow_pos (norm_pos_iff.mpr h1rm_ne) 2).ne']
    have h1mr : 1 - S.r ^ 2 = S.t_b ^ 4 * (1 + S.r) := by rw [S.hr_eq]; ring
    rw [h1mr]
    have hnum_le : S.t_b ^ 4 * (1 + S.r) ≤ 2 * S.t_b ^ 4 := by
      have : 0 ≤ S.t_b ^ 4 := pow_nonneg S.htb.1.le 4
      nlinarith only [this, S.hr_lt]
    have hden_ge : S.t_b ≤ 2 * S.r * |m.im| := by
      have h2r : 1 < 2 * S.r := by linarith only [S.hr_pos]
      nlinarith only [h2r, hm_im, S.htb.1]
    calc S.t_b ^ 4 * (1 + S.r) / (2 * S.r * |m.im|)
        ≤ (2 * S.t_b ^ 4) / S.t_b :=
          div_le_div₀ (by positivity) hnum_le S.htb.1 hden_ge
      _ = 2 * S.t_b ^ 3 := by
          rw [show S.t_b ^ 4 = S.t_b ^ 3 * S.t_b by ring, ← mul_assoc,
            mul_div_cancel_right₀ _ S.htb.1.ne']
  have harg_lt : |ξ.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hξ_re_pos)
  let θ := Real.pi / 2 - |ξ.arg|
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith only [harg_lt]
  have hθ_le : θ ≤ Real.pi / 2 := by dsimp [θ]; linarith only [abs_nonneg ξ.arg]
  have hmul_sin := Real.mul_le_sin hθ_nn hθ_le
  have hsin_eq : Real.sin θ = ξ.re / ‖ξ‖ := by
    dsimp [θ]
    rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hξ_ne]
  have hcos_le : ξ.re / ‖ξ‖ ≤ ξ.re / |ξ.im| :=
    div_le_div_of_nonneg_left hξ_re_pos.le hξ_im_pos (Complex.abs_im_le_norm ξ)
  have hθ_ub : θ ≤ Real.pi * S.t_b ^ 3 := by
    rw [hsin_eq] at hmul_sin
    have h1 : (2 / Real.pi) * θ ≤ 2 * S.t_b ^ 3 := le_trans hmul_sin (le_trans hcos_le hratio)
    have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero] at h2
    linarith only [h2]
  have hpsi_im : |(edgePsi S u).im| = (2 * S.φ_max / Real.pi) * |ξ.arg| := by
    dsimp [edgePsi]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im,
      abs_mul, abs_of_pos (div_pos (by linarith only [S.hφ_lo, Real.pi_pos]) Real.pi_pos)]
  rw [hpsi_im]
  have harg_ge : Real.pi / 2 - θ = |ξ.arg| := by dsimp [θ]; ring
  rw [← harg_ge]
  have hcoef_lt1 : 2 * S.φ_max / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]; linarith only [S.hφ_hi]
  have hsub_lt : (2 * S.φ_max / Real.pi) * θ < S.δ / 2 := by
    calc (2 * S.φ_max / Real.pi) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hcoef_lt1.le hθ_nn
      _ = θ := one_mul _
      _ ≤ Real.pi * S.t_b ^ 3 := hθ_ub
      _ < S.δ / 2 := hpi_tb3
  have heq : (2 * S.φ_max / Real.pi) * (Real.pi / 2 - θ) =
      S.φ_max - (2 * S.φ_max / Real.pi) * θ := by
    field_simp [Real.pi_ne_zero]
  rw [heq]
  linarith only [hsub_lt]

lemma edgeDisc_case2A_mem_D_dom {R₀ α ε η : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hα_lo : ε ≤ α) (hα_ub : α ≤ 7 * Real.pi / 12)
    (hη_lt : η < 1 / 100) (hη_sig : η ≤ ε * sigmaPole ε / 10000)
    {ζ : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    (hζ1_im : (ζ 1).im < 3 * η) (hζ1_re : (ζ 1).re < -sigmaPole ε) :
    mobiusW R₀ α ζ ∈ D_dom := by
  refine m5D1Domain3_subset_D_dom (Or.inr ?_)
  rw [show mobiusW R₀ α ζ = rotShift3 α (mobiusW R₀ 0 ζ) by rw [mobiusW_rotShift3, zero_add]]
  refine rotShift3_ballX_of_one_cutArg_le (fun k => (mobiusW_cutArg_mem hR hζ_im k).1)
    (fun k => (mobiusW_cutArg_mem hR hζ_im k).2.2) (by linarith only [hε.1, hα_lo]) hα_ub
    (k₀ := 1) ?_
  have hca_eq : cutArg (mobiusW R₀ 0 ζ 1) = (-mobiusVal (ζ 1)).arg := by
    dsimp [cutArg]
    rw [mobiusW_zero, show -((R₀ : ℂ) * mobiusVal (ζ 1)) = (R₀ : ℂ) * (-mobiusVal (ζ 1)) by ring,
      Complex.arg_real_mul _ hR]
  rw [hca_eq]
  set w := ζ 1
  set s₁ := w.re
  set φ₁ := w.im
  have hs₁ : s₁ < -sigmaPole ε := hζ1_re
  have hφ₁ : φ₁ ∈ Ioo 0 (3 * η) := ⟨(hζ_im 1).1, hζ1_im⟩
  have hsig_pos : 0 < sigmaPole ε := Real.exp_pos _
  have hsig_lt : sigmaPole ε < 1 / 2 := sigmaPole_lt_half hε
  let z : ℂ := Complex.exp (-w) - 1
  have hz_eq : (-mobiusVal w)⁻¹ = z := by
    dsimp [mobiusVal, z]
    have hd : Complex.exp w - 1 ≠ 0 := mobiusVal_denom_ne (hζ_im 1)
    rw [Complex.exp_neg]
    field_simp [hd, Complex.exp_ne_zero w]
    ring
  have hz_re_eq : z.re = Real.exp (-s₁) * (Real.cos φ₁ - Real.exp s₁) := by
    have hw_eq : -w = (-s₁ : ℝ) + ((-φ₁ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₁, φ₁]
    dsimp [z]
    rw [hw_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, Real.cos_neg]
    rw [mul_sub, ← Real.exp_add, show -s₁ + s₁ = 0 by ring, Real.exp_zero]
  have hcos_ge : 1 - φ₁ ^ 2 / 2 ≤ Real.cos φ₁ := by linarith only [real_one_sub_cos_le φ₁]
  have hexps_le : Real.exp s₁ ≤ 1 - sigmaPole ε / 2 := by
    have h1 : Real.exp s₁ ≤ Real.exp (-sigmaPole ε) := Real.exp_le_exp.mpr hs₁.le
    have h2 : 1 + sigmaPole ε ≤ Real.exp (sigmaPole ε) := by
      linarith only [Real.add_one_le_exp (sigmaPole ε)]
    have h3 : Real.exp (-sigmaPole ε) ≤ (1 + sigmaPole ε)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith only [hsig_pos]) h2
    have h4 : (1 + sigmaPole ε)⁻¹ ≤ 1 - sigmaPole ε / 2 := by
      rw [inv_le_comm₀ (by linarith only [hsig_pos]) (by linarith only [hsig_lt])]
      rw [← one_div, div_le_iff₀ (by linarith only [hsig_lt])]
      nlinarith only [hsig_pos, hsig_lt]
    linarith only [h1, h3, h4]
  have hφ_sq_le : φ₁ ^ 2 / 2 ≤ sigmaPole ε / 4 := by
    have h1 : φ₁ ≤ sigmaPole ε / 1000 := by
      have : ε ≤ 1 := by linarith only [hε.2, Real.pi_lt_four]
      nlinarith only [hφ₁.2, hη_sig, hsig_pos, this]
    nlinarith only [h1, hφ₁.1, hsig_pos, hsig_lt]
  have hz_re_ge : Real.exp (-s₁) * (sigmaPole ε / 4) ≤ z.re := by
    rw [hz_re_eq]
    have h_in : sigmaPole ε / 4 ≤ Real.cos φ₁ - Real.exp s₁ := by
      linarith only [hcos_ge, hexps_le, hφ_sq_le]
    exact mul_le_mul_of_nonneg_left h_in (Real.exp_pos _).le
  have hz_re_pos : 0 < z.re := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by positivity)) hz_re_ge
  have hz_im_eq : z.im = -Real.exp (-s₁) * Real.sin φ₁ := by
    have hw_eq : -w = (-s₁ : ℝ) + ((-φ₁ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₁, φ₁]
    dsimp [z]
    rw [hw_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, Real.sin_neg]
    ring
  have hsin_pos : 0 < Real.sin φ₁ :=
    Real.sin_pos_of_pos_of_lt_pi hφ₁.1 (by linarith only [hφ₁.2, hη_lt, Real.pi_gt_three])
  have hz_im_neg : z.im < 0 := by rw [hz_im_eq]; nlinarith only [Real.exp_pos (-s₁), hsin_pos]
  have harg_inv : (-mobiusVal w).arg = -z.arg := by
    have hne_pi : z.arg ≠ Real.pi := by
      intro h
      have him := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
        h, Real.sin_pi, mul_zero] at him
      linarith only [hz_im_neg, him]
    rw [← inv_inv (-mobiusVal w), hz_eq, Complex.arg_inv]
    exact ite_eq_right hne_pi
  have hz_arg_abs : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re_pos)
  have hz_arg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr hz_im_neg
  have hm_arg_pos : 0 < (-mobiusVal w).arg := by rw [harg_inv]; linarith only [hz_arg_neg]
  have hm_arg_lt : (-mobiusVal w).arg < Real.pi / 2 := by
    rw [harg_inv]; linarith only [(abs_lt.mp hz_arg_abs).1]
  have hmul_sin := Real.mul_le_sin hm_arg_pos.le hm_arg_lt.le
  have hsin_eq : Real.sin (-mobiusVal w).arg = |z.im| / ‖z‖ := by
    rw [harg_inv, Real.sin_neg, Complex.sin_arg, abs_of_neg hz_im_neg, neg_div]
  have hsin_le : Real.sin (-mobiusVal w).arg ≤ 12 * η / sigmaPole ε := by
    rw [hsin_eq]
    have him_abs : |z.im| ≤ Real.exp (-s₁) * (3 * η) := by
      rw [hz_im_eq, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hsin_pos]
      have h1 : Real.sin φ₁ ≤ φ₁ := Real.sin_le hφ₁.1.le
      nlinarith only [Real.exp_pos (-s₁), h1, hφ₁.2]
    have hnorm_ge : Real.exp (-s₁) * (sigmaPole ε / 4) ≤ ‖z‖ :=
      le_trans hz_re_ge (Complex.re_le_norm z)
    calc |z.im| / ‖z‖
        ≤ (Real.exp (-s₁) * (3 * η)) / (Real.exp (-s₁) * (sigmaPole ε / 4)) :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le (by linarith only [hφ₁.1, hφ₁.2])) him_abs
            (mul_pos (Real.exp_pos _) (by positivity)) hnorm_ge
      _ = 12 * η / sigmaPole ε := by
          have hexp_ne : Real.exp (-s₁) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp_ne, hsig_pos.ne']
          ring
  have h_le_ub : (-mobiusVal w).arg ≤ (Real.pi / 2) * (12 * η / sigmaPole ε) := by
    have h1 := le_trans hmul_sin hsin_le
    have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero] at h2
    linarith only [h2]
  have h_fin : (Real.pi / 2) * (12 * η / sigmaPole ε) ≤ 3 * α / 2 := by
    have h1 : 12 * η / sigmaPole ε ≤ 12 * ε / 10000 := by
      rw [div_le_iff₀ hsig_pos]
      linarith only [hη_sig]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h2 : (Real.pi / 2) * (12 * η / sigmaPole ε) ≤ 2 * (12 * ε / 10000) := by
      have hnn : 0 ≤ 12 * η / sigmaPole ε :=
        div_nonneg (by linarith only [hφ₁.1, hφ₁.2]) hsig_pos.le
      nlinarith only [hpi4, h1, hε.1, hnn]
    linarith only [h2, hα_lo, hε.1]
  exact le_trans h_le_ub h_fin

lemma edgeDisc_case2B_mem_D_dom {R₀ α ε η : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hα_lo : ε ≤ α) (hα_ub : α ≤ 7 * Real.pi / 12)
    (hη_lt : η < 1 / 100) (hη_sig : η ≤ ε * sigmaPole ε / 10000)
    {ζ : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    (hζ0_im : Real.pi / 2 < (ζ 0).im) (hζ2_im : Real.pi / 2 < (ζ 2).im)
    (hζ1_im : (ζ 1).im < 3 * η) (hζ1_re : |(ζ 1).re| ≤ sigmaPole ε) :
    mobiusW R₀ α ζ ∈ D_dom := by
  have hα0 : 0 < α := by linarith only [hε.1, hα_lo]
  have hca : ∀ k : Fin 3, cutArg (mobiusW R₀ 0 ζ k) ∈ Ioo 0 Real.pi := fun k =>
    (mobiusW_cutArg_mem hR hζ_im k).1
  have hnr : ∀ k : Fin 3, mobiusW R₀ 0 ζ k ∉ nonnegRealRay := fun k =>
    (mobiusW_cutArg_mem hR hζ_im k).2.2
  rw [show mobiusW R₀ α ζ = rotShift3 α (mobiusW R₀ 0 ζ) by rw [mobiusW_rotShift3, zero_add]]
  by_cases hex : ∃ k : Fin 3, cutArg (mobiusW R₀ 0 ζ k) ≤ 3 * α / 2
  · obtain ⟨k₀, hk₀⟩ := hex
    exact m5D1Domain3_subset_D_dom (Or.inr
      (rotShift3_ballX_of_one_cutArg_le hca hnr hα0 hα_ub hk₀))
  · push Not at hex
    have hα'_mem : ε / 4 ∈ Ioc (0 : ℝ) (1 / 4) :=
      ⟨by linarith only [hε.1], by linarith only [hε.2, Real.pi_lt_four]⟩
    refine m5DomExtSet_subset_D_dom hα'_mem (mem_m5DomExtSet_of_dominating hα'_mem.1 ?_ 1 ?_ ?_ ?_)
    · intro k
      have hshift : cutArg (mobiusW R₀ 0 ζ k) - α ∈ Ioo (-Real.pi) Real.pi :=
        ⟨by linarith only [(hca k).1, hα_ub, Real.pi_pos], by linarith only [(hca k).2, hα0]⟩
      have hca_rot : cutArg (rotShift3 α (mobiusW R₀ 0 ζ) k) =
          cutArg (mobiusW R₀ 0 ζ k) - α := (rotShift3_cutArg (hnr k) hshift).2
      have hca_mem : cutArg (rotShift3 α (mobiusW R₀ 0 ζ) k) ∈ Ioo 0 Real.pi := by
        rw [hca_rot]
        exact ⟨by linarith only [hex k, hα0], by linarith only [(hca k).2, hα0]⟩
      have him := congrArg Complex.im
        (Complex.norm_mul_exp_arg_mul_I (-rotShift3 α (mobiusW R₀ 0 ζ) k))
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im] at him
      have hsin : 0 < Real.sin (cutArg (rotShift3 α (mobiusW R₀ 0 ζ) k)) :=
        Real.sin_pos_of_pos_of_lt_pi hca_mem.1 hca_mem.2
      have hnorm : 0 < ‖-rotShift3 α (mobiusW R₀ 0 ζ) k‖ := by
        rw [norm_neg]
        exact norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay
          (rotShift3_cutArg (hnr k) hshift).1)
      have hpos_im : 0 < (-rotShift3 α (mobiusW R₀ 0 ζ) k).im := by
        rw [← him]; exact mul_pos hnorm hsin
      simpa using hpos_im
    · intro k
      have hshift : cutArg (mobiusW R₀ 0 ζ k) - α ∈ Ioo (-Real.pi) Real.pi :=
        ⟨by linarith only [(hca k).1, hα_ub, Real.pi_pos], by linarith only [(hca k).2, hα0]⟩
      have hca_rot : cutArg (rotShift3 α (mobiusW R₀ 0 ζ) k) =
          cutArg (mobiusW R₀ 0 ζ k) - α := (rotShift3_cutArg (hnr k) hshift).2
      change cutArg (rotShift3 α (mobiusW R₀ 0 ζ) k) ∈ Ioo 0 (Real.pi - ε / 4)
      rw [hca_rot]
      exact ⟨by linarith only [hex k, hα0], by linarith only [(hca k).2, hα_lo, hε.1]⟩
    · have hshift : cutArg (mobiusW R₀ 0 ζ 1) - α ∈ Ioo (-Real.pi) Real.pi :=
        ⟨by linarith only [(hca 1).1, hα_ub, Real.pi_pos], by linarith only [(hca 1).2, hα0]⟩
      have hca_rot : cutArg (rotShift3 α (mobiusW R₀ 0 ζ) 1) =
          cutArg (mobiusW R₀ 0 ζ 1) - α := (rotShift3_cutArg (hnr 1) hshift).2
      change (ε / 4) / 2 < cutArg (rotShift3 α (mobiusW R₀ 0 ζ) 1)
      rw [hca_rot]
      linarith only [hex 1, hα_lo, hε.1]
    · intro k hkj
      have hsig_pos : 0 < sigmaPole ε := Real.exp_pos _
      have hsig_lt : sigmaPole ε < 1 / 2 := sigmaPole_lt_half hε
      have hnorm_rot : ∀ j : Fin 3,
          ‖rotShift3 α (mobiusW R₀ 0 ζ) j‖ = R₀ * ‖mobiusVal (ζ j)‖ := fun j => by
        dsimp [rotShift3, mobiusW]
        rw [show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          show -((0 : ℂ) * Complex.I) = 0 by simp, Complex.exp_zero, mul_one,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hk_lt_one : ‖mobiusVal (ζ k)‖ < 1 := by
        fin_cases k
        · change ‖mobiusVal (ζ 0)‖ < 1; exact mobiusVal_norm_lt_one_of_im_gt ⟨hζ0_im, (hζ_im 0).2⟩
        · exact False.elim (hkj rfl)
        · change ‖mobiusVal (ζ 2)‖ < 1; exact mobiusVal_norm_lt_one_of_im_gt ⟨hζ2_im, (hζ_im 2).2⟩
      have hk_pos : 0 < ‖mobiusVal (ζ k)‖ := norm_pos_iff.mpr (mobiusVal_ne_zero (hζ_im k))
      have hk_log_neg : Real.log ‖mobiusVal (ζ k)‖ < 0 := Real.log_neg hk_pos hk_lt_one
      have h1_gt : Real.exp (domM (ε / 4) + 2) < ‖mobiusVal (ζ 1)‖ := by
        set s₁ := (ζ 1).re
        set φ₁ := (ζ 1).im
        have hs₁_abs : |s₁| ≤ sigmaPole ε := hζ1_re
        have hexp_ge : 1 / 2 ≤ ‖Complex.exp (ζ 1)‖ := by
          rw [Complex.norm_exp]
          have h1 : 1 - sigmaPole ε ≤ Real.exp (-sigmaPole ε) := by
            have := Real.add_one_le_exp (-sigmaPole ε)
            linarith only [this]
          have h2 : Real.exp (-sigmaPole ε) ≤ Real.exp s₁ :=
            Real.exp_le_exp.mpr (abs_le.mp hs₁_abs).1
          linarith only [h1, h2, hsig_lt]
        have hexp_le : Real.exp s₁ ≤ 2 := by
          have h1 : Real.exp s₁ ≤ Real.exp (sigmaPole ε) :=
            Real.exp_le_exp.mpr (abs_le.mp hs₁_abs).2
          have h2 : Real.exp (sigmaPole ε) = (Real.exp (-sigmaPole ε))⁻¹ := by
            rw [Real.exp_neg, inv_inv]
          have h3 : 1 / 2 ≤ Real.exp (-sigmaPole ε) := by
            have := Real.add_one_le_exp (-sigmaPole ε)
            linarith only [this, hsig_lt]
          have h4 : (Real.exp (-sigmaPole ε))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith only [h3]
          linarith only [h1, h2, h4]
        have hden_le : ‖Complex.exp (ζ 1) - 1‖ ≤ 3 * sigmaPole ε := by
          have hζ1_eq : ζ 1 = (s₁ : ℂ) + Complex.I * (φ₁ : ℂ) := by
            apply Complex.ext <;> simp [s₁, φ₁]
          have hsub_eq : Complex.exp (ζ 1) - 1 =
              (Real.exp s₁ : ℂ) * (Complex.exp (Complex.I * (φ₁ : ℂ)) - 1) +
                ((Real.exp s₁ - 1 : ℝ) : ℂ) := by
            rw [hζ1_eq, Complex.exp_add, ← Complex.ofReal_exp]; push_cast; ring
          have hφ_norm : ‖Complex.I * (φ₁ : ℂ)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
              Real.norm_of_nonneg (hζ_im 1).1.le]
            linarith only [hζ1_im, hη_lt]
          have h1_phi : ‖Complex.exp (Complex.I * (φ₁ : ℂ)) - 1‖ ≤ 6 * η := by
            have h := Complex.norm_exp_sub_one_le hφ_norm
            rw [norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
              Real.norm_of_nonneg (hζ_im 1).1.le] at h
            linarith only [h, hζ1_im]
          have h2_re : |Real.exp s₁ - 1| ≤ 2 * sigmaPole ε :=
            le_trans (real_exp_sub_one_abs_le (by linarith only [hs₁_abs, hsig_lt]))
              (by linarith only [hs₁_abs])
          calc ‖Complex.exp (ζ 1) - 1‖
              ≤ ‖(Real.exp s₁ : ℂ) * (Complex.exp (Complex.I * (φ₁ : ℂ)) - 1)‖ +
                  ‖((Real.exp s₁ - 1 : ℝ) : ℂ)‖ := by rw [hsub_eq]; exact norm_add_le _ _
            _ = Real.exp s₁ * ‖Complex.exp (Complex.I * (φ₁ : ℂ)) - 1‖ + |Real.exp s₁ - 1| := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
                    Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 * (6 * η) + 2 * sigmaPole ε := by gcongr
            _ ≤ 3 * sigmaPole ε := by
                  have hη_le : 12 * η ≤ sigmaPole ε := by
                    have : ε ≤ 1 := by linarith only [hε.2, Real.pi_lt_four]
                    nlinarith only [hη_sig, hsig_pos, this]
                  linarith only [hη_le]
        have hden_pos : 0 < ‖Complex.exp (ζ 1) - 1‖ :=
          norm_pos_iff.mpr (mobiusVal_denom_ne (hζ_im 1))
        calc Real.exp (domM (ε / 4) + 2)
            < (1 / 6) * Real.exp (domM (ε / 4) + 4) := by
              rw [show domM (ε / 4) + 4 = (domM (ε / 4) + 2) + 2 by ring,
                Real.exp_add (domM (ε / 4) + 2) 2]
              nlinarith only [real_exp_two_gt_six, Real.exp_pos (domM (ε / 4) + 2)]
          _ = (1 / 2) / (3 * sigmaPole ε) := by
              dsimp [sigmaPole]
              rw [show -domM (ε / 4) - 4 = -(domM (ε / 4) + 4) by ring, Real.exp_neg]
              field_simp [(Real.exp_pos (domM (ε / 4) + 4)).ne']; ring
          _ ≤ ‖Complex.exp (ζ 1)‖ / ‖Complex.exp (ζ 1) - 1‖ :=
              div_le_div₀ (by positivity) hexp_ge hden_pos hden_le
          _ = ‖mobiusVal (ζ 1)‖ := by rw [mobiusVal, norm_div]
      have h1_log : domM (ε / 4) + 2 < Real.log ‖mobiusVal (ζ 1)‖ := by
        rw [← Real.log_exp (domM (ε / 4) + 2)]
        exact Real.log_lt_log (Real.exp_pos _) h1_gt
      rw [hnorm_rot k, hnorm_rot 1,
        Real.log_mul hR.ne' hk_pos.ne',
        Real.log_mul hR.ne' (norm_pos_iff.mpr (mobiusVal_ne_zero (hζ_im 1))).ne']
      linarith only [hk_log_neg, h1_log]

lemma real_quadDisc_mobius_identity {s₀ s₁ s₂ c : ℝ} (hs₁ : 0 < s₁)
    (hsum : s₀ + s₁ + s₂ = c) :
    let r₀ := Real.exp s₀ / (Real.exp s₀ + 1)
    let r₁ := Real.exp s₁ / (Real.exp s₁ - 1)
    let r₂ := Real.exp s₂ / (Real.exp s₂ + 1)
    (r₁ - r₀ - r₂) ^ 2 - 4 * r₀ * r₂ =
      (2 - r₀ - r₁ - r₂) ^ 2 + 4 * (Real.exp (-c) - 1) * r₀ * r₁ * r₂ := by
  intro r₀ r₁ r₂
  have hd0 : Real.exp s₀ + 1 ≠ 0 := by positivity
  have hd2 : Real.exp s₂ + 1 ≠ 0 := by positivity
  have hes1 : 1 < Real.exp s₁ := Real.one_lt_exp_iff.mpr hs₁
  have hd1 : Real.exp s₁ - 1 ≠ 0 := by linarith only [hes1]
  have h1r0 : 1 - r₀ = 1 / (Real.exp s₀ + 1) := by dsimp [r₀]; field_simp [hd0]; ring
  have hr1m : r₁ - 1 = 1 / (Real.exp s₁ - 1) := by dsimp [r₁]; field_simp [hd1]; ring
  have h1r2 : 1 - r₂ = 1 / (Real.exp s₂ + 1) := by dsimp [r₂]; field_simp [hd2]; ring
  have hprod : (1 - r₀) * (r₁ - 1) * (1 - r₂) = Real.exp (-c) * (r₀ * r₁ * r₂) := by
    rw [h1r0, hr1m, h1r2]
    dsimp [r₀, r₁, r₂]
    have hmul_exp : Real.exp (-c) * (Real.exp s₀ * Real.exp s₁ * Real.exp s₂) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        show -c + (s₀ + s₁ + s₂) = 0 by linarith only [hsum], Real.exp_zero]
    calc 1 / (Real.exp s₀ + 1) * (1 / (Real.exp s₁ - 1)) * (1 / (Real.exp s₂ + 1))
        = (Real.exp (-c) * (Real.exp s₀ * Real.exp s₁ * Real.exp s₂)) /
            ((Real.exp s₀ + 1) * (Real.exp s₁ - 1) * (Real.exp s₂ + 1)) := by
          rw [hmul_exp]; field_simp [hd0, hd1, hd2]
      _ = Real.exp (-c) * (Real.exp s₀ / (Real.exp s₀ + 1) *
            (Real.exp s₁ / (Real.exp s₁ - 1)) * (Real.exp s₂ / (Real.exp s₂ + 1))) := by
          field_simp [hd0, hd1, hd2]
  linear_combination 4 * hprod

lemma edgeDisc_case2C_quad_core {R₀ α ε η : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hα_lo : ε ≤ α) (hα_ub : α ≤ 7 * Real.pi / 12)
    (hη_eps : η ≤ ε / 10000)
    {ζ : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    {r₀ r₂ D Δ_r : ℝ} (hr₀_pos : 0 < r₀) (hr₂_pos : 0 < r₂) (hD_pos : 0 < D)
    (hΔ_pos : 0 < Δ_r) (hΔ_lt : Δ_r < D ^ 2)
    {ε₀ ε₂ δD : ℂ} (hε₀_norm : ‖ε₀‖ ≤ 8 * η) (hε₂_norm : ‖ε₂‖ ≤ 4 * η)
    (hδD_norm : ‖δD / (D : ℂ)‖ ≤ 24 * ε / 10000)
    (hU0_eq : mobiusVal (ζ 0) = (r₀ : ℂ) * (1 + ε₀))
    (hU2_eq : mobiusVal (ζ 2) = (r₂ : ℂ) * (1 + ε₂))
    (hU_diff : mobiusVal (ζ 1) - mobiusVal (ζ 0) - mobiusVal (ζ 2) = (D : ℂ) + δD)
    (hz_disc :
      ‖((mobiusVal (ζ 1) - mobiusVal (ζ 0) - mobiusVal (ζ 2)) ^ 2 -
          4 * mobiusVal (ζ 0) * mobiusVal (ζ 2)) / (Δ_r : ℂ) / (1 + ε₀) ^ 2 - 1‖ ≤
        17 * ε / 1000) :
    mobiusW R₀ α ζ ∈ D_dom := by
  refine m5D1Domain3_subset_D_dom (mem_m5D1Domain3_of_invariantPermutedTube3 ?_)
  have hε_le1 : ε ≤ 1 := by linarith only [hε.2, Real.pi_lt_four]
  have hε₀_lt : ‖ε₀‖ ≤ ε / 1000 := by linarith only [hε₀_norm, hη_eps, hε.1]
  have hε₂_lt : ‖ε₂‖ ≤ ε / 1000 := by linarith only [hε₂_norm, hη_eps, hε.1]
  have hε₀_half : ‖ε₀‖ ≤ 1 / 10 := by linarith only [hε₀_lt, hε_le1]
  have hε₂_half : ‖ε₂‖ ≤ 1 / 10 := by linarith only [hε₂_lt, hε_le1]
  have h1ε₀_ne : 1 + ε₀ ≠ 0 := by
    intro h
    have := norm_sub_norm_le (1 : ℂ) (-ε₀)
    rw [sub_neg_eq_add, h, norm_zero, norm_neg, norm_one] at this
    linarith only [this, hε₀_half]
  have h1ε₂_ne : 1 + ε₂ ≠ 0 := by
    intro h
    have := norm_sub_norm_le (1 : ℂ) (-ε₂)
    rw [sub_neg_eq_add, h, norm_zero, norm_neg, norm_one] at this
    linarith only [this, hε₂_half]
  let U : Fin 3 → ℂ := fun k => mobiusVal (ζ k)
  have hU_ne : ∀ k : Fin 3, U k ≠ 0 := fun k => mobiusVal_ne_zero (hζ_im k)
  let z_disc : ℂ := ((U 1 - U 0 - U 2) ^ 2 - 4 * U 0 * U 2) / (Δ_r : ℂ) / (1 + ε₀) ^ 2 - 1
  obtain ⟨hsq_w, hsub_w⟩ :=
    complex_sqrt_one_add (by linarith only [hz_disc, hε_le1] : ‖z_disc‖ ≤ 1 / 8)
  set w_sqrt := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z_disc))
  let S_r := D / r₀
  let P_r := r₂ / r₀
  let q_r := Real.sqrt Δ_r / r₀
  have hS_r_pos : 0 < S_r := div_pos hD_pos hr₀_pos
  have hP_r_pos : 0 < P_r := div_pos hr₂_pos hr₀_pos
  have hq_r_pos : 0 < q_r := div_pos (Real.sqrt_pos.mpr hΔ_pos) hr₀_pos
  have hq_lt_S : q_r < S_r := by
    dsimp [q_r, S_r]
    refine div_lt_div_of_pos_right ?_ hr₀_pos
    rw [Real.sqrt_lt' hD_pos]
    exact hΔ_lt
  let S_c : ℂ := (U 1 - U 0 - U 2) / U 0
  let P_c : ℂ := U 2 / U 0
  let q_root : ℂ := (q_r : ℂ) * w_sqrt
  have hq_sq : q_root ^ 2 = S_c ^ 2 - 4 * P_c := by
    dsimp [q_root, q_r, S_c, P_c]
    have hqr_sq : ((Real.sqrt Δ_r / r₀ : ℝ) : ℂ) ^ 2 = (Δ_r : ℂ) / (r₀ : ℂ) ^ 2 := by
      push_cast; rw [div_pow]; congr 1
      exact_mod_cast Real.sq_sqrt hΔ_pos.le
    rw [mul_pow, hsq_w, hqr_sq]
    dsimp [z_disc]
    change (Δ_r : ℂ) / (r₀ : ℂ) ^ 2 *
        (1 + (((U 1 - U 0 - U 2) ^ 2 - 4 * U 0 * U 2) / (Δ_r : ℂ) / (1 + ε₀) ^ 2 - 1)) =
      ((U 1 - U 0 - U 2) / U 0) ^ 2 - 4 * (U 2 / U 0)
    rw [show U 0 = (r₀ : ℂ) * (1 + ε₀) from hU0_eq]
    field_simp [Complex.ofReal_ne_zero.mpr hr₀_pos.ne', Complex.ofReal_ne_zero.mpr hΔ_pos.ne',
      h1ε₀_ne]
    ring
  let t₁ : ℂ := (S_c + q_root) / 2
  let t₁_r : ℝ := (S_r + q_r) / 2
  have ht₁_r_pos : 0 < t₁_r := by dsimp [t₁_r]; linarith only [hS_r_pos, hq_r_pos]
  let e_t1 : ℂ := t₁ / (t₁_r : ℂ) - 1
  have het1_norm : ‖e_t1‖ ≤ 58 * ε / 1000 := by
    have hSc_err : ‖S_c / (S_r : ℂ) - 1‖ ≤ 64 * ε / 10000 := by
      have heq : S_c / (S_r : ℂ) - 1 = (δD / (D : ℂ) - ε₀) / (1 + ε₀) := by
        dsimp [S_c, S_r]
        rw [show U 1 - U 0 - U 2 = (D : ℂ) + δD from hU_diff,
          show U 0 = (r₀ : ℂ) * (1 + ε₀) from hU0_eq]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hr₀_pos.ne',
          Complex.ofReal_ne_zero.mpr hD_pos.ne', h1ε₀_ne]
        ring
      have h1_ge : 1 / 2 ≤ ‖1 + ε₀‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-ε₀)
        rw [sub_neg_eq_add, norm_neg, norm_one] at this
        linarith only [this, hε₀_half]
      have hnum : ‖δD / (D : ℂ) - ε₀‖ ≤ 32 * ε / 10000 := by
        calc ‖δD / (D : ℂ) - ε₀‖ ≤ ‖δD / (D : ℂ)‖ + ‖ε₀‖ := norm_sub_le _ _
          _ ≤ 24 * ε / 10000 + 8 * η := add_le_add hδD_norm hε₀_norm
          _ ≤ 32 * ε / 10000 := by linarith only [hη_eps, hε.1]
      rw [heq, norm_div]
      calc ‖δD / (D : ℂ) - ε₀‖ / ‖1 + ε₀‖ ≤ (32 * ε / 10000) / (1 / 2) :=
            div_le_div₀ (by linarith only [hε.1]) hnum (by norm_num) h1_ge
        _ = 64 * ε / 10000 := by ring
    have ht1_2 : 2 * t₁_r = S_r + q_r := by dsimp [t₁_r]; ring
    have hSr_qr_pos : 0 < S_r + q_r := by linarith only [hS_r_pos, hq_r_pos]
    have he_eq : e_t1 = ((S_r / (2 * t₁_r) : ℝ) : ℂ) * (S_c / (S_r : ℂ) - 1) +
        ((q_r / (2 * t₁_r) : ℝ) : ℂ) * (w_sqrt - 1) := by
      have hne1 : (S_r : ℂ) + (q_r : ℂ) ≠ 0 := by exact_mod_cast hSr_qr_pos.ne'
      have hne2 : (q_r : ℂ) + (S_r : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith only [hS_r_pos, hq_r_pos] : q_r + S_r ≠ 0)
      dsimp [e_t1, t₁, t₁_r, q_root]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hS_r_pos.ne', hne1, hne2]
      ring
    have hc1_le : S_r / (2 * t₁_r) ≤ 1 := by
      rw [ht1_2, div_le_one hSr_qr_pos]; linarith only [hq_r_pos]
    have hc2_le : q_r / (2 * t₁_r) ≤ 1 / 2 := by
      rw [ht1_2, div_le_div_iff₀ hSr_qr_pos (by norm_num)]; linarith only [hq_lt_S]
    have hterm1 : (S_r / (2 * t₁_r)) * ‖S_c / (S_r : ℂ) - 1‖ ≤ 1 * (64 * ε / 10000) :=
      mul_le_mul hc1_le hSc_err (norm_nonneg _) zero_le_one
    have hw_ub : ‖w_sqrt - 1‖ ≤ 6 * (17 * ε / 1000) := le_trans hsub_w (by linarith only [hz_disc])
    have hterm2 : (q_r / (2 * t₁_r)) * ‖w_sqrt - 1‖ ≤ (1 / 2) * (6 * (17 * ε / 1000)) :=
      mul_le_mul hc2_le hw_ub (norm_nonneg _) (by norm_num)
    calc ‖e_t1‖ ≤ ‖((S_r / (2 * t₁_r) : ℝ) : ℂ) * (S_c / (S_r : ℂ) - 1)‖ +
          ‖((q_r / (2 * t₁_r) : ℝ) : ℂ) * (w_sqrt - 1)‖ := by rw [he_eq]; exact norm_add_le _ _
      _ = (S_r / (2 * t₁_r)) * ‖S_c / (S_r : ℂ) - 1‖ + (q_r / (2 * t₁_r)) * ‖w_sqrt - 1‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hS_r_pos.le (by linarith only [ht₁_r_pos])),
            Real.norm_of_nonneg (div_nonneg hq_r_pos.le (by linarith only [ht₁_r_pos]))]
      _ ≤ 1 * (64 * ε / 10000) + (1 / 2) * (6 * (17 * ε / 1000)) := add_le_add hterm1 hterm2
      _ ≤ 58 * ε / 1000 := by linarith only [hε.1]
  have het1_half : ‖e_t1‖ ≤ 1 / 2 := by linarith only [het1_norm, hε_le1]
  have h1et1_ne : 1 + e_t1 ≠ 0 := by
    intro h
    have := norm_sub_norm_le (1 : ℂ) (-e_t1)
    rw [sub_neg_eq_add, h, norm_zero, norm_neg, norm_one] at this
    linarith only [this, het1_half]
  have ht1_eq : t₁ = (t₁_r : ℂ) * (1 + e_t1) := by
    dsimp [e_t1]; field_simp [Complex.ofReal_ne_zero.mpr ht₁_r_pos.ne']; ring
  have ht1_ne : t₁ ≠ 0 := by
    rw [ht1_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht₁_r_pos.ne') h1et1_ne
  let t₂ : ℂ := P_c / t₁
  have ht12_sum : t₁ + t₂ = S_c := by
    have hmul : (t₁ + t₂) * t₁ = S_c * t₁ := by
      dsimp [t₂]; rw [add_mul, div_mul_cancel₀ _ ht1_ne]; dsimp [t₁]
      rw [show ((S_c + q_root) / 2) * ((S_c + q_root) / 2) + P_c =
          (2 * S_c * (S_c + q_root) - (S_c ^ 2 - 4 * P_c - q_root ^ 2)) / 4 by ring,
        hq_sq, sub_self, sub_zero]
      ring
    exact mul_right_cancel₀ ht1_ne hmul
  have ht12_prod : t₁ * t₂ = P_c := by dsimp [t₂]; exact mul_div_cancel₀ P_c ht1_ne
  let t₂_r : ℝ := P_r / t₁_r
  have ht2_r_pos : 0 < t₂_r := div_pos hP_r_pos ht₁_r_pos
  have ht2_eq : t₂ = (t₂_r : ℂ) * ((1 + ε₂) / ((1 + ε₀) * (1 + e_t1))) := by
    dsimp [t₂, t₂_r, P_c, P_r]
    rw [show U 2 = (r₂ : ℂ) * (1 + ε₂) from hU2_eq,
      show U 0 = (r₀ : ℂ) * (1 + ε₀) from hU0_eq, ht1_eq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr₀_pos.ne',
      Complex.ofReal_ne_zero.mpr ht₁_r_pos.ne', h1ε₀_ne, h1et1_ne]
  have ht2_ne : t₂ ≠ 0 := by
    rw [ht2_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht2_r_pos.ne')
      (div_ne_zero h1ε₂_ne (mul_ne_zero h1ε₀_ne h1et1_ne))
  have ht1_arg : |t₁.arg| ≤ 232 * ε / 1000 := by
    rw [ht1_eq, Complex.arg_real_mul _ ht₁_r_pos]
    exact le_trans (complex_abs_arg_one_add_le het1_half) (by linarith only [het1_norm])
  have ht2_arg : |t₂.arg| ≤ 238 * ε / 1000 := by
    let θ₂ := (1 + ε₂).arg - (1 + ε₀).arg - (1 + e_t1).arg
    have hε₂_arg : |(1 + ε₂).arg| ≤ 2 * ε / 1000 :=
      le_trans (complex_abs_arg_one_add_le (by linarith only [hε₂_half]))
        (by linarith only [hε₂_norm, hη_eps, hε.1])
    have hε₀_arg : |(1 + ε₀).arg| ≤ 4 * ε / 1000 :=
      le_trans (complex_abs_arg_one_add_le (by linarith only [hε₀_half]))
        (by linarith only [hε₀_norm, hη_eps, hε.1])
    have het1_arg : |(1 + e_t1).arg| ≤ 232 * ε / 1000 :=
      le_trans (complex_abs_arg_one_add_le het1_half) (by linarith only [het1_norm])
    have hθ₂_abs : |θ₂| ≤ 238 * ε / 1000 := by
      have h1 := abs_le.mp hε₂_arg
      have h2 := abs_le.mp hε₀_arg
      have h3 := abs_le.mp het1_arg
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3.2], by linarith only [h1.2, h2.1, h3.1]⟩
    have hθ₂_pi : θ₂ ∈ Ioc (-Real.pi) Real.pi := by
      have h := abs_le.mp hθ₂_abs
      exact ⟨by linarith only [h.1, hε.2, Real.pi_pos], by linarith only [h.2, hε.2, Real.pi_pos]⟩
    have ht2_pol : t₂ = ((t₂_r * ‖1 + ε₂‖ / (‖1 + ε₀‖ * ‖1 + e_t1‖) : ℝ) : ℂ) *
        Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [ht2_eq]
      conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I (1 + ε₂),
        ← Complex.norm_mul_exp_arg_mul_I (1 + ε₀), ← Complex.norm_mul_exp_arg_mul_I (1 + e_t1)]
      push_cast
      have he_eq : Complex.exp (((1 + ε₂).arg : ℂ) * Complex.I) /
          (Complex.exp (((1 + ε₀).arg : ℂ) * Complex.I) *
            Complex.exp (((1 + e_t1).arg : ℂ) * Complex.I)) =
          Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_sub]
        exact congrArg Complex.exp (by dsimp [θ₂]; push_cast; ring)
      rw [← he_eq]
      have hn0 : (‖1 + ε₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h1ε₀_ne).ne'
      have hn1 : (‖1 + e_t1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h1et1_ne).ne'
      field_simp [hn0, hn1, Complex.exp_ne_zero]
    have hR_pos : 0 < t₂_r * ‖1 + ε₂‖ / (‖1 + ε₀‖ * ‖1 + e_t1‖) :=
      div_pos (mul_pos ht2_r_pos (norm_pos_iff.mpr h1ε₂_ne))
        (mul_pos (norm_pos_iff.mpr h1ε₀_ne) (norm_pos_iff.mpr h1et1_ne))
    have heq : t₂.arg = θ₂ := by
      rw [ht2_pol, Complex.arg_real_mul _ hR_pos, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨hθ₂_pi.1, by linarith only [hθ₂_pi.2, Real.pi_pos]⟩]
    rw [heq]; exact hθ₂_abs
  let V := mobiusW R₀ α ζ
  have hV_rot : V = rotShift3 α (mobiusW R₀ 0 ζ) := by
    dsimp [V]; rw [mobiusW_rotShift3, zero_add]
  have hV_nr : ∀ k : Fin 3, V k ∉ nonnegRealRay := fun k => by
    have hca := (mobiusW_cutArg_mem hR hζ_im k).1
    have hnr := (mobiusW_cutArg_mem hR hζ_im k).2.2
    rw [hV_rot]
    exact (rotShift3_cutArg hnr ⟨by linarith only [hca.1, hα_ub, Real.pi_pos],
      by linarith only [hca.2, hα_lo, hε.1]⟩).1
  have hV0_ca : cutArg (V 0) ∈ Ioo (-α) (Real.pi - α) := by
    have hca0 := mobiusW_cutArg_mem hR hζ_im 0
    rw [hV_rot]
    dsimp [rotShift3]
    rw [(rotShift3_cutArg hca0.2.2 ⟨by linarith only [hca0.1.1, hα_ub, Real.pi_pos],
      by linarith only [hca0.1.2, hα_lo, hε.1]⟩).2]
    exact ⟨by linarith only [hca0.1.1], by linarith only [hca0.1.2]⟩
  let πp := permFor (Equiv.swap (1 : Fin 3) 2)
  have hperm0 : permInv3 πp V 0 = V 0 := by
    rw [permInv3_permFor]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by norm_num))
      (Fin.ne_of_val_ne (by norm_num))]
  have hperm1 : permInv3 πp V 1 = V 2 := by
    rw [permInv3_permFor]; simp only [Equiv.swap_apply_left]
  have hperm2 : permInv3 πp V 2 = V 1 := by
    rw [permInv3_permFor]; simp only [Equiv.swap_apply_right]
  have hV_sum : (permInv3 πp V 2 - permInv3 πp V 0 - permInv3 πp V 1) / permInv3 πp V 0 = S_c := by
    rw [hperm0, hperm1, hperm2]
    have hV_eq : ∀ k : Fin 3, V k = ((R₀ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) * U k :=
      fun _ => rfl
    simp only [hV_eq]
    dsimp [S_c]
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.exp_ne_zero, hU_ne 0]
  have hV_prod : permInv3 πp V 1 / permInv3 πp V 0 = P_c := by
    rw [hperm0, hperm1]
    have hV_eq : ∀ k : Fin 3, V k = ((R₀ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) * U k :=
      fun _ => rfl
    simp only [hV_eq]
    dsimp [P_c]
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.exp_ne_zero, hU_ne 0]
  have ht1_b := abs_le.mp ht1_arg
  have ht2_b := abs_le.mp ht2_arg
  refine mem_invariantPermutedTube3_of_perm_quadRoots_phase πp
    (by rw [hperm0]; exact hV_nr 0) (by rw [hperm1]; exact hV_nr 2) ht1_ne ht2_ne
    t₁.arg t₂.arg (Complex.norm_mul_exp_arg_mul_I t₁).symm
    (Complex.norm_mul_exp_arg_mul_I t₂).symm
    (ht12_sum.trans hV_sum.symm) (ht12_prod.trans hV_prod.symm) ?_ ?_ ?_ ?_
  · exact lt_min (max_lt Real.pi_pos (by linarith only [ht1_b.2, hε.2, Real.pi_pos]))
      (max_lt (by linarith only [ht1_b.1, hε.2, Real.pi_pos]) (by linarith only [Real.pi_pos]))
  · exact lt_min (max_lt Real.pi_pos (by linarith only [ht2_b.2, hε.2, Real.pi_pos]))
      (max_lt (by linarith only [ht2_b.1, hε.2, Real.pi_pos]) (by linarith only [Real.pi_pos]))
  · rw [hperm0]
    have h1 : max 0 t₁.arg ≤ 232 * ε / 1000 := max_le (by linarith only [hε.1]) ht1_b.2
    have h2 : max 0 t₂.arg ≤ 238 * ε / 1000 := max_le (by linarith only [hε.1]) ht2_b.2
    linarith only [h1, h2, hα_lo, hV0_ca.2, hε.1]
  · rw [hperm0]
    have h1 : Real.pi - 232 * ε / 1000 ≤ min Real.pi (Real.pi + t₁.arg) :=
      le_min (by linarith only [hε.1]) (by linarith only [ht1_b.1])
    have h2 : Real.pi - 238 * ε / 1000 ≤ min Real.pi (Real.pi + t₂.arg) :=
      le_min (by linarith only [hε.1]) (by linarith only [ht2_b.1])
    linarith only [h1, h2, hV0_ca.1, hα_ub, hε.2, Real.pi_pos]


end QFT

end
