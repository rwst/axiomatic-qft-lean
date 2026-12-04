import QFT.Envelope.Core.Statements
import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.Core.RiemannUnivalence
import QFT.Envelope.ThreePoint.KW58Outer

open scoped Topology BigOperators
open Filter Geometry

namespace QFT

noncomputable section

theorem isHolomorphicExtensionDomainC_iUnion_chain {m : ℕ} (D : ℕ → Set (Fin m → ℂ))
    (hD0_open : IsOpen (D 0)) (hD0_conn : IsConnected (D 0))
    (h_step : ∀ k : ℕ, IsHolomorphicExtensionDomainC (D k) (D (k + 1))) :
    IsHolomorphicExtensionDomainC (D 0) (⋃ k : ℕ, D k) := by
  classical
  have hD_open : ∀ k : ℕ, IsOpen (D k) :=
    Nat.rec hD0_open fun k _ => (h_step k).1
  have hD_conn : ∀ k : ℕ, IsConnected (D k) :=
    Nat.rec hD0_conn fun k _ => (h_step k).2.1
  have hD_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → D i ⊆ D j := by
    intro i j hij
    induction j with
    | zero =>
      rcases Nat.le_zero.mp hij with rfl
      exact Set.Subset.rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact Set.Subset.rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (h_step j).2.2.1
  have hΩ_open : IsOpen (⋃ k : ℕ, D k) := isOpen_iUnion hD_open
  have hΩ_ne : (⋃ k : ℕ, D k).Nonempty :=
    hD0_conn.nonempty.mono (Set.subset_iUnion D 0)
  have hΩ_pre : IsPreconnected (⋃ k : ℕ, D k) := by
    refine isPreconnected_iUnion ?_ (fun k => (hD_conn k).isPreconnected)
    obtain ⟨w₀, hw₀⟩ := hD0_conn.nonempty
    exact ⟨w₀, Set.mem_iInter.mpr fun k => hD_mono (Nat.zero_le k) hw₀⟩
  refine ⟨hΩ_open, ⟨hΩ_ne, hΩ_pre⟩, Set.subset_iUnion D 0, fun f hf => ?_⟩
  let seq : ∀ k : ℕ,
      { F : (Fin m → ℂ) → ℂ // DifferentiableOn ℂ F (D k) ∧ Set.EqOn F f (D 0) } :=
    Nat.rec ⟨f, hf, fun _ _ => rfl⟩ fun k Fk =>
      let Fk1 := Classical.choose ((h_step k).2.2.2 Fk.1 Fk.2.1)
      let hFk1 := Classical.choose_spec ((h_step k).2.2.2 Fk.1 Fk.2.1)
      ⟨Fk1, hFk1.1, fun w hw =>
        (hFk1.2 (hD_mono (Nat.zero_le k) hw)).trans (Fk.2.2 hw)⟩
  have h_seq_eq : ∀ ⦃k l : ℕ⦄, k ≤ l → Set.EqOn (seq l).1 (seq k).1 (D k) := by
    intro k l hkl
    exact holomorphicExtensionC_unique (hD_open k) (hD_conn k).isPreconnected
      hD0_open hD0_conn.nonempty (hD_mono (Nat.zero_le k))
      ((seq l).2.1.mono (hD_mono hkl)) (seq k).2.1
      (seq l).2.2 (seq k).2.2
  let F : (Fin m → ℂ) → ℂ := fun w =>
    if h : ∃ k : ℕ, w ∈ D k then (seq (Classical.choose h)).1 w else 0
  have hF_eq_seq : ∀ k : ℕ, Set.EqOn F (seq k).1 (D k) := by
    intro k w hw
    have hex : ∃ j : ℕ, w ∈ D j := ⟨k, hw⟩
    simp only [F, dite_eq_left hex]
    let j := Classical.choose hex
    have hj : w ∈ D j := Classical.choose_spec hex
    rcases le_total k j with hkj | hjk
    · exact h_seq_eq hkj hw
    · exact (h_seq_eq hjk hj).symm
  refine ⟨F, fun w hw => ?_, fun w hw => (hF_eq_seq 0 hw).trans ((seq 0).2.2 hw)⟩
  rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
  have hDk_nhds : D k ∈ 𝓝 w := (hD_open k).mem_nhds hwk
  have h_diff_at : DifferentiableAt ℂ (seq k).1 w :=
    ((seq k).2.1 w hwk).differentiableAt hDk_nhds
  exact (h_diff_at.congr_of_eventuallyEq
    (Filter.eventually_of_mem hDk_nhds fun u hu => hF_eq_seq k hu)).differentiableWithinAt

theorem isHolomorphicExtensionDomain_iUnion_chain {n : ℕ} (D : ℕ → Set (Fin n → Fin 4 → ℂ))
    (hD0_open : IsOpen (D 0)) (hD0_conn : IsConnected (D 0))
    (h_step : ∀ k : ℕ, IsHolomorphicExtensionDomain (D k) (D (k + 1))) :
    IsHolomorphicExtensionDomain (D 0) (⋃ k : ℕ, D k) := by
  classical
  have hD_open : ∀ k : ℕ, IsOpen (D k) :=
    Nat.rec hD0_open fun k _ => (h_step k).1
  have hD_conn : ∀ k : ℕ, IsConnected (D k) :=
    Nat.rec hD0_conn fun k _ => (h_step k).2.1
  have hD_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → D i ⊆ D j := by
    intro i j hij
    induction j with
    | zero =>
      rcases Nat.le_zero.mp hij with rfl
      exact Set.Subset.rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact Set.Subset.rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (h_step j).2.2.1
  have hΩ_open : IsOpen (⋃ k : ℕ, D k) := isOpen_iUnion hD_open
  have hΩ_ne : (⋃ k : ℕ, D k).Nonempty :=
    hD0_conn.nonempty.mono (Set.subset_iUnion D 0)
  have hΩ_pre : IsPreconnected (⋃ k : ℕ, D k) := by
    refine isPreconnected_iUnion ?_ (fun k => (hD_conn k).isPreconnected)
    obtain ⟨z₀, hz₀⟩ := hD0_conn.nonempty
    exact ⟨z₀, Set.mem_iInter.mpr fun k => hD_mono (Nat.zero_le k) hz₀⟩
  refine ⟨hΩ_open, ⟨hΩ_ne, hΩ_pre⟩, Set.subset_iUnion D 0, fun f hf => ?_⟩
  let seq : ∀ k : ℕ,
      { F : (Fin n → Fin 4 → ℂ) → ℂ // DifferentiableOn ℂ F (D k) ∧ Set.EqOn F f (D 0) } :=
    Nat.rec ⟨f, hf, fun _ _ => rfl⟩ fun k Fk =>
      let Fk1 := Classical.choose ((h_step k).2.2.2 Fk.1 Fk.2.1)
      let hFk1 := Classical.choose_spec ((h_step k).2.2.2 Fk.1 Fk.2.1)
      ⟨Fk1, hFk1.1, fun z hz =>
        (hFk1.2 (hD_mono (Nat.zero_le k) hz)).trans (Fk.2.2 hz)⟩
  have h_seq_eq : ∀ ⦃k l : ℕ⦄, k ≤ l → Set.EqOn (seq l).1 (seq k).1 (D k) := by
    intro k l hkl
    exact holomorphicExtension_unique (hD_open k) (hD_conn k).isPreconnected
      hD0_open hD0_conn.nonempty (hD_mono (Nat.zero_le k))
      ((seq l).2.1.mono (hD_mono hkl)) (seq k).2.1
      (seq l).2.2 (seq k).2.2
  let F : (Fin n → Fin 4 → ℂ) → ℂ := fun z =>
    if h : ∃ k : ℕ, z ∈ D k then (seq (Classical.choose h)).1 z else 0
  have hF_eq_seq : ∀ k : ℕ, Set.EqOn F (seq k).1 (D k) := by
    intro k z hz
    have hex : ∃ j : ℕ, z ∈ D j := ⟨k, hz⟩
    simp only [F, dite_eq_left hex]
    let j := Classical.choose hex
    have hj : z ∈ D j := Classical.choose_spec hex
    rcases le_total k j with hkj | hjk
    · exact h_seq_eq hkj hz
    · exact (h_seq_eq hjk hj).symm
  refine ⟨F, fun z hz => ?_, fun z hz => (hF_eq_seq 0 hz).trans ((seq 0).2.2 hz)⟩
  rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
  have hDk_nhds : D k ∈ 𝓝 z := (hD_open k).mem_nhds hzk
  have h_diff_at : DifferentiableAt ℂ (seq k).1 z :=
    ((seq k).2.1 z hzk).differentiableAt hDk_nhds
  exact (h_diff_at.congr_of_eventuallyEq
    (Filter.eventually_of_mem hDk_nhds fun u hu => hF_eq_seq k hu)).differentiableWithinAt

private lemma conjInv3_invol (W : Fin 3 → ℂ) : conjInv3 (conjInv3 W) = W := by
  ext k
  simp [conjInv3]

private lemma conjInv3_image_eq_preimage (S : Set (Fin 3 → ℂ)) :
    conjInv3 '' S = conjInv3 ⁻¹' S := by
  ext W
  constructor
  · rintro ⟨W', hW', rfl⟩
    simpa [Set.mem_preimage, conjInv3_invol] using hW'
  · intro hW
    exact ⟨conjInv3 W, hW, conjInv3_invol W⟩

private lemma differentiableAt_conjInv3_comp {g : (Fin 3 → ℂ) → ℂ} {W : Fin 3 → ℂ}
    (hg : DifferentiableAt ℂ g (conjInv3 W)) :
    DifferentiableAt ℂ (fun X => starRingEnd ℂ (g (conjInv3 X))) W := by
  obtain ⟨L, hL⟩ := hg
  let conjCLE3 : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
    ContinuousLinearEquiv.piCongrRight fun _ => Complex.conjCLE
  have h_conjCLE3 : ∀ X, conjCLE3 X = conjInv3 X := fun X => by
    ext k
    rfl
  let L' : (Fin 3 → ℂ) →L[ℂ] ℂ :=
    { toFun := fun h => starRingEnd ℂ (L (conjInv3 h))
      map_add' := fun h₁ h₂ => by
        have hadd : conjInv3 (h₁ + h₂) = conjInv3 h₁ + conjInv3 h₂ := by
          ext k
          simp [conjInv3]
        rw [hadd, map_add, map_add]
      map_smul' := fun c h => by
        have hsmul : conjInv3 (c • h) = starRingEnd ℂ c • conjInv3 h := by
          ext k
          simp [conjInv3]
        rw [hsmul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul,
          Complex.conj_conj]
      cont :=
        (Complex.conjCLE.continuous.comp L.continuous).comp continuous_conjInv3 }
  have hR := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (conjInv3 W)
    (hL.restrictScalars ℝ)).comp W conjCLE3.toContinuousLinearMap.hasFDerivAt
  have hL'_eq : L'.restrictScalars ℝ =
      (Complex.conjCLE.toContinuousLinearMap.comp (L.restrictScalars ℝ)).comp
        conjCLE3.toContinuousLinearMap := by
    ext h
    simp [L', h_conjCLE3]
    rfl
  have hR' : HasFDerivAt (fun X => starRingEnd ℂ (g (conjInv3 X)))
      (L'.restrictScalars ℝ) W := by
    simpa [hL'_eq, Function.comp_def, h_conjCLE3] using hR
  exact ⟨L', hasFDerivAt_iff_isLittleO.mpr hR'.isLittleO⟩

theorem isHolomorphicExtensionDomainC_conjInv3_image {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_conj : ∀ W ∈ D, conjInv3 W ∈ D)
    (h_ext : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomainC D (conjInv3 '' Ω) := by
  have hΩ_open : IsOpen (conjInv3 '' Ω) := by
    rw [conjInv3_image_eq_preimage]
    exact h_ext.1.preimage continuous_conjInv3
  have hΩ_conn : IsConnected (conjInv3 '' Ω) :=
    h_ext.2.1.image conjInv3 continuous_conjInv3.continuousOn
  have hD_sub : D ⊆ conjInv3 '' Ω := fun W hW =>
    ⟨conjInv3 W, h_ext.2.2.1 (hD_conj W hW), conjInv3_invol W⟩
  refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
  let f_conj : (Fin 3 → ℂ) → ℂ := fun W => starRingEnd ℂ (f (conjInv3 W))
  have hf_conj : DifferentiableOn ℂ f_conj D := by
    intro W hW
    have hWc : conjInv3 W ∈ D := hD_conj W hW
    exact (differentiableAt_conjInv3_comp
      ((hf (conjInv3 W) hWc).differentiableAt (hD_open.mem_nhds hWc))).differentiableWithinAt
  obtain ⟨F_conj, hF_conj_diff, hF_conj_eq⟩ := h_ext.2.2.2 f_conj hf_conj
  let F : (Fin 3 → ℂ) → ℂ := fun W => starRingEnd ℂ (F_conj (conjInv3 W))
  refine ⟨F, fun W hW => ?_, fun W hW => ?_⟩
  · have hWc : conjInv3 W ∈ Ω := by
      rw [conjInv3_image_eq_preimage] at hW
      exact hW
    exact (differentiableAt_conjInv3_comp
      ((hF_conj_diff (conjInv3 W) hWc).differentiableAt
        (h_ext.1.mem_nhds hWc))).differentiableWithinAt
  · dsimp [F]
    rw [hF_conj_eq (hD_conj W hW)]
    dsimp [f_conj]
    rw [conjInv3_invol, Complex.conj_conj]

theorem isHolomorphicExtensionDomainC_union_disjoint_branches {D W₁ W₂ : Set (Fin 3 → ℂ)}
    (hD_ne : D.Nonempty)
    (h_ext₁ : IsHolomorphicExtensionDomainC D (D ∪ W₁))
    (h_ext₂ : IsHolomorphicExtensionDomainC D (D ∪ W₂))
    (h_disj : Disjoint W₁ W₂) :
    IsHolomorphicExtensionDomainC D (D ∪ W₁ ∪ W₂) := by
  classical
  have h_eq : D ∪ W₁ ∪ W₂ = (D ∪ W₁) ∪ (D ∪ W₂) := by
    ext W
    simp only [Set.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hΩ_open : IsOpen (D ∪ W₁ ∪ W₂) := by
    rw [h_eq]
    exact h_ext₁.1.union h_ext₂.1
  have hΩ_conn : IsConnected (D ∪ W₁ ∪ W₂) := by
    rw [h_eq]
    refine ⟨h_ext₁.2.1.nonempty.mono Set.subset_union_left, ?_⟩
    exact h_ext₁.2.1.isPreconnected.union'
      (hD_ne.mono (Set.subset_inter Set.subset_union_left Set.subset_union_left))
      h_ext₂.2.1.isPreconnected
  refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left.trans Set.subset_union_left, fun f hf => ?_⟩
  obtain ⟨F₁, hF₁_diff, hF₁_eq⟩ := h_ext₁.2.2.2 f hf
  obtain ⟨F₂, hF₂_diff, hF₂_eq⟩ := h_ext₂.2.2.2 f hf
  let F : (Fin 3 → ℂ) → ℂ := fun W => if W ∈ D ∪ W₁ then F₁ W else F₂ W
  have hF_eq₁ : Set.EqOn F F₁ (D ∪ W₁) := fun W hW => ite_eq_left hW
  have hF_eq₂ : Set.EqOn F F₂ (D ∪ W₂) := by
    intro W hW
    by_cases hWD : W ∈ D
    · dsimp [F]
      rw [ite_eq_left (Set.mem_union_left W₁ hWD)]
      exact (hF₁_eq hWD).trans (hF₂_eq hWD).symm
    · have hW₂ : W ∈ W₂ := hW.resolve_left hWD
      have hW₁ : W ∉ W₁ := Set.disjoint_right.mp h_disj hW₂
      have hnot : W ∉ D ∪ W₁ := fun h => Or.elim h hWD hW₁
      dsimp [F]
      rw [ite_eq_right hnot]
  refine ⟨F, fun W hW => ?_, fun W hW => (hF_eq₁ (Or.inl hW)).trans (hF₁_eq hW)⟩
  rcases h_eq ▸ hW with hW₁ | hW₂
  · have h_nhds : D ∪ W₁ ∈ 𝓝 W := h_ext₁.1.mem_nhds hW₁
    exact (((hF₁_diff W hW₁).differentiableAt h_nhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem h_nhds fun u hu => hF_eq₁ hu)).differentiableWithinAt
  · have h_nhds : D ∪ W₂ ∈ 𝓝 W := h_ext₂.1.mem_nhds hW₂
    exact (((hF₂_diff W hW₂).differentiableAt h_nhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem h_nhds fun u hu => hF_eq₂ hu)).differentiableWithinAt

theorem isHolomorphicExtensionDomainC_union_conjInv3_disjoint {D W : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hD_conj : ∀ X ∈ D, conjInv3 X ∈ D)
    (h_step : IsHolomorphicExtensionDomainC D (D ∪ W))
    (h_disj : Disjoint W (conjInv3 '' W)) :
    IsHolomorphicExtensionDomainC D (D ∪ W ∪ conjInv3 '' W) := by
  have h_conj := isHolomorphicExtensionDomainC_conjInv3_image hD_open hD_conj h_step
  have h_img : conjInv3 '' (D ∪ W) = D ∪ conjInv3 '' W := by
    rw [Set.image_union]
    congr 1
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hD_conj Y hY
    · intro hX
      exact ⟨conjInv3 X, hD_conj X hX, conjInv3_invol X⟩
  rw [h_img] at h_conj
  exact isHolomorphicExtensionDomainC_union_disjoint_branches hD_ne h_step h_conj h_disj

theorem isHolomorphicExtensionDomainC_scale_inv_single {c : ℝ} (hc : 0 < c)
    {D Ω : Set (Fin 3 → ℂ)} (hD_open : IsOpen D)
    (hD_scale : ∀ r : ℝ, 0 < r → ∀ W ∈ D, ((r : ℂ) • W) ∈ D)
    (h_ext : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomainC D ((fun W : Fin 3 → ℂ => (c : ℂ) • W) '' Ω) := by
  let S : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun W => (c : ℂ) • W
  let S_inv : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun W => ((c⁻¹ : ℝ) : ℂ) • W
  have hS_inv_S : ∀ W, S_inv (S W) = W := fun W => by
    ext k
    dsimp [S, S_inv]
    rw [← mul_assoc]
    have hmul : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hc.ne'
    rw [hmul, one_mul]
  have hS_S_inv : ∀ W, S (S_inv W) = W := fun W => by
    ext k
    dsimp [S, S_inv]
    rw [← mul_assoc]
    have hmul : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hc.ne'
    rw [hmul, one_mul]
  have hS_diff : Differentiable ℂ S := (differentiable_const (c : ℂ)).smul differentiable_id
  have hS_inv_diff : Differentiable ℂ S_inv :=
    (differentiable_const ((c⁻¹ : ℝ) : ℂ)).smul differentiable_id
  have h_img_eq : S '' Ω = S_inv ⁻¹' Ω := by
    ext W
    constructor
    · rintro ⟨W', hW', rfl⟩
      simpa [Set.mem_preimage, hS_inv_S] using hW'
    · intro hW
      exact ⟨S_inv W, hW, hS_S_inv W⟩
  have hΩ_open : IsOpen (S '' Ω) := by
    rw [h_img_eq]
    exact h_ext.1.preimage hS_inv_diff.continuous
  have hΩ_conn : IsConnected (S '' Ω) :=
    h_ext.2.1.image S hS_diff.continuous.continuousOn
  have hD_sub : D ⊆ S '' Ω := fun W hW =>
    ⟨S_inv W, h_ext.2.2.1 (hD_scale c⁻¹ (inv_pos.mpr hc) W hW), hS_S_inv W⟩
  refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
  have hfS : DifferentiableOn ℂ (f ∘ S) D := by
    intro W hW
    have hSW : S W ∈ D := hD_scale c hc W hW
    have hf_at : DifferentiableAt ℂ f (S W) :=
      (hf (S W) hSW).differentiableAt (hD_open.mem_nhds hSW)
    exact (hf_at.comp W (hS_diff W)).differentiableWithinAt
  obtain ⟨F₀, hF₀_diff, hF₀_eq⟩ := h_ext.2.2.2 (f ∘ S) hfS
  refine ⟨F₀ ∘ S_inv, hF₀_diff.comp hS_inv_diff.differentiableOn fun W hW => ?_, fun W hW => ?_⟩
  · rwa [h_img_eq] at hW
  · dsimp [Function.comp]
    rw [hF₀_eq (hD_scale c⁻¹ (inv_pos.mpr hc) W hW)]
    change f (S (S_inv W)) = f W
    rw [hS_S_inv]

private lemma kw58Domain3_subset_kw58SafeOpenSet3 : kw58Domain3 ⊆ kw58SafeOpenSet3 :=
  connectedComponentIn_subset kw58SafeOpenSet3 basePointInv3

private lemma cfg_holomorphicExtension_pullback_ne_zero_of_kw58 {Ω : Set (Fin 3 → Fin 4 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomain (invariantMap3 ⁻¹' kw58Domain3) Ω)
    (hΩ_cut : Ω ⊆ pairwiseCutDomain 3) {P : (Fin 3 → ℂ) → ℂ}
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ W ∈ kw58Domain3, P W ≠ 0) :
    ∀ z ∈ Ω, P (invariantMap3 z) ≠ 0 := by
  let D : Set (Fin 3 → Fin 4 → ℂ) := invariantMap3 ⁻¹' kw58Domain3
  let Q : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => P (invariantMap3 z)
  have hQ_diff : DifferentiableOn ℂ Q Ω :=
    hP_diff.comp differentiable_invariantMap3.differentiableOn
      fun z hz => (mem_pairwiseCutDomain_three_iff z).mp (hΩ_cut hz)
  have hQ_ne : ∀ z ∈ D, Q z ≠ 0 := fun z hz => hP_ne _ hz
  let f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => (Q z)⁻¹
  have hf_diff : DifferentiableOn ℂ f D := (hQ_diff.mono hΩ.2.2.1).inv hQ_ne
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf_diff
  have hD_open : IsOpen D := isOpen_kw58Domain3.preimage continuous_invariantMap3
  have hD_ne : D.Nonempty := by
    have hbase : basePointInv3 ∈ invariantPermutedTube3 :=
      invariantExtendedTube3_subset_invariantPermutedTube3
        (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
    obtain ⟨z₀, hz₀_pet, hz₀_eq⟩ := hbase
    refine ⟨z₀, ?_⟩
    change invariantMap3 z₀ ∈ kw58Domain3
    rw [hz₀_eq]
    exact invariantPermutedTube3_subset_kw58Domain3 ⟨z₀, hz₀_pet, hz₀_eq⟩
  have heq_on : Set.EqOn (fun z => F z * Q z) (fun _ => (1 : ℂ)) Ω := by
    refine differentiableOn_eqOn_of_isPreconnected hΩ.1 hΩ.2.1.isPreconnected
      (hF_diff.mul hQ_diff) (differentiableOn_const 1) hD_open hΩ.2.2.1 hD_ne fun z hz => ?_
    rw [hF_eq hz]
    exact inv_mul_cancel₀ (hQ_ne z hz)
  intro z hz hQz
  have h1 : F z * Q z = 1 := heq_on hz
  dsimp only [Q] at h1
  rw [hQz, mul_zero] at h1
  exact zero_ne_one h1

theorem isDomainOfHolomorphy_preimage_kw58Domain3 :
    IsDomainOfHolomorphy (invariantMap3 ⁻¹' kw58Domain3) := by
  let D : Set (Fin 3 → Fin 4 → ℂ) := invariantMap3 ⁻¹' kw58Domain3
  have hD_open : IsOpen D := isOpen_kw58Domain3.preimage continuous_invariantMap3
  have hD_conn : IsConnected D :=
    isConnected_preimage_invariantMap3 kw58Domain3_subset_invariantCutDomain3
      isConnected_kw58Domain3
  refine ⟨hD_open, hD_conn, fun Ω hΩ => ?_⟩
  have h_pet_sub : permutedExtendedTube 3 ⊆ D := by
    rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    exact Set.preimage_mono invariantPermutedTube3_subset_kw58Domain3
  have hD_cut : D ⊆ pairwiseCutDomain 3 := by
    rw [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
    exact Set.preimage_mono kw58Domain3_subset_invariantCutDomain3
  have hΩ_cut : Ω ⊆ pairwiseCutDomain 3 :=
    holomorphicExtension_subset_pairwiseCutDomain_of_permutedExtendedTube_subset 3
      h_pet_sub hD_cut hΩ
  have himg_safe : invariantMap3 '' Ω ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(mem_pairwiseCutDomain_three_iff z).mp (hΩ_cut hz), fun R hR => ?_⟩
    exact ⟨cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58FPrimePlus_differentiableOn hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58FPrimeMinus_differentiableOn hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58MixedPlus_differentiableOn 0 1 2 hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.2.1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58MixedMinus_differentiableOn 0 1 2 hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.2.2.1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58MixedPlus_differentiableOn 1 2 0 hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.2.2.2.1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58MixedMinus_differentiableOn 1 2 0 hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.2.2.2.2.1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58MixedPlus_differentiableOn 2 0 1 hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.2.2.2.2.2.1) z hz,
      cfg_holomorphicExtension_pullback_ne_zero_of_kw58 hΩ hΩ_cut
        (kw58MixedMinus_differentiableOn 2 0 1 hR)
        (fun W hW => ((kw58Domain3_subset_kw58SafeOpenSet3 hW).2 R hR).2.2.2.2.2.2.2) z hz⟩
  have hbase_img : basePointInv3 ∈ invariantMap3 '' Ω := by
    have hbase : basePointInv3 ∈ invariantPermutedTube3 :=
      invariantExtendedTube3_subset_invariantPermutedTube3
        (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
    obtain ⟨z₀, hz₀_pet, hz₀_eq⟩ := hbase
    exact ⟨z₀, hΩ.2.2.1 (h_pet_sub hz₀_pet), hz₀_eq⟩
  have himg_pre : IsPreconnected (invariantMap3 '' Ω) :=
    hΩ.2.1.isPreconnected.image invariantMap3 continuous_invariantMap3.continuousOn
  refine Set.Subset.antisymm (fun z hz => ?_) hΩ.2.2.1
  exact himg_pre.subset_connectedComponentIn hbase_img himg_safe ⟨z, hz, rfl⟩

theorem provisional_track3C_subset_kw58Domain3 :
    ∀ Ω : Set (Fin 3 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
      IsDomainOfHolomorphyC Ω → Ω ⊆ kw58Domain3 := by
  intro Ω hΩ hHol
  have h_eq : Ω = Ω := hHol.2.2 Ω (isHolomorphicExtensionDomainC_self hHol.1 hHol.2.1)
  exact h_eq ▸ holomorphicExtensionC_invariantPermutedTube3_subset_kw58Domain3 hΩ

theorem isHolomorphicExtensionDomainC_kw58Domain3_iff_maximal :
    IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ↔
      (Provisional_Track3C_ThreePointUnivalentEnvelope ∧
        ∀ Ω : Set (Fin 3 → ℂ),
          IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
          IsDomainOfHolomorphyC Ω → Ω = kw58Domain3) := by
  constructor
  · intro h_kw
    refine ⟨⟨kw58Domain3, h_kw, isDomainOfHolomorphyC_kw58Domain3,
      m2_track4_exactKW58Outer.2.1, m2_track4_exactKW58Outer.2.2.2.2.1⟩, ?_⟩
    intro Ω hΩ hHol
    have hΩ_sub : Ω ⊆ kw58Domain3 :=
      holomorphicExtensionC_invariantPermutedTube3_subset_kw58Domain3 hΩ
    have hΩ_kw : IsHolomorphicExtensionDomainC Ω kw58Domain3 := by
      refine ⟨isOpen_kw58Domain3, isConnected_kw58Domain3, hΩ_sub, fun f hf => ?_⟩
      obtain ⟨F, hF_diff, hF_eq⟩ := h_kw.2.2.2 f (hf.mono hΩ.2.2.1)
      refine ⟨F, hF_diff, ?_⟩
      exact holomorphicExtensionC_unique hΩ.1 hΩ.2.1.isPreconnected
        isOpen_invariantPermutedTube3 isConnected_invariantPermutedTube3.nonempty hΩ.2.2.1
        (hF_diff.mono hΩ_sub) hf hF_eq (fun _ _ => rfl)
    exact (hHol.2.2 kw58Domain3 hΩ_kw).symm
  · rintro ⟨⟨Ω, hΩ_ext, hΩ_hol, _, _⟩, h_max⟩
    rwa [← h_max Ω hΩ_ext hΩ_hol]

private def rangeHomeomorphOfInjectiveProj {n : ℕ}
    (E : RiemannDomainCfg n) (hinj : Function.Injective E.proj) :
    @Homeomorph E.carrier (Set.range E.proj) E.top _ :=
  letI := E.top
  let f : E.carrier → Set.range E.proj := fun p => ⟨E.proj p, p, rfl⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, p, rfl⟩ => ⟨p, rfl⟩⟩
  let e := Equiv.ofBijective f hbij
  { toEquiv := e
    continuous_toFun := E.isLocalHomeomorph.continuous.subtype_mk _
    continuous_invFun := continuous_def.mpr fun U hU => by
      have himg : e.symm ⁻¹' U = Subtype.val ⁻¹' (E.proj '' U) := by
        ext ⟨z, hz⟩
        constructor
        · intro h
          refine ⟨e.symm ⟨z, hz⟩, h, ?_⟩
          have hfx := e.apply_symm_apply ⟨z, hz⟩
          exact congrArg Subtype.val hfx
        · rintro ⟨p, hp, hpz⟩
          have heq : (⟨z, hz⟩ : Set.range E.proj) = f p := Subtype.ext hpz.symm
          change e.symm ⟨z, hz⟩ ∈ U
          rw [heq]
          change e.symm (e p) ∈ U
          rwa [e.symm_apply_apply p]
      change IsOpen (e.symm ⁻¹' U)
      rw [himg]
      exact (E.isLocalHomeomorph.isOpenMap U hU).preimage continuous_subtype_val }

private lemma differentiableOn_range_of_holomorphicOnRiemannDomain {n : ℕ}
    (E : RiemannDomainCfg n) (hinj : Function.Injective E.proj)
    (F_R : E.carrier → ℂ) (hF_R : IsHolomorphicOnRiemannDomain E F_R) :
    letI := E.top
    letI := Classical.propDecidable
    DifferentiableOn ℂ
      (fun z : Cfg n =>
        if hz : z ∈ Set.range E.proj then
          F_R ((rangeHomeomorphOfInjectiveProj E hinj).symm ⟨z, hz⟩)
        else 0)
      (Set.range E.proj) := by
  classical
  let := E.top
  let e := rangeHomeomorphOfInjectiveProj E hinj
  let F : Cfg n → ℂ := fun z => if hz : z ∈ Set.range E.proj then F_R (e.symm ⟨z, hz⟩) else 0
  intro z hz
  let p := e.symm ⟨z, hz⟩
  have hp_proj : E.proj p = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  obtain ⟨U, hU_open, hpU, g, hg_an, hU_eq⟩ := hF_R p
  let V : Set (Cfg n) := E.proj '' U
  have hV_open : IsOpen V := E.isLocalHomeomorph.isOpenMap U hU_open
  have hzV : z ∈ V := ⟨p, hpU, hp_proj⟩
  have h_ev : F =ᶠ[𝓝 z] g := by
    refine Filter.eventually_of_mem (hV_open.mem_nhds hzV) ?_
    rintro w ⟨q, hqU, rfl⟩
    have hw_range : E.proj q ∈ Set.range E.proj := ⟨q, rfl⟩
    have hq_symm : e.symm ⟨E.proj q, hw_range⟩ = q := by
      apply hinj
      exact congrArg Subtype.val (e.apply_symm_apply ⟨E.proj q, hw_range⟩)
    dsimp [F]
    rw [dite_eq_left hw_range, hq_symm]
    exact hU_eq hqU
  have hg_at : AnalyticAt ℂ g z := by rwa [← hp_proj]
  exact (hg_at.differentiableAt.congr_of_eventuallyEq h_ev).differentiableWithinAt

theorem univalent_range_of_injective_proj {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (hinj : Function.Injective H.domain.proj) :
    IsHolomorphicExtensionDomain (permutedExtendedTube n) (Set.range H.domain.proj) ∧
    IsDomainOfHolomorphy (Set.range H.domain.proj) ∧
    Nonempty (@Homeomorph H.domain.carrier (Set.range H.domain.proj) H.domain.top _) := by
  classical
  let := H.domain.top
  let := H.domain.conn
  let Ω : Set (Cfg n) := Set.range H.domain.proj
  have hΩ_img : Ω = H.domain.proj '' Set.univ := Set.image_univ.symm
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_img]
    exact H.domain.isLocalHomeomorph.isOpenMap Set.univ isOpen_univ
  have hΩ_conn : IsConnected Ω := by
    rw [hΩ_img]
    exact isConnected_univ.image H.domain.proj H.domain.isLocalHomeomorph.continuous.continuousOn
  have h_pet_sub : permutedExtendedTube n ⊆ Ω := fun z hz =>
    ⟨H.embed ⟨z, hz⟩, H.proj_embed ⟨z, hz⟩⟩
  let e := rangeHomeomorphOfInjectiveProj H.domain hinj
  have h_ext : IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω := by
    refine ⟨hΩ_open, hΩ_conn, h_pet_sub, fun f hf => ?_⟩
    obtain ⟨F_R, hF_R_hol, hF_R_eq⟩ := H.extends_all f hf
    let F : Cfg n → ℂ := fun z => if hz : z ∈ Ω then F_R (e.symm ⟨z, hz⟩) else 0
    refine ⟨F, differentiableOn_range_of_holomorphicOnRiemannDomain H.domain hinj F_R hF_R_hol,
      fun z hz => ?_⟩
    have hzΩ : z ∈ Ω := h_pet_sub hz
    have h_symm : e.symm ⟨z, hzΩ⟩ = H.embed ⟨z, hz⟩ := by
      apply hinj
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨z, hzΩ⟩)).trans (H.proj_embed ⟨z, hz⟩).symm
    dsimp [F]
    rw [dite_eq_left hzΩ, h_symm]
    exact hF_R_eq ⟨z, hz⟩
  have h_dom : IsDomainOfHolomorphy Ω := by
    refine ⟨hΩ_open, hΩ_conn, fun Ω' hΩ' => ?_⟩
    let EΩ' := univalentRiemannDomain Ω' hΩ'.1 hΩ'.2.1
    let := EΩ'.top
    let φ : RiemannDomainMorphism H.domain EΩ' :=
      { toFun := fun p => ⟨H.domain.proj p, hΩ'.2.2.1 ⟨p, rfl⟩⟩
        continuous_toFun := H.domain.isLocalHomeomorph.continuous.subtype_mk _
        proj_comp := fun _ => rfl }
    have hφ_bij : Function.Bijective φ.toFun := by
      refine isRiemannDomainOfHolomorphy_of_universal H hUniv EΩ' φ fun f_R hf_R => ?_
      let g : Cfg n → ℂ := fun z => if hz : z ∈ Ω then f_R (e.symm ⟨z, hz⟩) else 0
      have hg_diff : DifferentiableOn ℂ g Ω :=
        differentiableOn_range_of_holomorphicOnRiemannDomain H.domain hinj f_R hf_R
      obtain ⟨G, hG_diff, hG_eq⟩ := hΩ'.2.2.2 g hg_diff
      have hG_an : AnalyticOnNhd ℂ G Ω' := analyticOnNhd_of_differentiableOn_cfg hΩ'.1 hG_diff
      refine ⟨fun q => G q.1, fun q => ?_, fun p => ?_⟩
      · refine ⟨Set.univ, isOpen_univ, Set.mem_univ q, G, hG_an q.1 q.2, fun _ _ => rfl⟩
      · change G (H.domain.proj p) = f_R p
        have hpΩ : H.domain.proj p ∈ Ω := ⟨p, rfl⟩
        rw [hG_eq hpΩ]
        have h_symm : e.symm ⟨H.domain.proj p, hpΩ⟩ = p := by
          apply hinj
          exact congrArg Subtype.val (e.apply_symm_apply ⟨H.domain.proj p, hpΩ⟩)
        dsimp [g]
        rw [dite_eq_left hpΩ, h_symm]
    refine Set.Subset.antisymm (fun z hz => ?_) hΩ'.2.2.1
    obtain ⟨p, hp⟩ := hφ_bij.surjective ⟨z, hz⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  exact ⟨h_ext, h_dom, ⟨e⟩⟩

theorem isHolomorphicExtensionDomain_preimage_kw58Domain3_iff_riemannUnivalent
    (H : RiemannHolomorphicExtension (permutedExtendedTube 3))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube 3) H) :
    IsHolomorphicExtensionDomain (permutedExtendedTube 3) (invariantMap3 ⁻¹' kw58Domain3) ↔
      (Function.Injective H.domain.proj ∧
        Set.range H.domain.proj = invariantMap3 ⁻¹' kw58Domain3) := by
  let D : Set (Cfg 3) := invariantMap3 ⁻¹' kw58Domain3
  constructor
  · intro hExt
    let UD := univalentRiemannDomain D hExt.1 hExt.2.1
    let := UD.top
    let := H.domain.top
    let ED : RiemannHolomorphicExtension (permutedExtendedTube 3) :=
      { domain := UD
        embed := fun z => ⟨z.1, hExt.2.2.1 z.2⟩
        continuous_embed := continuous_subtype_val.subtype_mk _
        proj_embed := fun _ => rfl
        extends_all := fun f hf => by
          obtain ⟨F, hF_diff, hF_eq⟩ := hExt.2.2.2 f hf
          have hF_an : AnalyticOnNhd ℂ F D := analyticOnNhd_of_differentiableOn_cfg hExt.1 hF_diff
          refine ⟨fun q => F q.1, fun q => ?_, fun z => hF_eq z.2⟩
          exact ⟨Set.univ, isOpen_univ, Set.mem_univ q, F, hF_an q.1 q.2, fun _ _ => rfl⟩ }
    obtain ⟨φ, hφ_emb, _⟩ := hUniv ED
    have hH_mem : ∀ p : H.domain.carrier, H.domain.proj p ∈ D := fun p =>
      riemannHolomorphicExtension_three_invariantMap3_mem_kw58Domain3 H p
    let ψ : RiemannDomainMorphism H.domain UD :=
      { toFun := fun p => ⟨H.domain.proj p, hH_mem p⟩
        continuous_toFun := H.domain.isLocalHomeomorph.continuous.subtype_mk _
        proj_comp := fun _ => rfl }
    let ψφ : RiemannDomainMorphism UD UD :=
      { toFun := fun q => ψ.toFun (φ.toFun q)
        continuous_toFun := ψ.continuous_toFun.comp φ.continuous_toFun
        proj_comp := fun q => (ψ.proj_comp (φ.toFun q)).trans (φ.proj_comp q) }
    let idUD : RiemannDomainMorphism UD UD :=
      { toFun := id
        continuous_toFun := continuous_id
        proj_comp := fun _ => rfl }
    have hleft : ∀ q : UD.carrier, ψ.toFun (φ.toFun q) = q :=
      riemannDomainMorphism_eq_of_point ψφ idUD
        ⟨ED.embed (sheafBasePt 3), Subtype.ext (ψ.proj_comp _ |>.trans (φ.proj_comp _))⟩
    let φψ : RiemannDomainMorphism H.domain H.domain :=
      { toFun := fun p => φ.toFun (ψ.toFun p)
        continuous_toFun := φ.continuous_toFun.comp ψ.continuous_toFun
        proj_comp := fun p => (φ.proj_comp (ψ.toFun p)).trans (ψ.proj_comp p) }
    let idH : RiemannDomainMorphism H.domain H.domain :=
      { toFun := id
        continuous_toFun := continuous_id
        proj_comp := fun _ => rfl }
    have hright : ∀ p : H.domain.carrier, φ.toFun (ψ.toFun p) = p :=
      riemannDomainMorphism_eq_of_point φψ idH
        ⟨H.embed (sheafBasePt 3), by
          change φ.toFun (ψ.toFun (H.embed (sheafBasePt 3))) = H.embed (sheafBasePt 3)
          have h_emb : ψ.toFun (H.embed (sheafBasePt 3)) = ED.embed (sheafBasePt 3) :=
            Subtype.ext (H.proj_embed (sheafBasePt 3))
          rw [h_emb, hφ_emb]⟩
    have hψ_bij : Function.Bijective ψ.toFun :=
      Function.bijective_iff_has_inverse.mpr ⟨φ.toFun, hright, hleft⟩
    refine ⟨fun p₁ p₂ h => hψ_bij.injective (Subtype.ext h), ?_⟩
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact hH_mem p
    · intro hz
      obtain ⟨p, hp⟩ := hψ_bij.surjective ⟨z, hz⟩
      exact ⟨p, congrArg Subtype.val hp⟩
  · rintro ⟨hinj, hrange⟩
    have h_ext := (univalent_range_of_injective_proj H hUniv hinj).1
    rwa [hrange] at h_ext

theorem isHolomorphicExtensionDomain_preimage_kw58Domain3_imp_track3C :
    IsHolomorphicExtensionDomain (permutedExtendedTube 3) (invariantMap3 ⁻¹' kw58Domain3) →
    IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ∧
    Provisional_Track3C_ThreePointUnivalentEnvelope := by
  intro hExt
  have h_inv_ext : IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 := by
    refine (invariant_extension_threePoint_iff isOpen_invariantPermutedTube3
      invariantPermutedTube3_subset_invariantCutDomain3
      kw58Domain3_subset_invariantCutDomain3).mpr ?_
    have h_sub : invariantMap3 ⁻¹' invariantPermutedTube3 ⊆ invariantMap3 ⁻¹' kw58Domain3 := by
      rw [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
      exact hExt.2.2.1
    refine ⟨hExt.1, hExt.2.1, h_sub, fun f hf_diff hf_poin => ?_⟩
    have hf_diff' : DifferentiableOn ℂ f (permutedExtendedTube 3) := by
      rwa [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have hf_poin' : IsComplexPoincareInvariantOn 3 (permutedExtendedTube 3) f := by
      rwa [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    obtain ⟨F, hF_diff, hF_eq⟩ := hExt.2.2.2 f hf_diff'
    have hF_poin : IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' kw58Domain3) F := by
      constructor
      · intro z hz c hzc
        let T : Cfg 3 → Cfg 3 := fun w i => w i + c
        have hT_diff : Differentiable ℂ T :=
          differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c)
        have hT_maps : Set.MapsTo T (invariantMap3 ⁻¹' kw58Domain3)
            (invariantMap3 ⁻¹' kw58Domain3) := fun w hw => by
          change invariantMap3 (fun i => w i + c) ∈ kw58Domain3
          rwa [invariantMap3_add_const]
        have heq : Set.EqOn (F ∘ T) F (invariantMap3 ⁻¹' kw58Domain3) := by
          refine holomorphicExtension_unique hExt.1 hExt.2.1.isPreconnected
            (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
            hExt.2.2.1 (hF_diff.comp hT_diff.differentiableOn hT_maps) hF_diff ?_
            (fun w hw => hF_eq hw)
          intro w hw
          dsimp [Function.comp, T]
          have hw_tr : (fun i => w i + c) ∈ permutedExtendedTube 3 :=
            permutedExtendedTube_add_const 3 c hw
          rw [hF_eq hw_tr]
          exact hf_poin'.1 w hw c hw_tr
        exact heq hz
      · intro z hz Λ hzΛ
        let L := lorentzCfgCLM 3 Λ
        have hL_maps : Set.MapsTo L (invariantMap3 ⁻¹' kw58Domain3)
            (invariantMap3 ⁻¹' kw58Domain3) := fun w hw => by
          change invariantMap3 (Λ • w) ∈ kw58Domain3
          rwa [invariantMap3_lorentz_invariant]
        have heq : Set.EqOn (F ∘ L) F (invariantMap3 ⁻¹' kw58Domain3) := by
          refine holomorphicExtension_unique hExt.1 hExt.2.1.isPreconnected
            (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
            hExt.2.2.1 (hF_diff.comp L.differentiable.differentiableOn hL_maps) hF_diff ?_
            (fun w hw => hF_eq hw)
          intro w hw
          dsimp [Function.comp, L, lorentzCfgCLM]
          have hw_lor : Λ • w ∈ permutedExtendedTube 3 :=
            permutedExtendedTube_lorentz_invariant 3 Λ hw
          rw [hF_eq hw_lor]
          exact hf_poin'.2 w hw Λ hw_lor
        exact heq hz
    have hF_poin' : IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' kw58Domain3) F := hF_poin
    refine ⟨F, hF_diff, hF_poin', fun z hz => ?_⟩
    rw [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3] at hz
    exact hF_eq hz
  refine ⟨h_inv_ext, ⟨kw58Domain3, h_inv_ext, isDomainOfHolomorphyC_kw58Domain3,
    m2_track4_exactKW58Outer.2.1, m2_track4_exactKW58Outer.2.2.2.2.1⟩⟩

theorem m3_track3A_kontinuitat_and_equiv :
    (∀ {m : ℕ} (D : ℕ → Set (Fin m → ℂ)),
      IsOpen (D 0) → IsConnected (D 0) →
      (∀ k : ℕ, IsHolomorphicExtensionDomainC (D k) (D (k + 1))) →
      IsHolomorphicExtensionDomainC (D 0) (⋃ k : ℕ, D k)) ∧
    (∀ {n : ℕ} (D : ℕ → Set (Fin n → Fin 4 → ℂ)),
      IsOpen (D 0) → IsConnected (D 0) →
      (∀ k : ℕ, IsHolomorphicExtensionDomain (D k) (D (k + 1))) →
      IsHolomorphicExtensionDomain (D 0) (⋃ k : ℕ, D k)) ∧
    (∀ {D Ω : Set (Fin 3 → ℂ)},
      IsOpen D → (∀ W ∈ D, conjInv3 W ∈ D) →
      IsHolomorphicExtensionDomainC D Ω →
      IsHolomorphicExtensionDomainC D (conjInv3 '' Ω)) ∧
    (∀ {D W₁ W₂ : Set (Fin 3 → ℂ)},
      D.Nonempty → IsHolomorphicExtensionDomainC D (D ∪ W₁) →
      IsHolomorphicExtensionDomainC D (D ∪ W₂) → Disjoint W₁ W₂ →
      IsHolomorphicExtensionDomainC D (D ∪ W₁ ∪ W₂)) ∧
    (∀ {D W : Set (Fin 3 → ℂ)},
      IsOpen D → D.Nonempty → (∀ X ∈ D, conjInv3 X ∈ D) →
      IsHolomorphicExtensionDomainC D (D ∪ W) → Disjoint W (conjInv3 '' W) →
      IsHolomorphicExtensionDomainC D (D ∪ W ∪ conjInv3 '' W)) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {D Ω : Set (Fin 3 → ℂ)},
      IsOpen D → (∀ r : ℝ, 0 < r → ∀ W ∈ D, ((r : ℂ) • W) ∈ D) →
      IsHolomorphicExtensionDomainC D Ω →
      IsHolomorphicExtensionDomainC D ((fun W : Fin 3 → ℂ => (c : ℂ) • W) '' Ω)) ∧
    IsDomainOfHolomorphy (invariantMap3 ⁻¹' kw58Domain3) ∧
    (∀ Ω : Set (Fin 3 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
      IsDomainOfHolomorphyC Ω → Ω ⊆ kw58Domain3) ∧
    (IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ↔
      (Provisional_Track3C_ThreePointUnivalentEnvelope ∧
        ∀ Ω : Set (Fin 3 → ℂ),
          IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
          IsDomainOfHolomorphyC Ω → Ω = kw58Domain3)) ∧
    (∀ {n : ℕ} (H : RiemannHolomorphicExtension (permutedExtendedTube n)),
      IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H →
      Function.Injective H.domain.proj →
      IsHolomorphicExtensionDomain (permutedExtendedTube n) (Set.range H.domain.proj) ∧
      IsDomainOfHolomorphy (Set.range H.domain.proj) ∧
      Nonempty (@Homeomorph H.domain.carrier (Set.range H.domain.proj) H.domain.top _)) ∧
    (∀ (H : RiemannHolomorphicExtension (permutedExtendedTube 3)),
      IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube 3) H →
      (IsHolomorphicExtensionDomain (permutedExtendedTube 3) (invariantMap3 ⁻¹' kw58Domain3) ↔
        (Function.Injective H.domain.proj ∧
          Set.range H.domain.proj = invariantMap3 ⁻¹' kw58Domain3))) ∧
    (IsHolomorphicExtensionDomain (permutedExtendedTube 3) (invariantMap3 ⁻¹' kw58Domain3) →
      IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ∧
      Provisional_Track3C_ThreePointUnivalentEnvelope) :=
  ⟨fun D h0 hc hs => isHolomorphicExtensionDomainC_iUnion_chain D h0 hc hs,
   fun D h0 hc hs => isHolomorphicExtensionDomain_iUnion_chain D h0 hc hs,
   fun h0 hc he => isHolomorphicExtensionDomainC_conjInv3_image h0 hc he,
   fun hne h1 h2 hd => isHolomorphicExtensionDomainC_union_disjoint_branches hne h1 h2 hd,
   fun h0 hne hc hs hd => isHolomorphicExtensionDomainC_union_conjInv3_disjoint h0 hne hc hs hd,
   fun {_} hc {_ _} h0 hs he => isHolomorphicExtensionDomainC_scale_inv_single hc h0 hs he,
   isDomainOfHolomorphy_preimage_kw58Domain3,
   provisional_track3C_subset_kw58Domain3,
   isHolomorphicExtensionDomainC_kw58Domain3_iff_maximal,
   fun H hU hi => univalent_range_of_injective_proj H hU hi,
   fun H hU => isHolomorphicExtensionDomain_preimage_kw58Domain3_iff_riemannUnivalent H hU,
   isHolomorphicExtensionDomain_preimage_kw58Domain3_imp_track3C⟩

end

end QFT
