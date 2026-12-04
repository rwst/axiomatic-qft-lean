import QFT.Envelope.Core.Statements

open scoped Topology BigOperators
open Geometry Filter

namespace QFT

noncomputable section

abbrev Cfg (n : ℕ) : Type := Fin n → Fin 4 → ℂ

abbrev HolD (n : ℕ) : Type :=
  { f : Cfg n → ℂ // DifferentiableOn ℂ f (permutedExtendedTube n) }

lemma isHolomorphicOnRiemannDomain_const {n : ℕ} (E : RiemannDomainCfg n) (c : ℂ) :
    IsHolomorphicOnRiemannDomain E (fun _ => c) := by
  let := E.top
  intro p
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun _ => c, analyticAt_const, fun _ _ => rfl⟩

lemma isHolomorphicOnRiemannDomain_add {n : ℕ} {E : RiemannDomainCfg n}
    {F₁ F₂ : E.carrier → ℂ}
    (h₁ : IsHolomorphicOnRiemannDomain E F₁) (h₂ : IsHolomorphicOnRiemannDomain E F₂) :
    IsHolomorphicOnRiemannDomain E (fun p => F₁ p + F₂ p) := by
  let := E.top
  intro p
  obtain ⟨U₁, hU₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p
  obtain ⟨U₂, hU₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩, fun z => g₁ z + g₂ z, hg₁.add hg₂, ?_⟩
  intro q ⟨hq₁, hq₂⟩
  exact congrArg₂ (· + ·) (heq₁ hq₁) (heq₂ hq₂)

lemma isHolomorphicOnRiemannDomain_sub {n : ℕ} {E : RiemannDomainCfg n}
    {F₁ F₂ : E.carrier → ℂ}
    (h₁ : IsHolomorphicOnRiemannDomain E F₁) (h₂ : IsHolomorphicOnRiemannDomain E F₂) :
    IsHolomorphicOnRiemannDomain E (fun p => F₁ p - F₂ p) := by
  let := E.top
  intro p
  obtain ⟨U₁, hU₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p
  obtain ⟨U₂, hU₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩, fun z => g₁ z - g₂ z, hg₁.sub hg₂, ?_⟩
  intro q ⟨hq₁, hq₂⟩
  exact congrArg₂ (· - ·) (heq₁ hq₁) (heq₂ hq₂)

lemma isHolomorphicOnRiemannDomain_const_mul {n : ℕ} {E : RiemannDomainCfg n}
    (c : ℂ) {F : E.carrier → ℂ} (hF : IsHolomorphicOnRiemannDomain E F) :
    IsHolomorphicOnRiemannDomain E (fun p => c * F p) := by
  let := E.top
  intro p
  obtain ⟨U, hU, hp, g, hg, heq⟩ := hF p
  refine ⟨U, hU, hp, fun z => c * g z, analyticAt_const.mul hg, ?_⟩
  intro q hq
  exact congrArg (c * ·) (heq hq)

lemma isHolomorphicOnRiemannDomain_finset_sum {n : ℕ} {E : RiemannDomainCfg n}
    {κ : Type*} (s : Finset κ) (F : κ → E.carrier → ℂ)
    (hF : ∀ k ∈ s, IsHolomorphicOnRiemannDomain E (F k)) :
    IsHolomorphicOnRiemannDomain E (fun p => ∑ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHolomorphicOnRiemannDomain_const E 0
  | @insert a s ha ih =>
    have h1 : IsHolomorphicOnRiemannDomain E (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsHolomorphicOnRiemannDomain E (fun p => ∑ k ∈ s, F k p) :=
      ih fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have h_eq : (fun p => ∑ k ∈ insert a s, F k p) = fun p => F a p + ∑ k ∈ s, F k p := by
      ext p
      exact Finset.sum_insert ha
    rw [h_eq]
    exact isHolomorphicOnRiemannDomain_add h1 h2

lemma isHolomorphicOnRiemannDomain_mul_proj_analytic {n : ℕ} {E : RiemannDomainCfg n}
    {h : Cfg n → ℂ} (hh : ∀ z, AnalyticAt ℂ h z)
    {F : E.carrier → ℂ} (hF : IsHolomorphicOnRiemannDomain E F) :
    IsHolomorphicOnRiemannDomain E (fun p => h (E.proj p) * F p) := by
  let := E.top
  intro p
  obtain ⟨U, hU, hp, g, hg, heq⟩ := hF p
  refine ⟨U, hU, hp, fun z => h z * g z, (hh (E.proj p)).mul hg, ?_⟩
  intro q hq
  exact congrArg (h (E.proj q) * ·) (heq hq)

lemma isHolomorphicOnRiemannDomain_comp_of_analytic_proj {n : ℕ} {E : RiemannDomainCfg n}
    {φ : E.carrier → E.carrier} (hφ_cont : @Continuous _ _ E.top E.top φ)
    {T : Cfg n → Cfg n} (hT_an : ∀ z, AnalyticAt ℂ T z)
    (hφ_proj : ∀ p, E.proj (φ p) = T (E.proj p))
    {F : E.carrier → ℂ} (hF : IsHolomorphicOnRiemannDomain E F) :
    IsHolomorphicOnRiemannDomain E (fun p => F (φ p)) := by
  let := E.top
  intro p
  obtain ⟨U, hU, hp, g, hg, heq⟩ := hF (φ p)
  have hg' : AnalyticAt ℂ (fun z => g (T z)) (E.proj p) := by
    have h1 : AnalyticAt ℂ g (T (E.proj p)) := by
      rw [← hφ_proj p]
      exact hg
    exact h1.comp (hT_an (E.proj p))
  refine ⟨φ ⁻¹' U, hU.preimage hφ_cont, hp, fun z => g (T z), hg', ?_⟩
  intro q hq
  change F (φ q) = g (T (E.proj q))
  rw [← hφ_proj q]
  exact heq hq

lemma riemannDomain_identity_of_open {n : ℕ} (E : RiemannDomainCfg n)
    {F₁ F₂ : E.carrier → ℂ}
    (h₁ : IsHolomorphicOnRiemannDomain E F₁) (h₂ : IsHolomorphicOnRiemannDomain E F₂)
    {W : Set E.carrier} (hW_open : @IsOpen _ E.top W) (hW_ne : W.Nonempty)
    (hW_eq : Set.EqOn F₁ F₂ W) :
    ∀ p : E.carrier, F₁ p = F₂ p := by
  let := E.top
  let := E.t2
  let := E.conn
  let S : Set E.carrier := { p | ∃ V : Set E.carrier, IsOpen V ∧ p ∈ V ∧ Set.EqOn F₁ F₂ V }
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨V, hV_open, hpV, hV_eq⟩
    exact ⟨V, fun q hq => ⟨V, hV_open, hq, hV_eq⟩, hV_open, hpV⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hpS
    obtain ⟨U₁, hU₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p
    obtain ⟨U₂, hU₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p
    obtain ⟨e, hp_src, he_eq⟩ := E.isLocalHomeomorph p
    have h_proj_eq : ∀ q, E.proj q = e q := fun q => congrFun he_eq q
    have h_ball_an₁ : ∃ r₁ : ℝ, 0 < r₁ ∧ AnalyticOnNhd ℂ g₁ (Metric.ball (e p) r₁) := by
      have h_ev := hg₁.eventually_analyticAt
      rw [← h_proj_eq p]
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp h_ev
      exact ⟨r₁, hr₁, fun y hy => hr₁_sub (by simpa [h_proj_eq p] using hy)⟩
    have h_ball_an₂ : ∃ r₂ : ℝ, 0 < r₂ ∧ AnalyticOnNhd ℂ g₂ (Metric.ball (e p) r₂) := by
      have h_ev := hg₂.eventually_analyticAt
      rw [← h_proj_eq p]
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp h_ev
      exact ⟨r₂, hr₂, fun y hy => hr₂_sub (by simpa [h_proj_eq p] using hy)⟩
    obtain ⟨r₁, hr₁, hgan₁⟩ := h_ball_an₁
    obtain ⟨r₂, hr₂, hgan₂⟩ := h_ball_an₂
    have hep_tgt : e p ∈ e.target := e.map_source hp_src
    obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.isOpen_iff.mp e.open_target (e p) hep_tgt
    let r : ℝ := min r₁ (min r₂ r₃)
    have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
    have h_sub₁ : Metric.ball (e p) r ⊆ Metric.ball (e p) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have h_sub₂ : Metric.ball (e p) r ⊆ Metric.ball (e p) r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    let U : Set E.carrier := (U₁ ∩ U₂) ∩ (e.source ∩ e ⁻¹' Metric.ball (e p) r)
    have hU_open : IsOpen U :=
      (hU₁.inter hU₂).inter (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hpU : p ∈ U :=
      ⟨⟨hp₁, hp₂⟩, hp_src, (Metric.mem_ball_self hr : e p ∈ Metric.ball (e p) r)⟩
    refine ⟨U, fun q hqU hqS => hpS ?_, hU_open, hpU⟩
    obtain ⟨V, hV_open, hqV, hV_eq⟩ := hqS
    let W' : Set E.carrier := U ∩ V
    have hW'_open : IsOpen W' := hU_open.inter hV_open
    have hW'_sub : W' ⊆ e.source := fun x hx => hx.1.2.1
    have hqW' : q ∈ W' := ⟨hqU, hqV⟩
    have himg_open : IsOpen (e '' W') := e.isOpen_image_of_subset_source hW'_open hW'_sub
    have heq_img : e q ∈ e '' W' := ⟨q, hqW', rfl⟩
    have hev : g₁ =ᶠ[𝓝 (e q)] g₂ := by
      refine Filter.eventually_of_mem (himg_open.mem_nhds heq_img) ?_
      rintro y ⟨x, hxW', rfl⟩
      have hx1 : x ∈ U₁ := hxW'.1.1.1
      have hx2 : x ∈ U₂ := hxW'.1.1.2
      have hxV : x ∈ V := hxW'.2
      have h1x : F₁ x = g₁ (e x) := by simpa [h_proj_eq x] using heq₁ hx1
      have h2x : F₂ x = g₂ (e x) := by simpa [h_proj_eq x] using heq₂ hx2
      calc g₁ (e x) = F₁ x := h1x.symm
        _ = F₂ x := hV_eq hxV
        _ = g₂ (e x) := h2x
    have h_eq_ball : Set.EqOn g₁ g₂ (Metric.ball (e p) r) :=
      (hgan₁.mono h_sub₁).eqOn_of_preconnected_of_eventuallyEq (hgan₂.mono h_sub₂)
        (convex_ball (e p) r).isPreconnected hqU.2.2 hev
    refine ⟨U, hU_open, hpU, fun x hxU => ?_⟩
    have hx1 : x ∈ U₁ := hxU.1.1
    have hx2 : x ∈ U₂ := hxU.1.2
    have hxB : e x ∈ Metric.ball (e p) r := hxU.2.2
    have h1x : F₁ x = g₁ (e x) := by simpa [h_proj_eq x] using heq₁ hx1
    have h2x : F₂ x = g₂ (e x) := by simpa [h_proj_eq x] using heq₂ hx2
    exact h1x.trans ((h_eq_ball hxB).trans h2x.symm)
  have hS_ne : S.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    exact ⟨w₀, W, hW_open, hw₀, hW_eq⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro p
  have hpS : p ∈ S := by rw [hS_univ]; trivial
  obtain ⟨V, _, hpV, hV_eq⟩ := hpS
  exact hV_eq hpV

lemma riemannDomain_identity_of_embed {n : ℕ}
    (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    {F₁ F₂ : E.domain.carrier → ℂ}
    (h₁ : IsHolomorphicOnRiemannDomain E.domain F₁)
    (h₂ : IsHolomorphicOnRiemannDomain E.domain F₂)
    (h_eq : ∀ z : permutedExtendedTube n, F₁ (E.embed z) = F₂ (E.embed z)) :
    ∀ p : E.domain.carrier, F₁ p = F₂ p := by
  let := E.domain.top
  obtain ⟨z₀, hz₀⟩ := (isConnected_permutedExtendedTube n).nonempty
  let z₀' : permutedExtendedTube n := ⟨z₀, hz₀⟩
  let p₀ : E.domain.carrier := E.embed z₀'
  obtain ⟨e, hp₀_src, he_eq⟩ := E.domain.isLocalHomeomorph p₀
  have h_proj_eq : ∀ q, E.domain.proj q = e q := fun q => congrFun he_eq q
  have h_pre_open : IsOpen (E.embed ⁻¹' e.source) :=
    e.open_source.preimage E.continuous_embed
  obtain ⟨V₀, hV₀_open, h_pre_eq⟩ := isOpen_induced_iff.mp h_pre_open
  let V : Set (Cfg n) := V₀ ∩ permutedExtendedTube n ∩ e.target
  have hV_open : IsOpen V := (hV₀_open.inter (isOpen_permutedExtendedTube n)).inter e.open_target
  have hz₀V : z₀ ∈ V := by
    refine ⟨⟨?_, hz₀⟩, ?_⟩
    · have hz₀_pre : z₀' ∈ E.embed ⁻¹' e.source := hp₀_src
      rwa [← h_pre_eq] at hz₀_pre
    · have hp₀_proj : e p₀ = z₀ := by
        rw [← h_proj_eq p₀]
        exact E.proj_embed z₀'
      rw [← hp₀_proj]
      exact e.map_source hp₀_src
  let W : Set E.domain.carrier := e.source ∩ e ⁻¹' V
  have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hV_open
  have hp₀W : p₀ ∈ W := by
    refine ⟨hp₀_src, ?_⟩
    have hp₀_proj : e p₀ = z₀ := by
      rw [← h_proj_eq p₀]
      exact E.proj_embed z₀'
    simpa [hp₀_proj] using hz₀V
  refine riemannDomain_identity_of_open E.domain h₁ h₂ hW_open ⟨p₀, hp₀W⟩ ?_
  intro q hqW
  have hq_src : q ∈ e.source := hqW.1
  have hq_V : e q ∈ V := hqW.2
  have hq_pet : e q ∈ permutedExtendedTube n := hq_V.1.2
  let w : permutedExtendedTube n := ⟨e q, hq_pet⟩
  have hw_src : E.embed w ∈ e.source := by
    have hw_V0 : w.1 ∈ V₀ := hq_V.1.1
    change w ∈ E.embed ⁻¹' e.source
    rw [← h_pre_eq]
    exact hw_V0
  have he_w : e (E.embed w) = e q := by
    rw [← h_proj_eq (E.embed w)]
    exact E.proj_embed w
  have hq_eq : q = E.embed w := by
    calc q = e.symm (e q) := (e.left_inv hq_src).symm
      _ = e.symm (e (E.embed w)) := by rw [he_w]
      _ = E.embed w := e.left_inv hw_src
  rw [hq_eq]
  exact h_eq w

lemma riemannDomainMorphism_eq_of_point {n : ℕ} {E₁ E₂ : RiemannDomainCfg n}
    (φ ψ : RiemannDomainMorphism E₁ E₂)
    (h_pt : ∃ p₀ : E₁.carrier, φ.toFun p₀ = ψ.toFun p₀) :
    ∀ p : E₁.carrier, φ.toFun p = ψ.toFun p := by
  let := E₁.top
  let := E₁.conn
  let := E₂.top
  let := E₂.t2
  let K : Set E₁.carrier := { p | φ.toFun p = ψ.toFun p }
  have hK_closed : IsClosed K := isClosed_eq φ.continuous_toFun ψ.continuous_toFun
  have hK_open : IsOpen K := by
    rw [isOpen_iff_forall_mem_open]
    intro p hpK
    obtain ⟨e, hpe, he_eq⟩ := E₂.isLocalHomeomorph (φ.toFun p)
    have h_proj_eq : ∀ q, E₂.proj q = e q := fun q => congrFun he_eq q
    let U : Set E₁.carrier := φ.toFun ⁻¹' e.source ∩ ψ.toFun ⁻¹' e.source
    have hU_open : IsOpen U :=
      (e.open_source.preimage φ.continuous_toFun).inter
        (e.open_source.preimage ψ.continuous_toFun)
    have hpU : p ∈ U := ⟨hpe, by change ψ.toFun p ∈ e.source; rw [← hpK]; exact hpe⟩
    refine ⟨U, fun x hxU => ?_, hU_open, hpU⟩
    have he_eq_x : e (φ.toFun x) = e (ψ.toFun x) := by
      rw [← h_proj_eq (φ.toFun x), ← h_proj_eq (ψ.toFun x), φ.proj_comp x, ψ.proj_comp x]
    calc φ.toFun x = e.symm (e (φ.toFun x)) := (e.left_inv hxU.1).symm
      _ = e.symm (e (ψ.toFun x)) := by rw [he_eq_x]
      _ = ψ.toFun x := e.left_inv hxU.2
  have hK_univ : K = Set.univ := IsClopen.eq_univ ⟨hK_closed, hK_open⟩ h_pt
  intro p
  change p ∈ K
  rw [hK_univ]
  exact Set.mem_univ p

def IsSimultaneousAnalyticGerm {n : ℕ} (z : Cfg n)
    (γ : HolD n → Filter.Germ (𝓝 z) ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ G : HolD n → (Cfg n → ℂ),
    ∀ f : HolD n, AnalyticOnNhd ℂ (G f) (Metric.ball z r) ∧
      (G f : Filter.Germ (𝓝 z) ℂ) = γ f

structure SheafD (n : ℕ) where
  pt : Cfg n
  germ : HolD n → Filter.Germ (𝓝 pt) ℂ
  analytic : IsSimultaneousAnalyticGerm pt germ

instance instInhabitedSheafD (n : ℕ) : Inhabited (SheafD n) where
  default :=
    ⟨0, fun _ => ((fun _ : Cfg n => (0 : ℂ)) : Filter.Germ (𝓝 (0 : Cfg n)) ℂ),
      1, zero_lt_one, fun _ _ => 0, fun _ => ⟨analyticOnNhd_const, rfl⟩⟩

lemma sheafD_ext {n : ℕ} {p q : SheafD n} (hpt : p.pt = q.pt)
    (hgerm : ∀ f : HolD n, HEq (p.germ f) (q.germ f)) : p = q := by
  cases p with
  | mk pt₁ g₁ a₁ =>
    cases q with
    | mk pt₂ g₂ a₂ =>
      simp only at hpt
      subst hpt
      congr
      funext f
      exact eq_of_heq (hgerm f)

lemma germ_heq_of_eq {n : ℕ} {a b : Cfg n} (hab : a = b) {F G : Cfg n → ℂ}
    (hFG : F =ᶠ[𝓝 a] G) :
    HEq (F : Filter.Germ (𝓝 a) ℂ) (G : Filter.Germ (𝓝 b) ℂ) := by
  subst hab
  exact heq_of_eq (Filter.Germ.coe_eq.mpr hFG)

def sheafBasicOpen {n : ℕ} (z : Cfg n) (r : ℝ) (G : HolD n → (Cfg n → ℂ)) :
    Set (SheafD n) :=
  { p | p.pt ∈ Metric.ball z r ∧ ∀ f : HolD n, p.germ f = (G f : Filter.Germ (𝓝 p.pt) ℂ) }

def sheafBasis (n : ℕ) : Set (Set (SheafD n)) :=
  { U | ∃ (z : Cfg n) (r : ℝ) (G : HolD n → (Cfg n → ℂ)),
      0 < r ∧ (∀ f : HolD n, AnalyticOnNhd ℂ (G f) (Metric.ball z r)) ∧
      U = sheafBasicOpen z r G }

instance instTopologicalSpaceSheafD (n : ℕ) : TopologicalSpace (SheafD n) :=
  TopologicalSpace.generateFrom (sheafBasis n)

lemma isTopologicalBasis_sheafBasis (n : ℕ) :
    TopologicalSpace.IsTopologicalBasis (sheafBasis n) := by
  refine TopologicalSpace.IsTopologicalBasis.mk ?_ ?_ rfl
  · rintro _ ⟨z₁, r₁, G₁, hr₁, hG₁, rfl⟩ _ ⟨z₂, r₂, G₂, hr₂, hG₂, rfl⟩ p ⟨hp₁, hp₂⟩
    have h_mem : p.pt ∈ Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂ := ⟨hp₁.1, hp₂.1⟩
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (Metric.isOpen_ball.inter Metric.isOpen_ball) p.pt h_mem
    have hG₁_δ : ∀ f : HolD n, AnalyticOnNhd ℂ (G₁ f) (Metric.ball p.pt δ) :=
      fun f => (hG₁ f).mono (hδ_sub.trans Set.inter_subset_left)
    have hG₂_δ : ∀ f : HolD n, AnalyticOnNhd ℂ (G₂ f) (Metric.ball p.pt δ) :=
      fun f => (hG₂ f).mono (hδ_sub.trans Set.inter_subset_right)
    refine ⟨sheafBasicOpen p.pt δ G₁, ⟨p.pt, δ, G₁, hδ, hG₁_δ, rfl⟩,
      ⟨Metric.mem_ball_self hδ, hp₁.2⟩, ?_⟩
    intro q hq
    have hq_inter : q.pt ∈ Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂ := hδ_sub hq.1
    refine ⟨⟨hq_inter.1, hq.2⟩, ⟨hq_inter.2, fun f => ?_⟩⟩
    have h_ev_p : G₁ f =ᶠ[𝓝 p.pt] G₂ f := by
      rw [← Filter.Germ.coe_eq]
      exact (hp₁.2 f).symm.trans (hp₂.2 f)
    have h_eq_ball : Set.EqOn (G₁ f) (G₂ f) (Metric.ball p.pt δ) :=
      (hG₁_δ f).eqOn_of_preconnected_of_eventuallyEq (hG₂_δ f)
        (convex_ball p.pt δ).isPreconnected (Metric.mem_ball_self hδ) h_ev_p
    have h_ev_q : G₁ f =ᶠ[𝓝 q.pt] G₂ f :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq.1) h_eq_ball
    rw [hq.2 f, Filter.Germ.coe_eq]
    exact h_ev_q
  · rw [Set.sUnion_eq_univ_iff]
    intro p
    obtain ⟨r, hr, G, hG⟩ := p.analytic
    refine ⟨sheafBasicOpen p.pt r G, ⟨p.pt, r, G, hr, fun f => (hG f).1, rfl⟩,
      Metric.mem_ball_self hr, fun f => (hG f).2.symm⟩

lemma isOpen_sheafBasicOpen {n : ℕ} (z : Cfg n) {r : ℝ} (hr : 0 < r)
    {G : HolD n → (Cfg n → ℂ)} (hG : ∀ f : HolD n, AnalyticOnNhd ℂ (G f) (Metric.ball z r)) :
    IsOpen (sheafBasicOpen z r G) :=
  (isTopologicalBasis_sheafBasis n).isOpen ⟨z, r, G, hr, hG, rfl⟩

lemma continuous_sheafD_pt (n : ℕ) : Continuous (SheafD.pt : SheafD n → Cfg n) := by
  rw [continuous_def]
  intro V hV
  rw [(isTopologicalBasis_sheafBasis n).isOpen_iff]
  intro p hpV
  obtain ⟨r, hr, G, hG⟩ := p.analytic
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hV p.pt hpV
  let ε : ℝ := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hG_ε : ∀ f : HolD n, AnalyticOnNhd ℂ (G f) (Metric.ball p.pt ε) :=
    fun f => (hG f).1.mono (Metric.ball_subset_ball (min_le_left _ _))
  refine ⟨sheafBasicOpen p.pt ε G, ⟨p.pt, ε, G, hε, hG_ε, rfl⟩,
    ⟨Metric.mem_ball_self hε, fun f => (hG f).2.symm⟩, fun q hq => ?_⟩
  exact hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hq.1)

instance instT2SpaceSheafD (n : ℕ) : T2Space (SheafD n) where
  t2 p q hpq := by
    by_cases hpt : p.pt = q.pt
    · cases p with
      | mk z germ₁ an₁ =>
        cases q with
        | mk z₂ germ₂ an₂ =>
          simp only at hpt
          subst hpt
          have hne : ∃ f : HolD n, germ₁ f ≠ germ₂ f := by
            by_contra h_all
            push Not at h_all
            exact hpq (sheafD_ext rfl fun f => heq_of_eq (h_all f))
          obtain ⟨f, hf⟩ := hne
          obtain ⟨r₁, hr₁, G₁, hG₁⟩ := an₁
          obtain ⟨r₂, hr₂, G₂, hG₂⟩ := an₂
          let r : ℝ := min r₁ r₂
          have hr : 0 < r := lt_min hr₁ hr₂
          have hG₁_r : ∀ g : HolD n, AnalyticOnNhd ℂ (G₁ g) (Metric.ball z r) :=
            fun g => (hG₁ g).1.mono (Metric.ball_subset_ball (min_le_left _ _))
          have hG₂_r : ∀ g : HolD n, AnalyticOnNhd ℂ (G₂ g) (Metric.ball z r) :=
            fun g => (hG₂ g).1.mono (Metric.ball_subset_ball (min_le_right _ _))
          let U₁ : Set (SheafD n) := sheafBasicOpen z r G₁
          let U₂ : Set (SheafD n) := sheafBasicOpen z r G₂
          refine ⟨U₁, U₂, isOpen_sheafBasicOpen z hr hG₁_r, isOpen_sheafBasicOpen z hr hG₂_r,
            ⟨Metric.mem_ball_self hr, fun g => (hG₁ g).2.symm⟩,
            ⟨Metric.mem_ball_self hr, fun g => (hG₂ g).2.symm⟩,
            Set.disjoint_left.mpr fun w hw₁ hw₂ => ?_⟩
          have h_ev_w : G₁ f =ᶠ[𝓝 w.pt] G₂ f := by
            rw [← Filter.Germ.coe_eq]
            exact (hw₁.2 f).symm.trans (hw₂.2 f)
          have h_eq_ball : Set.EqOn (G₁ f) (G₂ f) (Metric.ball z r) :=
            (hG₁_r f).eqOn_of_preconnected_of_eventuallyEq (hG₂_r f)
              (convex_ball z r).isPreconnected hw₁.1 h_ev_w
          have h_ev_z : G₁ f =ᶠ[𝓝 z] G₂ f :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
              h_eq_ball
          have h_germ_eq : (G₁ f : Filter.Germ (𝓝 z) ℂ) = (G₂ f : Filter.Germ (𝓝 z) ℂ) :=
            Filter.Germ.coe_eq.mpr h_ev_z
          apply hf
          rw [← (hG₁ f).2, h_germ_eq, (hG₂ f).2]
    · obtain ⟨V₁, V₂, hV₁, hV₂, hpV₁, hqV₂, hdisj⟩ := t2_separation hpt
      exact ⟨SheafD.pt ⁻¹' V₁, SheafD.pt ⁻¹' V₂,
        hV₁.preimage (continuous_sheafD_pt n), hV₂.preimage (continuous_sheafD_pt n),
        hpV₁, hqV₂, hdisj.preimage SheafD.pt⟩

open Classical in
def sheafChartInv {n : ℕ} (z : Cfg n) {r : ℝ}
    {G : HolD n → (Cfg n → ℂ)} (hG : ∀ f : HolD n, AnalyticOnNhd ℂ (G f) (Metric.ball z r))
    (w : Cfg n) : SheafD n :=
  if hw : w ∈ Metric.ball z r then
    ⟨w, fun f => (G f : Filter.Germ (𝓝 w) ℂ), by
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw
      exact ⟨δ, hδ, G, fun f => ⟨(hG f).mono hδ_sub, rfl⟩⟩⟩
  else default

open Classical in
def sheafChart {n : ℕ} (z : Cfg n) {r : ℝ} (hr : 0 < r)
    {G : HolD n → (Cfg n → ℂ)} (hG : ∀ f : HolD n, AnalyticOnNhd ℂ (G f) (Metric.ball z r)) :
    OpenPartialHomeomorph (SheafD n) (Cfg n) where
  toFun := SheafD.pt
  invFun := sheafChartInv z hG
  source := sheafBasicOpen z r G
  target := Metric.ball z r
  map_source' _ hp := hp.1
  map_target' w hw := by
    rw [sheafChartInv, dite_eq_left hw]
    exact ⟨hw, fun _ => rfl⟩
  left_inv' p hp := by
    rw [sheafChartInv, dite_eq_left hp.1]
    exact sheafD_ext rfl fun f => heq_of_eq (hp.2 f).symm
  right_inv' w hw := by
    rw [sheafChartInv, dite_eq_left hw]
  open_source := isOpen_sheafBasicOpen z hr hG
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (continuous_sheafD_pt n).continuousOn
  continuousOn_invFun := by
    intro w hw
    rw [ContinuousWithinAt, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨U, ⟨z', r', G', hr', hG', rfl⟩, hwU, hU_sub⟩ :=
      (isTopologicalBasis_sheafBasis n).mem_nhds_iff.mp hs
    change sheafChartInv z hG w ∈ sheafBasicOpen z' r' G' at hwU
    rw [sheafChartInv, dite_eq_left hw] at hwU
    have hw_inter : w ∈ Metric.ball z r ∩ Metric.ball z' r' := ⟨hw, hwU.1⟩
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (Metric.isOpen_ball.inter Metric.isOpen_ball) w hw_inter
    refine Filter.Eventually.mono (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ))) ?_
    intro y hy
    apply hU_sub
    have hy_ball : y ∈ Metric.ball z r := (hδ_sub hy).1
    have hy_ball' : y ∈ Metric.ball z' r' := (hδ_sub hy).2
    change sheafChartInv z hG y ∈ sheafBasicOpen z' r' G'
    rw [sheafChartInv, dite_eq_left hy_ball]
    refine ⟨hy_ball', fun f => ?_⟩
    have h_ev_w : G f =ᶠ[𝓝 w] G' f := by
      rw [← Filter.Germ.coe_eq]
      exact hwU.2 f
    have h_eq_δ : Set.EqOn (G f) (G' f) (Metric.ball w δ) :=
      ((hG f).mono (hδ_sub.trans Set.inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
        ((hG' f).mono (hδ_sub.trans Set.inter_subset_right))
        (convex_ball w δ).isPreconnected (Metric.mem_ball_self hδ) h_ev_w
    rw [Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) h_eq_δ

lemma isLocalHomeomorph_sheafD_pt (n : ℕ) :
    IsLocalHomeomorph (SheafD.pt : SheafD n → Cfg n) := by
  intro p
  obtain ⟨r, hr, G, hG⟩ := p.analytic
  exact ⟨sheafChart p.pt hr fun f => (hG f).1,
    ⟨Metric.mem_ball_self hr, fun f => (hG f).2.symm⟩, rfl⟩

lemma isOpen_connectedComponent_sheafD {n : ℕ} (x : SheafD n) :
    IsOpen (connectedComponent x) := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨r, hr, G, hG⟩ := p.analytic
  let e := sheafChart p.pt hr fun f => (hG f).1
  have hp_src : p ∈ e.source := ⟨Metric.mem_ball_self hr, fun f => (hG f).2.symm⟩
  have h_pre : IsPreconnected (e.symm '' e.target) :=
    (convex_ball p.pt r).isPreconnected.image e.symm e.continuousOn_symm
  have h_img_sub : e.symm '' e.target ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target hw
  have h_src_eq : e.symm '' e.target = e.source := by
    refine Set.Subset.antisymm h_img_sub fun q hq => ?_
    exact ⟨e q, e.map_source hq, e.left_inv hq⟩
  have h_src_pre : IsPreconnected e.source := by
    rwa [← h_src_eq]
  have h_sub : e.source ⊆ connectedComponent x := by
    have h1 : e.source ⊆ connectedComponent p := h_src_pre.subset_connectedComponent hp_src
    have h2 : connectedComponent p = connectedComponent x := (connectedComponent_eq hp).symm
    rwa [h2] at h1
  exact ⟨e.source, h_sub, e.open_source, hp_src⟩

def embedSheaf {n : ℕ} (z : permutedExtendedTube n) : SheafD n :=
  ⟨z.1, fun f => (f.1 : Filter.Germ (𝓝 z.1) ℂ), by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_permutedExtendedTube n) z.1 z.2
    exact ⟨r, hr, fun f => f.1, fun f =>
      ⟨(analyticOnNhd_of_differentiableOn_cfg (isOpen_permutedExtendedTube n) f.2).mono hr_sub,
        rfl⟩⟩⟩

lemma continuous_embedSheaf (n : ℕ) :
    Continuous (embedSheaf : permutedExtendedTube n → SheafD n) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_permutedExtendedTube n) z.1 z.2
  have hG : ∀ f : HolD n, AnalyticOnNhd ℂ f.1 (Metric.ball z.1 r) := fun f =>
    (analyticOnNhd_of_differentiableOn_cfg (isOpen_permutedExtendedTube n) f.2).mono hr_sub
  let e := sheafChart z.1 hr hG
  have h_ball_nhds : Subtype.val ⁻¹' Metric.ball z.1 r ∈ 𝓝 z :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have h_ev : embedSheaf =ᶠ[𝓝 z] fun w : permutedExtendedTube n => e.symm w.1 := by
    filter_upwards [h_ball_nhds] with w hw
    have hw_ball : w.1 ∈ Metric.ball z.1 r := hw
    change embedSheaf w = sheafChartInv z.1 hG w.1
    rw [sheafChartInv, dite_eq_left hw_ball]
    rfl
  have h_cont : ContinuousAt (fun w : permutedExtendedTube n => e.symm w.1) z := by
    have h_symm : ContinuousAt e.symm z.1 :=
      e.continuousOn_symm.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    exact h_symm.comp continuous_subtype_val.continuousAt
  exact h_cont.congr h_ev.symm

def sheafBasePt (n : ℕ) : permutedExtendedTube n :=
  let hne := (isConnected_permutedExtendedTube n).nonempty
  ⟨hne.choose, hne.choose_spec⟩

lemma embedSheaf_mem_connectedComponent {n : ℕ} (z : permutedExtendedTube n) :
    embedSheaf z ∈ connectedComponent (embedSheaf (sheafBasePt n)) := by
  have : ConnectedSpace (permutedExtendedTube n) :=
    Subtype.connectedSpace (isConnected_permutedExtendedTube n)
  exact (isConnected_univ.image (embedSheaf (n := n))
    (continuous_embedSheaf n).continuousOn).isPreconnected.subset_connectedComponent
    ⟨sheafBasePt n, Set.mem_univ _, rfl⟩ ⟨z, Set.mem_univ _, rfl⟩

def sheafEnvelopeDomain (n : ℕ) : RiemannDomainCfg n where
  carrier := connectedComponent (embedSheaf (sheafBasePt n))
  top := inferInstance
  t2 := inferInstance
  conn := Subtype.connectedSpace isConnected_connectedComponent
  proj p := p.1.pt
  isLocalHomeomorph :=
    (isLocalHomeomorph_sheafD_pt n).comp
      (isOpen_connectedComponent_sheafD _).isOpenEmbedding_subtypeVal.isLocalHomeomorph

def sheafEnvelope (n : ℕ) : RiemannHolomorphicExtension (permutedExtendedTube n) where
  domain := sheafEnvelopeDomain n
  embed z := ⟨embedSheaf z, embedSheaf_mem_connectedComponent z⟩
  continuous_embed := (continuous_embedSheaf n).subtype_mk _
  proj_embed _ := rfl
  extends_all f hf := by
    refine ⟨fun p => (p.1.germ ⟨f, hf⟩).value, ?_, fun z => rfl⟩
    let := (sheafEnvelopeDomain n).top
    intro p
    obtain ⟨r, hr, G, hG⟩ := p.1.analytic
    let U : Set (sheafEnvelopeDomain n).carrier := Subtype.val ⁻¹' sheafBasicOpen p.1.pt r G
    have hU_open : IsOpen U := (isOpen_sheafBasicOpen p.1.pt hr fun g => (hG g).1).preimage
      continuous_subtype_val
    have hpU : p ∈ U := ⟨Metric.mem_ball_self hr, fun g => (hG g).2.symm⟩
    have hg_an : AnalyticAt ℂ (G ⟨f, hf⟩) ((sheafEnvelopeDomain n).proj p) :=
      (hG ⟨f, hf⟩).1 p.1.pt (Metric.mem_ball_self hr)
    refine ⟨U, hU_open, hpU, G ⟨f, hf⟩, hg_an, fun q hq => ?_⟩
    change (q.1.germ ⟨f, hf⟩).value = G ⟨f, hf⟩ q.1.pt
    rw [hq.2 ⟨f, hf⟩]
    rfl

def extChoice {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (f : HolD n) : E.domain.carrier → ℂ :=
  Classical.choose (E.extends_all f.1 f.2)

lemma extChoice_hol {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (f : HolD n) : IsHolomorphicOnRiemannDomain E.domain (extChoice E f) :=
  (Classical.choose_spec (E.extends_all f.1 f.2)).1

lemma extChoice_embed {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (f : HolD n) (z : permutedExtendedTube n) : extChoice E f (E.embed z) = f.1 z.1 :=
  (Classical.choose_spec (E.extends_all f.1 f.2)).2 z

lemma extChoice_comp_symm_analyticOnNhd {n : ℕ}
    (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (e : @OpenPartialHomeomorph E.domain.carrier (Cfg n) E.domain.top _)
    (he : E.domain.proj = ↑e)
    {z : Cfg n} {r : ℝ} (h_sub : Metric.ball z r ⊆ e.target) (f : HolD n) :
    AnalyticOnNhd ℂ (fun w => extChoice E f (e.invFun w)) (Metric.ball z r) := by
  let := E.domain.top
  intro w hw
  have hw_tgt : w ∈ e.target := h_sub hw
  let q : E.domain.carrier := e.invFun w
  have hq_src : q ∈ e.source := e.map_target hw_tgt
  have hq_proj : E.domain.proj q = w := by
    rw [congrFun he q]
    exact e.right_inv hw_tgt
  obtain ⟨U, hU_open, hqU, g, hg_an, hU_eq⟩ := extChoice_hol E f q
  have hg_an_w : AnalyticAt ℂ g w := by rwa [← hq_proj]
  have h_ev : (fun y => extChoice E f (e.invFun y)) =ᶠ[𝓝 w] g := by
    have h_pre : e.target ∩ e.invFun ⁻¹' (U ∩ e.source) ∈ 𝓝 w := by
      have h_open : IsOpen (e.target ∩ e.invFun ⁻¹' (U ∩ e.source)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hU_open.inter e.open_source)
      exact h_open.mem_nhds ⟨hw_tgt, hqU, hq_src⟩
    filter_upwards [h_pre] with y ⟨hy_tgt, hyU, _⟩
    have hy_eq : extChoice E f (e.invFun y) = g (E.domain.proj (e.invFun y)) := hU_eq hyU
    have hy_proj : E.domain.proj (e.invFun y) = y := by
      rw [congrFun he (e.invFun y)]
      exact e.right_inv hy_tgt
    rw [hy_eq, hy_proj]
  exact hg_an_w.congr h_ev.symm

def chartAtPt {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (p : E.domain.carrier) : @OpenPartialHomeomorph E.domain.carrier (Cfg n) E.domain.top _ :=
  Classical.choose (E.domain.isLocalHomeomorph p)

lemma chartAtPt_mem {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (p : E.domain.carrier) : p ∈ (chartAtPt E p).source :=
  (Classical.choose_spec (E.domain.isLocalHomeomorph p)).1

lemma chartAtPt_eq {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (p : E.domain.carrier) : E.domain.proj = ↑(chartAtPt E p) :=
  (Classical.choose_spec (E.domain.isLocalHomeomorph p)).2

def mapToSheaf {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (p : E.domain.carrier) : SheafD n :=
  letI := E.domain.top
  let e := chartAtPt E p
  have hp_src : p ∈ e.source := chartAtPt_mem E p
  have he_eq : E.domain.proj = ↑e := chartAtPt_eq E p
  ⟨E.domain.proj p,
    fun f => ((fun w => extChoice E f (e.invFun w)) : Filter.Germ (𝓝 (E.domain.proj p)) ℂ), by
      have hp_tgt : E.domain.proj p ∈ e.target := by
        rw [congrFun he_eq p]
        exact e.map_source hp_src
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (E.domain.proj p) hp_tgt
      exact ⟨r, hr, fun f w => extChoice E f (e.invFun w), fun f =>
        ⟨extChoice_comp_symm_analyticOnNhd E e he_eq hr_sub f, rfl⟩⟩⟩

lemma chart_symm_eventuallyEq {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (e₁ e₂ : @OpenPartialHomeomorph E.domain.carrier (Cfg n) E.domain.top _)
    (he₁ : E.domain.proj = ↑e₁) (he₂ : E.domain.proj = ↑e₂)
    {q : E.domain.carrier} (hq₁ : q ∈ e₁.source) (hq₂ : q ∈ e₂.source) :
    e₁.invFun =ᶠ[𝓝 (E.domain.proj q)] e₂.invFun := by
  let := E.domain.top
  let W : Set E.domain.carrier := e₁.source ∩ e₂.source
  have hW_open : IsOpen W := e₁.open_source.inter e₂.open_source
  have himg_open : IsOpen (e₁ '' W) :=
    e₁.isOpen_image_of_subset_source hW_open Set.inter_subset_left
  have hq_img : E.domain.proj q ∈ e₁ '' W := by
    rw [congrFun he₁ q]
    exact ⟨q, ⟨hq₁, hq₂⟩, rfl⟩
  refine Filter.eventually_of_mem (himg_open.mem_nhds hq_img) ?_
  rintro y ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
  have h_e1_symm : e₁.invFun (e₁ x) = x := e₁.left_inv hx₁
  have h_e2_eq : e₂ x = e₁ x := by rw [← congrFun he₂ x, congrFun he₁ x]
  calc e₁.invFun (e₁ x) = x := h_e1_symm
    _ = e₂.invFun (e₂ x) := (e₂.left_inv hx₂).symm
    _ = e₂.invFun (e₁ x) := by rw [h_e2_eq]

lemma continuous_mapToSheaf {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n)) :
    @Continuous E.domain.carrier (SheafD n) E.domain.top _ (mapToSheaf E) := by
  let := E.domain.top
  rw [continuous_iff_continuousAt]
  intro p
  let e := chartAtPt E p
  have hp_src : p ∈ e.source := chartAtPt_mem E p
  have he_eq : E.domain.proj = ↑e := chartAtPt_eq E p
  have hp_tgt : e p ∈ e.target := e.map_source hp_src
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e p) hp_tgt
  let G : HolD n → (Cfg n → ℂ) := fun f w => extChoice E f (e.invFun w)
  have hG : ∀ f, AnalyticOnNhd ℂ (G f) (Metric.ball (e p) r) :=
    fun f => extChoice_comp_symm_analyticOnNhd E e he_eq hr_sub f
  let e_s := sheafChart (e p) hr hG
  let U : Set E.domain.carrier := e.source ∩ e ⁻¹' Metric.ball (e p) r
  have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hpU : p ∈ U := ⟨hp_src, (Metric.mem_ball_self hr : e p ∈ Metric.ball (e p) r)⟩
  have h_ev : mapToSheaf E =ᶠ[𝓝 p] fun q => e_s.symm (e q) := by
    filter_upwards [hU_open.mem_nhds hpU] with q ⟨hq_src, hq_ball⟩
    have h_symm_eq : (chartAtPt E q).invFun =ᶠ[𝓝 (E.domain.proj q)] e.invFun :=
      chart_symm_eventuallyEq E (chartAtPt E q) e (chartAtPt_eq E q) he_eq
        (chartAtPt_mem E q) hq_src
    have h_proj_q : E.domain.proj q = e q := congrFun he_eq q
    have h_eq_germ : ∀ f : HolD n,
        HEq ((mapToSheaf E q).germ f) (G f : Filter.Germ (𝓝 (e q)) ℂ) := by
      intro f
      refine germ_heq_of_eq h_proj_q (h_symm_eq.mono fun w hw => ?_)
      change extChoice E f ((chartAtPt E q).invFun w) = extChoice E f (e.invFun w)
      rw [hw]
    have hq_ball' : e q ∈ Metric.ball (e p) r := hq_ball
    have h_rhs : e_s.symm (e q) =
        ⟨e q, fun f => (G f : Filter.Germ (𝓝 (e q)) ℂ),
          let ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (e q) hq_ball'
          ⟨δ, hδ, G, fun f => ⟨(hG f).mono hδ_sub, rfl⟩⟩⟩ := by
      change sheafChartInv (e p) hG (e q) = _
      rw [sheafChartInv, dite_eq_left hq_ball']
    rw [h_rhs]
    exact sheafD_ext h_proj_q h_eq_germ
  have h_cont : ContinuousAt (fun q => e_s.symm (e q)) p := by
    have he_cont : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hp_src)
    have hes_cont : ContinuousAt e_s.symm (e p) :=
      e_s.continuousOn_symm.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    exact hes_cont.comp he_cont
  exact h_cont.congr h_ev.symm

lemma mapToSheaf_embed {n : ℕ} (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (z : permutedExtendedTube n) :
    mapToSheaf E (E.embed z) = embedSheaf z := by
  let := E.domain.top
  let p := E.embed z
  let e := chartAtPt E p
  have hp_src : p ∈ e.source := chartAtPt_mem E p
  have he_eq : E.domain.proj = ↑e := chartAtPt_eq E p
  have h_pre_open : IsOpen (E.embed ⁻¹' e.source) :=
    e.open_source.preimage E.continuous_embed
  obtain ⟨V₀, hV₀_open, h_pre_eq⟩ := isOpen_induced_iff.mp h_pre_open
  have hz_V₀ : z.1 ∈ V₀ := by
    have hz_pre : z ∈ E.embed ⁻¹' e.source := hp_src
    rwa [← h_pre_eq] at hz_pre
  let V : Set (Cfg n) := V₀ ∩ permutedExtendedTube n
  have hV_open : IsOpen V := hV₀_open.inter (isOpen_permutedExtendedTube n)
  have hz_V : z.1 ∈ V := ⟨hz_V₀, z.2⟩
  have h_germ : ∀ f : HolD n,
      (fun w => extChoice E f (e.invFun w)) =ᶠ[𝓝 z.1] f.1 := by
    intro f
    refine Filter.eventually_of_mem (hV_open.mem_nhds hz_V) ?_
    intro w ⟨hw_V0, hw_pet⟩
    let w' : permutedExtendedTube n := ⟨w, hw_pet⟩
    have hw_src : E.embed w' ∈ e.source := by
      change w' ∈ E.embed ⁻¹' e.source
      rw [← h_pre_eq]
      exact hw_V0
    have he_w : e (E.embed w') = w := by
      rw [← congrFun he_eq (E.embed w')]
      exact E.proj_embed w'
    have h_symm_w : e.invFun w = E.embed w' := by
      calc e.invFun w = e.invFun (e (E.embed w')) := by rw [he_w]
        _ = E.embed w' := e.left_inv hw_src
    dsimp only
    rw [h_symm_w]
    exact extChoice_embed E f w'
  have h_proj_z : E.domain.proj p = z.1 := E.proj_embed z
  refine sheafD_ext h_proj_z fun f => ?_
  exact germ_heq_of_eq h_proj_z (by rw [h_proj_z]; exact h_germ f)

lemma sheafEnvelope_isUniversal (n : ℕ) :
    IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) (sheafEnvelope n) := by
  intro E
  let := E.domain.top
  let := E.domain.conn
  have h_mem : ∀ p : E.domain.carrier,
      mapToSheaf E p ∈ connectedComponent (embedSheaf (sheafBasePt n)) := by
    intro p
    have h_img : IsPreconnected (mapToSheaf E '' Set.univ) :=
      isPreconnected_univ.image (mapToSheaf E) (continuous_mapToSheaf E).continuousOn
    have h_base : embedSheaf (sheafBasePt n) ∈ mapToSheaf E '' Set.univ :=
      ⟨E.embed (sheafBasePt n), Set.mem_univ _, mapToSheaf_embed E (sheafBasePt n)⟩
    exact h_img.subset_connectedComponent h_base ⟨p, Set.mem_univ _, rfl⟩
  let φ : RiemannDomainMorphism E.domain (sheafEnvelope n).domain :=
    { toFun := fun p => ⟨mapToSheaf E p, h_mem p⟩
      continuous_toFun := (continuous_mapToSheaf E).subtype_mk _
      proj_comp := fun _ => rfl }
  refine ⟨φ, fun z => ?_, fun ψ hψ p => ?_⟩
  · exact Subtype.ext (mapToSheaf_embed E z)
  · refine riemannDomainMorphism_eq_of_point ψ φ ?_ p
    refine ⟨E.embed (sheafBasePt n), ?_⟩
    rw [hψ (sheafBasePt n)]
    exact Subtype.ext (mapToSheaf_embed E (sheafBasePt n)).symm

lemma exists_sheafTwist {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (T Tinv : Cfg n → Cfg n)
    (hT_an : ∀ z, AnalyticAt ℂ T z) (hTinv_an : ∀ z, AnalyticAt ℂ Tinv z)
    (hT_left : ∀ z, Tinv (T z) = z) (hT_right : ∀ z, T (Tinv z) = z)
    (hT_mem : ∀ {z}, z ∈ permutedExtendedTube n → T z ∈ permutedExtendedTube n)
    (hTinv_mem : ∀ {z}, z ∈ permutedExtendedTube n → Tinv z ∈ permutedExtendedTube n) :
    ∃ ψ : H.domain.carrier → H.domain.carrier,
      @Continuous _ _ H.domain.top H.domain.top ψ ∧
      (∀ p : H.domain.carrier, H.domain.proj (ψ p) = T (H.domain.proj p)) ∧
      (∀ z : permutedExtendedTube n, ψ (H.embed z) = H.embed ⟨T z.1, hT_mem z.2⟩) := by
  let := H.domain.top
  let := H.domain.t2
  let := H.domain.conn
  let homeo : Cfg n ≃ₜ Cfg n :=
    { toFun := T
      invFun := Tinv
      left_inv := hT_left
      right_inv := hT_right
      continuous_toFun := continuous_iff_continuousAt.mpr fun z => (hT_an z).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun z => (hTinv_an z).continuousAt }
  let domT : RiemannDomainCfg n :=
    { carrier := H.domain.carrier
      top := H.domain.top
      t2 := H.domain.t2
      conn := H.domain.conn
      proj := fun p => T (H.domain.proj p)
      isLocalHomeomorph := homeo.isOpenEmbedding.isLocalHomeomorph.comp H.domain.isLocalHomeomorph }
  let ET : RiemannHolomorphicExtension (permutedExtendedTube n) :=
    { domain := domT
      embed := fun z => H.embed ⟨Tinv z.1, hTinv_mem z.2⟩
      continuous_embed := H.continuous_embed.comp
        ((homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _)
      proj_embed := fun z => by
        change T (H.domain.proj (H.embed ⟨Tinv z.1, hTinv_mem z.2⟩)) = z.1
        rw [H.proj_embed]
        exact hT_right z.1
      extends_all := fun f hf => by
        let fT : Cfg n → ℂ := fun w => f (T w)
        have hfT : DifferentiableOn ℂ fT (permutedExtendedTube n) :=
          hf.comp (fun z _ => (hT_an z).differentiableAt.differentiableWithinAt)
            fun z hz => hT_mem hz
        obtain ⟨F, hF_hol, hF_eq⟩ := H.extends_all fT hfT
        refine ⟨F, ?_, fun z => ?_⟩
        · intro p
          obtain ⟨U, hU_open, hpU, g, hg_an, hU_eq⟩ := hF_hol p
          have hg_an' : AnalyticAt ℂ (fun w => g (Tinv w)) (domT.proj p) := by
            have h1 : AnalyticAt ℂ g (Tinv (T (H.domain.proj p))) := by
              rw [hT_left]
              exact hg_an
            exact h1.comp (hTinv_an (T (H.domain.proj p)))
          refine ⟨U, hU_open, hpU, fun w => g (Tinv w), hg_an', fun q hq => ?_⟩
          change F q = g (Tinv (T (H.domain.proj q)))
          rw [hT_left]
          exact hU_eq hq
        · rw [hF_eq]
          change f (T (Tinv z.1)) = f z.1
          rw [hT_right] }
  obtain ⟨φ, hφ_embed, _⟩ := hUniv ET
  refine ⟨φ.toFun, φ.continuous_toFun, fun p => φ.proj_comp p, fun z => ?_⟩
  let z' : permutedExtendedTube n := ⟨T z.1, hT_mem z.2⟩
  have h_embed_eq : ET.embed z' = H.embed z := by
    change H.embed ⟨Tinv (T z.1), hTinv_mem (hT_mem z.2)⟩ = H.embed z
    congr 1
    ext1
    exact hT_left z.1
  rw [← h_embed_eq]
  exact hφ_embed z'

def lorentzCfgCLM (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup) : Cfg n →L[ℂ] Cfg n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Λ • z
      map_add' := fun x y => by
        ext i μ
        change Matrix.mulVec Λ.val.val (x i + y i) μ =
          Matrix.mulVec Λ.val.val (x i) μ + Matrix.mulVec Λ.val.val (y i) μ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext i μ
        change Matrix.mulVec Λ.val.val (c • x i) μ = c * Matrix.mulVec Λ.val.val (x i) μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

lemma analyticAt_addConstCfg (n : ℕ) (c : Fin 4 → ℂ) (z : Cfg n) :
    AnalyticAt ℂ (addConstCfg n c) z := by
  have h_eq : addConstCfg n c = fun w => (ContinuousLinearMap.id ℂ (Cfg n)) w + fun _ => c :=
    rfl
  rw [h_eq]
  exact ((ContinuousLinearMap.id ℂ (Cfg n)).analyticAt z).add analyticAt_const

lemma track1B_of_universal (n : ℕ)
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    Target_Track1B_RiemannEnvelopeGlobalProperties n H := by
  let := H.domain.top
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    by_contra hp_not
    dsimp [pairwiseCutDomain] at hp_not
    push Not at hp_not
    obtain ⟨i, j, hij, him, hre⟩ := hp_not
    let c : ℝ := (complexMinkowskiSq (H.domain.proj p i - H.domain.proj p j)).re
    have h_hit : complexMinkowskiSq (H.domain.proj p i - H.domain.proj p j) = (c : ℂ) :=
      Complex.ext rfl (by simpa using him)
    obtain ⟨F, hF_hol, hF_eq⟩ := H.extends_all (pairwiseCutBarrier n i j c)
      (differentiableOn_pairwiseCutBarrier_permutedExtendedTube n hij hre)
    let G : H.domain.carrier → ℂ := fun q => pairwiseCutPoly n i j c (H.domain.proj q) * F q - 1
    have hG_hol : IsHolomorphicOnRiemannDomain H.domain G :=
      isHolomorphicOnRiemannDomain_sub
        (isHolomorphicOnRiemannDomain_mul_proj_analytic
          (fun z => analyticOnNhd_pairwiseCutPoly n i j c z (Set.mem_univ z)) hF_hol)
        (isHolomorphicOnRiemannDomain_const H.domain 1)
    have hG_zero :
        ∀ z : permutedExtendedTube n, G (H.embed z) = (fun _ => (0 : ℂ)) (H.embed z) := by
      intro z
      have hz_cut : z.1 ∈ pairwiseCutDomain n := permutedExtendedTube_subset_pairwiseCutDomain n z.2
      have hne : pairwiseCutPoly n i j c z.1 ≠ 0 :=
        pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij hre hz_cut
      dsimp [G]
      rw [H.proj_embed z, hF_eq z]
      change pairwiseCutPoly n i j c z.1 * (pairwiseCutPoly n i j c z.1)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hne, sub_self]
    have hG_all := riemannDomain_identity_of_embed H hG_hol
      (isHolomorphicOnRiemannDomain_const H.domain 0) hG_zero p
    have h_poly_p : pairwiseCutPoly n i j c (H.domain.proj p) = 0 := sub_eq_zero.mpr h_hit
    dsimp [G] at hG_all
    rw [h_poly_p, zero_mul, zero_sub] at hG_all
    exact one_ne_zero (neg_eq_zero.mp hG_all)
  · intro F₁ F₂ h₁ h₂ h_eq p
    exact riemannDomain_identity_of_embed H h₁ h₂ h_eq p
  · intro Ω hΩ
    let domΩ : RiemannDomainCfg n :=
      { carrier := Ω
        top := inferInstance
        t2 := inferInstance
        conn := Subtype.connectedSpace hΩ.2.1
        proj := Subtype.val
        isLocalHomeomorph := hΩ.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph }
    let EΩ : RiemannHolomorphicExtension (permutedExtendedTube n) :=
      { domain := domΩ
        embed := fun z => ⟨z.1, hΩ.2.2.1 z.2⟩
        continuous_embed := continuous_subtype_val.subtype_mk _
        proj_embed := fun _ => rfl
        extends_all := fun f hf => by
          obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf
          have hF_an : AnalyticOnNhd ℂ F Ω := analyticOnNhd_of_differentiableOn_cfg hΩ.1 hF_diff
          refine ⟨fun p => F p.1, ?_, fun z => hF_eq z.2⟩
          intro p
          exact ⟨Set.univ, isOpen_univ, Set.mem_univ p, F, hF_an p.1 p.2, fun _ _ => rfl⟩ }
    obtain ⟨φ, hφ_embed, _⟩ := hUniv EΩ
    refine ⟨φ.toFun, φ.continuous_toFun, fun z => φ.proj_comp z, fun z hz => ?_⟩
    exact hφ_embed z
  · intro c
    exact exists_sheafTwist H hUniv (addConstCfg n c) (addConstCfg n (-c))
      (analyticAt_addConstCfg n c)
      (analyticAt_addConstCfg n (-c))
      (fun z => by ext i μ; simp [addConstCfg])
      (fun z => by ext i μ; simp [addConstCfg])
      (fun hz => permutedExtendedTube_add_const n c hz)
      (fun hz => permutedExtendedTube_add_const n (-c) hz)
  · intro Λ
    exact exists_sheafTwist H hUniv (fun z => Λ • z) (fun z => Λ⁻¹ • z)
      (fun z => (lorentzCfgCLM n Λ).analyticAt z)
      (fun z => (lorentzCfgCLM n Λ⁻¹).analyticAt z)
      (fun z => inv_smul_smul Λ z)
      (fun z => smul_inv_smul Λ z)
      (fun hz => permutedExtendedTube_lorentz_invariant n Λ hz)
      (fun hz => permutedExtendedTube_lorentz_invariant n Λ⁻¹ hz)
  · intro π
    exact exists_sheafTwist H hUniv (fun z => z ∘ π) (fun z => z ∘ π.symm)
      (fun z => (permCoordCLM π).analyticAt z)
      (fun z => (permCoordCLM π.symm).analyticAt z)
      (fun z => by ext i μ; simp)
      (fun z => by ext i μ; simp)
      (fun hz => permutedExtendedTube_perm_invariant n π hz)
      (fun hz => permutedExtendedTube_perm_invariant n π.symm hz)

lemma forward_tube_add_const_mem {n : ℕ} (c : Fin 4 → ℂ) {z : Cfg n}
    (hz : z ∈ forward_tube_n n) :
    addConstCfg n c z ∈ forward_tube_n n := by
  intro i hi
  have hsub : (fun k => -((addConstCfg n c z i - addConstCfg n c z ⟨i.val + 1, hi⟩) k).im) =
      (fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im) := by
    ext k
    simp only [addConstCfg, Pi.sub_apply, Complex.sub_im, Pi.add_apply, Complex.add_im]
    ring
  change (fun k => -((addConstCfg n c z i - addConstCfg n c z ⟨i.val + 1, hi⟩) k).im) ∈
    forward_light_cone
  rw [hsub]
  exact hz i hi

lemma track1C_of_universal (n : ℕ)
    (H : RiemannHolomorphicExtension (permutedExtendedTube n)) :
    Target_Track1C_WightmanRiemannEnvelopeExtension n H := by
  let := H.domain.top
  intro ι _ _ R W η hη E h_cov hperm
  have h_ex : ∀ α : Fin n → ι, ∃ Fα : H.domain.carrier → ℂ,
      IsHolomorphicOnRiemannDomain H.domain Fα ∧
        ∀ z : permutedExtendedTube n,
          Fα (H.embed z) = wightmanPermutedTubeExt R W η E n α z.1 :=
    fun α => H.extends_all (wightmanPermutedTubeExt R W η E n α)
      (differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  let F : (Fin n → ι) → H.domain.carrier → ℂ := fun α => Classical.choose (h_ex α)
  have hF_hol : ∀ α, IsHolomorphicOnRiemannDomain H.domain (F α) :=
    fun α => (Classical.choose_spec (h_ex α)).1
  have hF_eq : ∀ α (z : permutedExtendedTube n),
      F α (H.embed z) = wightmanPermutedTubeExt R W η E n α z.1 :=
    fun α => (Classical.choose_spec (h_ex α)).2
  refine ⟨F, hF_hol, hF_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro α z hz
    rw [hF_eq α ⟨z, forward_tube_subset_permutedExtendedTube n hz⟩]
    exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz
  · intro α G hG_hol hG_eq p
    exact riemannDomain_identity_of_embed H hG_hol (hF_hol α)
      (fun z => (hG_eq z).trans (hF_eq α z).symm) p
  · intro π σ hσ_cont hσ_proj hσ_embed α p
    let G₁ : H.domain.carrier → ℂ := fun q => F (α ∘ π) (σ q)
    let G₂ : H.domain.carrier → ℂ := fun q => η ^ permInversions π * F α q
    have hG₁ : IsHolomorphicOnRiemannDomain H.domain G₁ :=
      isHolomorphicOnRiemannDomain_comp_of_analytic_proj hσ_cont
        (fun z => (permCoordCLM π).analyticAt z) hσ_proj (hF_hol (α ∘ π))
    have hG₂ : IsHolomorphicOnRiemannDomain H.domain G₂ :=
      isHolomorphicOnRiemannDomain_const_mul (η ^ permInversions π) (hF_hol α)
    refine riemannDomain_identity_of_embed H hG₁ hG₂ (fun z => ?_) p
    dsimp [G₁, G₂]
    rw [hσ_embed z, hF_eq (α ∘ π) ⟨z.1 ∘ π, permutedExtendedTube_perm_invariant n π z.2⟩,
      hF_eq α z]
    exact wightmanPermutedTubeExt_perm R W hη E hperm π α z.2
  · intro c τ hτ_cont hτ_proj hτ_embed α h_tr p
    let G₁ : H.domain.carrier → ℂ := fun q => F α (τ q)
    have hG₁ : IsHolomorphicOnRiemannDomain H.domain G₁ :=
      isHolomorphicOnRiemannDomain_comp_of_analytic_proj (T := addConstCfg n c) hτ_cont
        (analyticAt_addConstCfg n c) hτ_proj (hF_hol α)
    let f₁ : Cfg n → ℂ := fun w => wightmanPermutedTubeExt R W η E n α (addConstCfg n c w)
    let f₂ : Cfg n → ℂ := wightmanPermutedTubeExt R W η E n α
    have hf₁ : DifferentiableOn ℂ f₁ (permutedExtendedTube n) :=
      (differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α).comp
        (differentiable_addConstCfg n c).differentiableOn
        fun _ hw => permutedExtendedTube_add_const n c hw
    have hf₂ : DifferentiableOn ℂ f₂ (permutedExtendedTube n) :=
      differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α
    have h_eq_fwd : Set.EqOn f₁ f₂ (forward_tube_n n) := by
      intro w hw
      have hw_add : addConstCfg n c w ∈ forward_tube_n n := forward_tube_add_const_mem c hw
      dsimp [f₁, f₂]
      rw [wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw_add]
      change E.H n α (fun i => w i + c) = _
      rw [h_tr w hw,
        ← wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw]
    have h_eq_pet : Set.EqOn f₁ f₂ (permutedExtendedTube n) :=
      holomorphicExtension_unique (isOpen_permutedExtendedTube n)
        (isConnected_permutedExtendedTube n).isPreconnected (forward_tube_n_isOpen n)
        (forward_tube_n_nonempty n) (forward_tube_subset_permutedExtendedTube n)
        hf₁ hf₂ h_eq_fwd (fun _ _ => rfl)
    refine riemannDomain_identity_of_embed H hG₁ (hF_hol α) (fun z => ?_) p
    dsimp [G₁]
    rw [hτ_embed z, hF_eq α ⟨fun i => z.1 i + c, permutedExtendedTube_add_const n c z.2⟩,
      hF_eq α z]
    exact h_eq_pet z.2
  · intro g ℓ hℓ_cont hℓ_proj hℓ_embed α p
    let G₁ : H.domain.carrier → ℂ := fun q => F α (ℓ q)
    let G₂ : H.domain.carrier → ℂ :=
      fun q => ∑ β : Fin n → ι, (∏ i : Fin n, R.σ g (α i) (β i)) * F β q
    have hG₁ : IsHolomorphicOnRiemannDomain H.domain G₁ :=
      isHolomorphicOnRiemannDomain_comp_of_analytic_proj hℓ_cont
        (fun z => (lorentzCfgCLM n (spinorPhi g)).analyticAt z) hℓ_proj (hF_hol α)
    have hG₂ : IsHolomorphicOnRiemannDomain H.domain G₂ :=
      isHolomorphicOnRiemannDomain_finset_sum Finset.univ
        (fun β q => (∏ i : Fin n, R.σ g (α i) (β i)) * F β q)
        fun β _ => isHolomorphicOnRiemannDomain_const_mul _ (hF_hol β)
    refine riemannDomain_identity_of_embed H hG₁ hG₂ (fun z => ?_) p
    dsimp [G₁, G₂]
    rw [hℓ_embed z,
      hF_eq α ⟨spinorPhi g • z.1, permutedExtendedTube_lorentz_invariant n (spinorPhi g) z.2⟩]
    simp_rw [hF_eq]
    exact wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm g α z.2

theorem track1_generalNEnvelope : Target_Track1_GeneralNEnvelope := by
  intro n
  refine ⟨sheafEnvelope n, sheafEnvelope_isUniversal n, ?_, ?_⟩
  · exact track1B_of_universal n (sheafEnvelope n) (sheafEnvelope_isUniversal n)
  · exact track1C_of_universal n (sheafEnvelope n)

end

end QFT
