module

public import FourCycles.QuarterSurface

@[expose] public section

/-!
# Forward and backward continuation of the fit

In §13 the interior flight is followed forwards and the
exterior flight backwards. We optimize the duration over a compact
set of possible fits with an upper bound on the turn slope. The
local inverse and strict slope variation exclude an open endpoint.
At the pole only continuity of the readings is needed.
-/

namespace FourCycles.Quarter

open Set Filter Response
open scoped Topology

noncomputable section

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

def reading (t : ℝ) : Data := (t,v.z t,v.T t)

theorem z_rate {t : ℝ} (ht : t ∈ Ioc 0 (τ E)) :
    DifferentiableAt ℝ (fun y => ratio v.f v.g (E,y)) (v.X t) := by
  have h := v.branches (v.X_regular ht)
  have h₁ : DifferentiableAt ℝ (fun y => speed v.f (E,y)) (v.X t) :=
    (h.left.kinetic.differentiableAt.const_mul 2).sqrt (mul_ne_zero two_ne_zero h.left.pos.ne')
  have h₂ : DifferentiableAt ℝ (fun y => speed v.g (E,y)) (v.X t) :=
    (h.right.kinetic.differentiableAt.const_mul 2).sqrt (mul_ne_zero two_ne_zero h.right.pos.ne')
  exact (h₁.sub h₂).div (h₁.add h₂) (add_pos h.left.positive h.right.positive).ne'

theorem dz {t : ℝ} (ht : t ∈ Ioo 0 (τ E)) : DifferentiableAt ℝ v.z t :=
  (z_rate v (Ioo_subset_Ioc_self ht)).comp t (v.X_deriv ht).differentiableAt

theorem continuous : ContinuousOn (reading v) (Ioc 0 (τ E)) := by
  intro t ht
  have hd := (v.X_cont.mono Ioc_subset_Icc_self) t ht
  have hz := (z_rate v ht).continuousAt.comp_continuousWithinAt hd
  have h := v.branches (v.X_regular ht)
  have hT : ContinuousAt (fun x => one v.f v.g (E,x)) (v.X t) := h.first.continuousAt
  exact continuousWithinAt_id.prodMk (hz.prodMk (hT.comp_continuousWithinAt hd))

theorem continuous_G : ContinuousOn v.G (Ioc 0 (τ E)) := by
  intro t ht
  have hd := (v.X_cont.mono Ioc_subset_Icc_self) t ht
  have h : ContinuousAt (fun x => two v.f v.g (E,x)) (v.X t) :=
    (v.branches (v.X_regular ht)).second.continuousAt
  exact h.comp_continuousWithinAt hd

namespace Models

variable (m : Models)

def hasFit (v : Traversal M τ E) (t : ℝ) : Prop :=
  ∃ u ∈ m.domain ∩ strict, m.read u = reading v t

def directionTest (v : Traversal M τ E) (σ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 (τ E), ∀ u ∈ m.domain, m.read u = reading v t →
    0 < σ * (fderiv ℝ m.z u e₀ - deriv v.z t)

def nonaffine (v : Traversal M τ E) : Prop :=
  ∀ t ∈ Ioc 0 (τ E), ∀ u ∈ m.domain, m.read u = reading v t → u.2.2 ≠ 0

theorem rate {t σ : ℝ} (ht : t ∈ Ioo 0 (τ E)) (hg : m.directionTest v σ)
    (hf : m.hasFit v t) : 0 < σ * deriv (m.Λ ∘ reading v) t := by
  obtain ⟨⟨s,w⟩,hu,he⟩ := hf
  have hh : s = t := congrArg Prod.fst he
  subst s
  have hz : m.z (t,w) = v.z t := congrArg (fun u : Data => u.2.1) he
  have hT : m.T (t,w) = v.T t := congrArg (fun u : Data => u.2.2) he
  have hd := (m.Λ_smooth hu).differentiableAt (by norm_num)
  have hneg := m.Λ_neg hu
  rw [he] at hd hneg
  have h₁ := (v.response ht).1
  have h₂ := m.dT hu.1
  rw [hz,hT,←h₁.deriv] at h₂
  have h₃ := m.dz hu.1
  have h := (moving_derivative hd (Quarter.dz v ht) h₁.differentiableAt
    h₃.differentiableAt h₂ hz hT).deriv
  change deriv (m.Λ ∘ reading v) t = deriv (fun s => m.Λ (m.read (s,w))) t +
    fderiv ℝ m.Λ (reading v t) e₁ * (deriv v.z t - deriv (fun s => m.z (s,w)) t) at h
  have h₀ : deriv (fun s => m.Λ (m.read (s,w))) t = 0 := (m.along hu).1.deriv
  rw [h,h₀,zero_add,h₃.deriv]
  have hpos := mul_pos (neg_pos.mpr hneg) (hg t ht _ hu.1 he)
  linarith only [hpos]

theorem near {t : ℝ} (ht : t ∈ Ioc 0 (τ E)) (hf : m.hasFit v t) :
    ∀ᶠ s in 𝓝[Ioc 0 (τ E)] t, m.hasFit v s := by
  obtain ⟨u,hu,he⟩ := hf
  have h := (m.fit_regular hu).2
  rw [he] at h
  exact ((Quarter.continuous v t ht).eventually h).mono fun s hs => ⟨_,hs⟩

theorem cap {t : ℝ} (hf : m.hasFit v t) : m.Λ (reading v t) < 1/4 := by
  obtain ⟨u,hu,he⟩ := hf
  rw [←he,m.Λ_read hu.1]
  exact hu.2.1

def capped (a b C : ℝ) : Set ℝ :=
  {t ∈ Icc a b | m.hasFit v t ∧ m.Λ (reading v t) ≤ C}

theorem capped_compact {a b C : ℝ} (ha : 0 < a) (hb : b ≤ τ E) (hC : C < 1/4)
    (hn : m.nonaffine v) : IsCompact (capped v m a b C) := by
  have hi : Icc a b ⊆ Ioc 0 (τ E) := fun _ h => ⟨ha.trans_le h.1,h.2.trans hb⟩
  let K := reading v '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn ((Quarter.continuous v).mono hi)
  have hm : IsCompact {u ∈ m.domain | m.read u ∈ K} :=
    m.compact K hK (by rintro _ ⟨s,hs,rfl⟩; exact ⟨(hi hs).1,(v.z_bounds (hi hs)).1⟩)
  let S := {u ∈ m.domain | m.read u ∈ K} ∩ {u : Data | u.2.1 ≤ C}
  have hs : IsCompact S := hm.inter_right (isClosed_le continuous_snd.fst continuous_const)
  have he : Prod.fst '' S = capped v m a b C := by
    ext t
    constructor
    · rintro ⟨u,⟨⟨hu,s,hs,hr⟩,hL⟩,rfl⟩
      have hst : s = u.1 := congrArg Prod.fst hr
      subst s
      have hc := (m.shape _ hu).2.2.2
      have hh : u ∈ strict := ⟨hL.trans_lt hC,hc.lt_of_ne' (hn _ (hi hs) _ hu hr.symm)⟩
      refine ⟨hs,⟨u,⟨hu,hh⟩,hr.symm⟩,?_⟩
      rw [hr,m.Λ_read hu]
      exact hL
    · rintro ⟨ht,⟨u,hu,hr⟩,hL⟩
      rw [←hr,m.Λ_read hu.1] at hL
      exact ⟨u,⟨⟨hu.1,t,ht,hr.symm⟩,hL⟩,congrArg Prod.fst hr⟩
  rw [←he]
  exact hs.image continuous_fst

private lemma growth {f : ℝ → ℝ} {t σ : ℝ} (hd : 0 < σ * deriv f t) :
    ∀ᶠ s in 𝓝 t, (s < t → σ * f s < σ * f t) ∧ (t < s → σ * f t < σ * f s) := by
  have h : deriv f t ≠ 0 := by intro e; simp [e] at hd
  have he := ((differentiableAt_of_deriv_ne_zero h).hasDerivAt.const_mul σ).sub_const (σ * f t)
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun s => σ * f s - σ * f t)
    (he.deriv.symm ▸ hd) (by simp)
  filter_upwards [hv] with s hs
  constructor
  · intro h
    rw [sign_neg (sub_neg.mpr h),sign_eq_neg_one_iff] at hs
    exact sub_neg.mp hs
  · intro h
    rw [sign_pos (sub_pos.mpr h),sign_eq_one_iff] at hs
    exact sub_pos.mp hs

private theorem interior_near {t : ℝ} (ht : t ∈ Ioo 0 (τ E)) (hf : m.hasFit v t) :
    ∀ᶠ s in 𝓝 t, m.hasFit v s := by
  have hv := near v m (Ioo_subset_Ioc_self ht) hf
  rwa [nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)] at hv

theorem forward {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ τ E)
    (hn : m.nonaffine v) (hg : m.directionTest v (-1)) (hf : m.hasFit v a) : m.hasFit v b := by
  let C := m.Λ (reading v a)
  have hc := capped_compact v m ha hb (cap v m hf) hn
  have hs : a ∈ capped v m a b C := ⟨⟨le_rfl,hab⟩,hf,le_rfl⟩
  obtain ⟨t,ht,hmax⟩ := hc.exists_isGreatest ⟨a,hs⟩
  rcases ht.1.2.eq_or_lt with rfl | htb
  · exact ht.2.1
  have ho : t ∈ Ioo 0 (τ E) := ⟨ha.trans_le ht.1.1,htb.trans_le hb⟩
  have hh : ∀ᶠ s in 𝓝[>] t, t < s ∧ s ∈ capped v m a b C := by
    filter_upwards [Ioc_mem_nhdsGT htb,(interior_near v m ho ht.2.1).filter_mono nhdsWithin_le_nhds,
      (growth (rate v m ho hg ht.2.1)).filter_mono nhdsWithin_le_nhds] with s hs hf hd
    have h := hd.2 hs.1
    simp only [neg_one_mul,neg_lt_neg_iff,Function.comp_apply] at h
    exact ⟨hs.1,⟨ht.1.1.trans hs.1.le,hs.2⟩,hf,h.le.trans ht.2.2⟩
  obtain ⟨s,hs,hf⟩ := hh.exists
  exact (hs.not_ge (hmax hf)).elim

theorem backward_open {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < τ E)
    (hn : m.nonaffine v) (hg : m.directionTest v 1) (hf : m.hasFit v b) : m.hasFit v a := by
  let C := m.Λ (reading v b)
  have hc := capped_compact v m ha hb.le (cap v m hf) hn
  have hs : b ∈ capped v m a b C := ⟨⟨hab,le_rfl⟩,hf,le_rfl⟩
  obtain ⟨t,ht,hmin⟩ := hc.exists_isLeast ⟨b,hs⟩
  rcases ht.1.1.eq_or_lt with rfl | hat
  · exact ht.2.1
  have ho : t ∈ Ioo 0 (τ E) := ⟨ha.trans hat,ht.1.2.trans_lt hb⟩
  have hh : ∀ᶠ s in 𝓝[<] t, s < t ∧ s ∈ capped v m a b C := by
    filter_upwards [Ico_mem_nhdsLT hat,(interior_near v m ho ht.2.1).filter_mono nhdsWithin_le_nhds,
      (growth (rate v m ho hg ht.2.1)).filter_mono nhdsWithin_le_nhds] with s hs hf hd
    have h := hd.1 hs.2
    simp only [one_mul,Function.comp_apply] at h
    exact ⟨hs.2,⟨hs.1,hs.2.le.trans ht.1.2⟩,hf,h.le.trans ht.2.2⟩
  obtain ⟨s,hs,hf⟩ := hh.exists
  exact (hs.not_ge (hmin hf)).elim

theorem backward {t : ℝ} (ht : t ∈ Ioc 0 (τ E))
    (hn : m.nonaffine v) (hg : m.directionTest v 1) (hf : m.hasFit v (τ E)) : m.hasFit v t := by
  rcases ht.2.eq_or_lt with rfl | h
  · exact hf
  have hh := eventually_nhdsWithin_iff.mp (near v m ⟨v.duration_pos,le_rfl⟩ hf)
  have hs : ∀ᶠ s in 𝓝[<] (τ E), s ∈ Ico t (τ E) ∧ m.hasFit v s := by
    filter_upwards [Ico_mem_nhdsLT h,hh.filter_mono nhdsWithin_le_nhds] with s hs hf
    exact ⟨hs,hf ⟨ht.1.trans_le hs.1,hs.2.le⟩⟩
  obtain ⟨s,hs,hf⟩ := hs.exists
  exact backward_open v m ht.1 hs.1 hs.2 hn hg hf

/-- Short agreement is a comparison of the forward readings at
varying turn parameters. -/
structure Short (m : Models) (v : Traversal M τ E) (σ : ℝ) where
  ζ : ℝ
  sign : 0 < σ * (-ζ / 2835)
  data : ℝ → Data
  matched : ∀ᶠ t in 𝓝[>] 0, data t ∈ m.domain ∩ strict ∧ m.read (data t) = reading v t
  limit : Tendsto (fun t => (v.G t - m.G (data t)) / t^9) (𝓝[>] 0) (𝓝 (-ζ / 2835))

theorem from_turn (h : Short m v (-1)) (hn : m.nonaffine v) (hg : m.directionTest v (-1))
    {t : ℝ} (ht : t ∈ Ioc 0 (τ E)) : m.hasFit v t := by
  have hi : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioc 0 t := Ioc_mem_nhdsGT ht.1
  obtain ⟨s,hs,hu⟩ := (hi.and h.matched).exists
  exact forward v m hs.1 hs.2 ht.2 hn hg ⟨_,hu⟩

def path {σ : ℝ} (he : m.Estimates) (hs : Short m v σ) (hg : m.directionTest v σ)
    (hf : ∀ t ∈ Ioc 0 (τ E), m.hasFit v t) : Path m.Γ σ (τ E) where
  z := v.z
  T := v.T
  G := v.G
  ζ := hs.ζ
  curvature := hs.sign
  short := by
    apply hs.limit.congr'
    filter_upwards [hs.matched] with t ht
    rw [←m.Γ_read ht.1.1,ht.2]
    rfl
  continuous := by
    intro t ht
    obtain ⟨u,hu,hr⟩ := hf t ht
    have h := (m.Γ_smooth hu).continuousAt
    rw [hr] at h
    exact (continuous_G v t ht).sub (h.comp_continuousWithinAt (Quarter.continuous v t ht))
  z_pos := fun _ ht => (v.z_bounds (Ioo_subset_Ioc_self ht)).1
  dz := fun _ ht => Quarter.dz v ht
  dT := fun _ ht => (v.response ht).1
  dG := fun _ ht => (v.response ht).2
  fits := by
    intro t ht
    obtain ⟨⟨s,w⟩,hu,hr⟩ := hf _ (Ioo_subset_Ioc_self ht)
    have hh : s = t := congrArg Prod.fst hr
    subst s
    refine ⟨m.freeze he hu,congrArg (fun u : Data => u.2.1) hr,
      congrArg (fun u : Data => u.2.2) hr,?_⟩
    change 0 < σ * (deriv (fun s => m.z (s,w)) t - deriv v.z t)
    rw [(m.dz hu.1).deriv]
    exact hg _ ht _ hu.1 hr

variable {Mi Me ti te : ℝ → ℝ} (i : Traversal Mi ti E) (e : Traversal Me te E)

theorem terminal (h₀ : Mi E = Me E) (h₁ : ti E = te E) (h₂ : deriv ti E = deriv te E) :
    reading i (ti E) = reading e (te E) := by
  unfold reading
  rw [i.data.1,i.data.2.1,e.data.1,e.data.2.1,h₀,h₁,h₂]

/-- The open fit continues across both projections. Terminal contact
allows the reverse exterior continuation to use the same surface. -/
def common (he : m.Estimates) (h₀ : Mi E = Me E) (h₁ : ti E = te E) (h₂ : deriv ti E = deriv te E)
    (si : Short m i (-1)) (se : Short m e 1) (ni : m.nonaffine i) (ne : m.nonaffine e)
    (di : m.directionTest i (-1)) (de : m.directionTest e 1) : QuarterFit ti te E := by
  have hi : ∀ t ∈ Ioc 0 (ti E), m.hasFit i t := fun _ ht => from_turn i m si ni di ht
  have hx : m.hasFit e (te E) := by
    obtain ⟨u,hu,hr⟩ := hi _ ⟨i.duration_pos,le_rfl⟩
    exact ⟨u,hu,hr.trans (terminal i e h₀ h₁ h₂)⟩
  have hy : ∀ t ∈ Ioc 0 (te E), m.hasFit e t := fun _ ht => backward e m ht ne de hx
  refine ⟨Real.sqrt (2*E), Real.sqrt (2*Mi E), ?_, ?_, ?_, i.duration_pos, m.Γ,
    path i m he si di hi, path e m he se de hy, i.data.1, ?_, i.data.2.1, ?_, i.data.2.2, ?_⟩
  · exact Real.sqrt_pos.mpr (mul_pos zero_lt_two i.energy_bounds.1)
  · exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two i.energy_bounds.1.le)
      (mul_lt_mul_of_pos_left i.energy_bounds.2 zero_lt_two)
  · rw [Real.sq_sqrt (by linarith [i.energy_bounds.1,i.energy_bounds.2])]
    ring
  · rw [h₀]; exact e.data.1
  · rw [h₀]; exact e.data.2.1
  · rw [h₀]; exact e.data.2.2

end Models

end
end FourCycles.Quarter
