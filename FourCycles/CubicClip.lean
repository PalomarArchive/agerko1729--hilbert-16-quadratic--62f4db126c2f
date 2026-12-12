module

public import FourCycles.CubicCap
public import FourCycles.CubicProfiles
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Transport along the clipped curves of §4.3

Analyticity of the measured data controls transitions at the neutral
and zero-force loci. There is no finiteness hypothesis on crossing the
implicit pole graph. The two derivatives at that join coincide.
-/

noncomputable section

namespace FourCycles.Cubic.Cap

open Set Filter Closure Strip
open Motion (Point)
open scoped Topology

variable {M : ℝ → ℝ} {E : ℝ} {a : Arc M E} {t σ : ℝ}

/-- Conditions on the open clock interval and its final endpoint.
The second response and cubic turn expansion of z are in `Arc`. -/
structure Measured (a : Arc M E) : Prop where
  az : AnalyticOnNhd ℝ a.z (Ioo 0 (a.τ E))
  aT : AnalyticOnNhd ℝ a.T (Ioo 0 (a.τ E))
  cT : ContinuousOn a.T (Ioc 0 (a.τ E))
  cG : ContinuousOn a.G (Ioc 0 (a.τ E))
  first : ∀ t ∈ Ioo 0 (a.τ E), HasDerivAt a.T (a.T t / (2 * a.z t) - Response.B t (a.z t)) t
  upper : ∀ t ∈ Ioc 0 (a.τ E), a.z t < 1

def data (a : Arc M E) := Motion.path a.z a.T

theorem Measured.cont (h : Measured a) : ContinuousOn (data a) (Ioc 0 (a.τ E)) := by
  obtain ⟨w, hw, he⟩ := a.expansion
  have hz : ContinuousOn a.z (Ioc 0 (a.τ E)) :=
    ((continuousOn_id.div_const 6).add
      ((continuousOn_id.pow 3).mul (hw.mono Ioc_subset_Icc_self))).congr he
  exact continuousOn_id.prodMk (hz.prodMk h.cT)

theorem Measured.local (h : Measured a) (ht : t ∈ Ioo 0 (a.τ E)) : ContinuousAt (data a) t :=
  continuousAt_id.prodMk ((h.az t ht).continuousAt.prodMk (h.aT t ht).continuousAt)

theorem Measured.ordinary_cont (h : Measured a) (hT : ∀ t ∈ Ioc 0 (a.τ E), 0 < a.T t) :
    ContinuousOn (a.gap K σ) (Ioc 0 (a.τ E)) := by
  intro t ht
  have hh : ContinuousWithinAt (ordinary ∘ data a) (Ioc 0 (a.τ E)) t :=
    (Cap.ordinary_cont (z := a.z t) ht.1 (hT t ht)).comp_continuousWithinAt_of_eq (h.cont t ht) rfl
  exact continuousWithinAt_const.mul (hh.sub (h.cG t ht))

theorem Measured.reflected_cont (h : Measured a) (hT : ∀ t ∈ Ioc 0 (a.τ E), higher t (a.z t) (a.T t)) :
    ContinuousOn (a.gap R σ) (Ioc 0 (a.τ E)) := by
  intro t ht
  have hh : ContinuousWithinAt (reflected ∘ data a) (Ioc 0 (a.τ E)) t :=
    (Cap.reflected_cont ht.1 (a.z_pos t ht) (h.upper t ht) (hT t ht)).comp_continuousWithinAt_of_eq (h.cont t ht) rfl
  exact continuousWithinAt_const.mul (hh.sub (h.cG t ht))

theorem analytic_neutral (t : ℝ) : AnalyticAt ℝ zStar t := by
  have he : zStar = fun u => (Real.exp (u / 3) - 1) / (Real.exp (u / 3) + 1) :=
    funext zStar_exp
  rw [he]
  fun_prop (disch := positivity)

theorem analytic_star (ht : 0 < t) : AnalyticAt ℝ TStar t := by
  have h := (endpoints ht).1
  have ha := analytic_neutral t
  unfold TStar
  fun_prop (disch := positivity)

theorem Measured.analytic_zero (h : Measured a) :
    AnalyticOnNhd ℝ (fun y => zeroT y (a.z y)) (Ioo 0 (a.τ E)) := by
  intro t ht
  have h₁ := a.z_pos t ⟨ht.1, ht.2.le⟩
  have h₂ := sub_pos.mpr (h.upper t ⟨ht.1, ht.2.le⟩)
  have hz := h.az t ht
  unfold zeroT
  fun_prop (disch := positivity)

/-- Away from finitely many points in any compact subinterval,
an analytic equality either fails or holds on a whole neighborhood. -/
theorem analytic_contacts {f g : ℝ → ℝ} {l r b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo 0 b)) (hg : AnalyticOnNhd ℝ g (Ioo 0 b))
    (hl : 0 < l) (hr : r < b) : ∃ J : Finset ℝ, ∀ t ∈ Ioo l r, t ∉ J →
      f t = g t → EqOn f g (Ioo 0 b) := by
  classical
  rcases hf.eqOn_or_eventually_ne_of_preconnected hg isPreconnected_Ioo with he | he
  · exact ⟨∅, fun _ _ _ _ => he⟩
  have hs : Icc l r ⊆ Ioo 0 b := fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hh := isCompact_Icc.finite_diff_of_mem_codiscreteWithin (he.filter_mono (codiscreteWithin_mono hs))
  exact ⟨hh.toFinset, fun t ht hn hv => (hn (hh.mem_toFinset.mpr ⟨⟨ht.1.le, ht.2.le⟩, not_not.mpr hv⟩)).elim⟩

/-- Measured z and T on a frozen comparison profile at one match.
Its asymmetry rate is the canonical polynomial speed. -/
structure Frozen (a : Arc M E) (t : ℝ) where
  z : ℝ → ℝ
  T : ℝ → ℝ
  zm : z t = a.z t
  Tm : T t = a.T t
  rate : HasDerivAt z (Motion.velocity (data a t)) t
  first : HasDerivAt T (T t / (2 * z t) - Response.B t (z t)) t

def Frozen.fix {F : ℝ → ℝ → ℝ → ℝ} (p : Frozen a t) (h : Measured a) (ht : t ∈ Ioo 0 (a.τ E))
    (hd : ModelDomain t (a.z t) (a.T t))
    (he : a.fitted F =ᶠ[𝓝 t] Motion.response ∘ data a) : Fixed a F t where
  zm := p.z
  Tm := p.T
  zm_eq := p.zm
  Tm_eq := p.Tm
  smooth_z := (h.az t ht).differentiableAt
  smooth_zm := p.rate.differentiableAt
  first := h.first t ht
  first_model := p.first
  speed := p.rate.deriv
  domain := hd
  fitted := he

def openOrdinary (x : Point) : Prop :=
  TStar x.1 < x.2.2 ∧ x.2.1 ∈ Ioc (zb x.1 x.2.2) (za x.1 x.2.2)

theorem openOrdinary.domain {t z T : ℝ} (h : openOrdinary (t, z, T)) (ht : 0 < t) :
    ModelDomain t z T := by
  obtain ⟨hz, hT⟩ := (ordinary_inverse ht h.1).mpr ⟨h.2.1.le, h.2.2⟩
  obtain ⟨hb, he⟩ := inv_spec .pole ht h.1
  have hl := (ordinary_graphs ht).2 hb hz h.2.1
  exact ⟨ht, Or.inl ⟨hz, hl.trans_eq he, hT.2⟩⟩

def poleZ (a : Arc M E) (u : ℝ) := zb u (a.T u)
def affineZ (a : Arc M E) (u : ℝ) := affineInverse (u, a.T u)

theorem Measured.pole_diff (h : Measured a) (ht : t ∈ Ioo 0 (a.τ E)) (hT : TStar t < a.T t) :
    DifferentiableAt ℝ (poleZ a) t := by
  have hf := (inv_smooth .pole ht.1 hT).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (fun x => (x, a.T x)) t :=
    differentiableAt_id.prodMk (h.aT t ht).differentiableAt
  exact hf.comp t hp

def orderTest (p : Frozen a t) (σ : ℝ) : Prop :=
  (σ = 1 ∧ Ordinary.Test p.z p.T a.z a.T t) ∨ (σ = -1 ∧ Ordinary.Test a.z a.T p.z p.T t)

/-- Tests on measured data in Theorem 4.8. -/
structure Upper (a : Arc M E) (σ : ℝ) : Prop extends Measured a where
  positive : ∀ t ∈ Ioc 0 (a.τ E), 0 < a.T t
  before_affine : ∀ t ∈ Ioo 0 (a.τ E), a.z t ≤ affineZ a t
  nonneutral : ∃ t ∈ Ioo 0 (a.τ E), a.T t ≠ TStar t
  exterior : σ ≠ 1 → ∀ t ∈ Ioo 0 (a.τ E), openOrdinary (data a t)
  tests : ∀ t ∈ Ioo 0 (a.τ E), openOrdinary (data a t) → ∃ p : Frozen a t, orderTest p σ
  initial : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -A * t ^ 7 ≤ a.gap K σ t

/-- Region of positive responses where the ordinary fit is
regular or clipped at one of its two boundary curves. -/
structure Band (a : Arc M E) : Prop extends Measured a where
  positive : ∀ t ∈ Ioc 0 (a.τ E), 0 < a.T t
  before_affine : ∀ t ∈ Ioo 0 (a.τ E), a.z t ≤ affineZ a t

theorem Upper.band (h : Upper a σ) : Band a := ⟨h.toMeasured,h.positive,h.before_affine⟩

theorem Band.high (h : Band a) (ht : t ∈ Ioo 0 (a.τ E)) (hT : TStar t < a.T t) :
    ∀ᶠ y in 𝓝 t, 0 < y ∧ TStar y < a.T y ∧ a.z y ≤ za y (a.T y) := by
  filter_upwards [isOpen_Ioo.mem_nhds ht, (TStar_cont ht.1).eventually_lt (h.aT t ht).continuousAt hT]
    with y hy hu
  exact ⟨hy.1, hu, (h.before_affine y hy).trans_eq (high_spec hu.le)⟩

theorem Upper.high (h : Upper a σ) (ht : t ∈ Ioo 0 (a.τ E)) (hT : TStar t < a.T t) :
    ∀ᶠ y in 𝓝 t, 0 < y ∧ TStar y < a.T y ∧ a.z y ≤ za y (a.T y) :=
  h.band.high ht hT

theorem Band.open_nhds (h : Band a) (ht : t ∈ Ioo 0 (a.τ E)) (ho : openOrdinary (data a t)) :
    ∀ᶠ y in 𝓝 t, openOrdinary (data a y) := by
  filter_upwards [h.high ht ho.1, (h.toMeasured.pole_diff ht ho.1).continuousAt.eventually_lt
    (h.az t ht).continuousAt ho.2.1] with y hy hu
  exact ⟨hy.2.1, hu, hy.2.2⟩

theorem Upper.open_nhds (h : Upper a σ) (ht : t ∈ Ioo 0 (a.τ E)) (ho : openOrdinary (data a t)) :
    ∀ᶠ y in 𝓝 t, openOrdinary (data a y) :=
  h.band.open_nhds ht ho

theorem Band.regular (h : Band a) (ht : t ∈ Ioo 0 (a.τ E)) (ho : openOrdinary (data a t)) :
    a.fitted K =ᶠ[𝓝 t] Motion.response ∘ data a := by
  filter_upwards [isOpen_Ioo.mem_nhds ht, h.open_nhds ht ho] with y hy hu
  exact regular_eq hy.1 hu.1 ⟨hu.2.1.le, hu.2.2⟩

theorem Upper.regular (h : Upper a σ) (ht : t ∈ Ioo 0 (a.τ E)) (ho : openOrdinary (data a t)) :
    a.fitted K =ᶠ[𝓝 t] Motion.response ∘ data a :=
  h.band.regular ht ho

theorem Upper.tested (h : Upper a σ) (ht : t ∈ Ioo 0 (a.τ E)) (ho : openOrdinary (data a t)) :
    ∃ p : Fixed a K t, Ordinary.Tested p σ := by
  obtain ⟨q, hq⟩ := h.tests t ht ho
  exact ⟨q.fix h.toMeasured ht (ho.domain ht.1) (h.regular ht ho), hq⟩

theorem Band.pole (h : Band a) (ht : t ∈ Ioo 0 (a.τ E))
    (hT : TStar t < a.T t) (hz : a.z t ≤ poleZ a t) : Nonempty (Pole a K t) := by
  let w := poleZ a
  have hd := h.toMeasured.pole_diff ht hT
  obtain ⟨hi, he⟩ := inv_spec .pole ht.1 hT
  obtain ⟨q⟩ := Strip.ordinary ht.1 hi
  have hhit : a.T t = q.Tb := he.symm.trans (Chart.Edge.ordinary_pole q).graph_eq
  have hg := h.high ht hT
  refine ⟨⟨w, hd, hz, hi.2, hT, q, hhit, (h.az t ht).differentiableAt, ?_, h.first t ht⟩⟩
  rcases hz.lt_or_eq with hl | he
  · filter_upwards [hg, (h.az t ht).continuousAt.eventually_lt hd.continuousAt hl] with y hy hu
    exact Or.inl (pole_eq hy.1 hy.2.1 hu.le)
  · filter_upwards [hg] with y hy
    rcases le_total (a.z y) (w y) with hu | hu
    · exact Or.inl (pole_eq hy.1 hy.2.1 hu)
    · exact Or.inr ⟨he, regular_eq hy.1 hy.2.1 ⟨hu, hy.2.2⟩⟩

theorem Upper.pole (h : Upper a σ) (ht : t ∈ Ioo 0 (a.τ E))
    (hT : TStar t < a.T t) (hz : a.z t ≤ poleZ a t) : Nonempty (Pole a K t) :=
  h.band.pole ht hT hz

theorem Band.affine (h : Band a) (ht : t ∈ Ioo 0 (a.τ E)) (hT : a.T t < TStar t) :
    Nonempty (OrdinaryAffine a K t) := by
  have hlow : a.T t ∈ Ioo 0 (TStar t) := ⟨h.positive t ⟨ht.1, ht.2.le⟩, hT⟩
  let w := affineZ a
  have hp : DifferentiableAt ℝ (fun x => (x, a.T x)) t :=
    differentiableAt_id.prodMk (h.aT t ht).differentiableAt
  have hd : DifferentiableAt ℝ w t := ((low_smooth ht.1 hlow).differentiableAt (by simp)).comp t hp
  obtain ⟨hi, he⟩ := low_spec ht.1 hlow
  have hhit : Affine.Hit t (w t) (a.T t) := by
    have hh := (reflected_hits ht.1 hi).1
    rw [he] at hh
    exact hh
  have hh : ∀ᶠ y in 𝓝 t, 0 < y ∧ a.T y ∈ Ioo 0 (TStar y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, (h.aT t ht).continuousAt.eventually_lt (TStar_cont ht.1) hT]
      with y hy hu
    exact ⟨hy.1, h.positive y ⟨hy.1, hy.2.le⟩, hu⟩
  exact ⟨⟨w, hd, h.before_affine t ht, hhit, h.first t ht,
    hh.mono (fun y hy => (low_spec hy.1 hy.2).2.symm),
    hh.mono (fun y hy => affine_eq (z := a.z y) hy.1 hy.2)⟩⟩

theorem Upper.affine (h : Upper a σ) (ht : t ∈ Ioo 0 (a.τ E)) (hT : a.T t < TStar t) :
    Nonempty (OrdinaryAffine a K t) :=
  h.band.affine ht hT

theorem Upper.cover (h : Upper a σ) : Ordinary.Cover a K σ := by
  refine ⟨h.toMeasured.ordinary_cont h.positive, h.initial, ?_⟩
  intro l r hl _ hr
  obtain ⟨J, hJ⟩ := analytic_contacts h.aT (fun t ht => analytic_star ht.1) hl hr
  refine ⟨J, ?_⟩
  intro t ht hj
  have hx : t ∈ Ioo 0 (a.τ E) := ⟨hl.trans ht.1, ht.2.trans hr⟩
  by_cases ho : openOrdinary (data a t)
  · exact Or.inl (h.tested hx ho)
  have he : σ = 1 := by
    by_contra hn
    exact ho (h.exterior hn t hx)
  have hn : a.T t ≠ TStar t := by
    obtain ⟨u, hu, hv⟩ := h.nonneutral
    exact fun he => hv (hJ t ht hj he hu)
  rcases lt_or_gt_of_ne hn with ht' | ht'
  · exact Or.inr ⟨he, Or.inr (h.affine hx ht')⟩
  have hz : a.z t ≤ poleZ a t := le_of_not_gt (fun hu => ho
    ⟨ht', hu, (h.before_affine t hx).trans_eq (high_spec ht'.le)⟩)
  exact Or.inr ⟨he, Or.inl (h.pole hx ht' hz)⟩

def active (a : Arc M E) := {x : ℝ | x ∈ Ioo 0 (a.τ E) ∧ data a x ∈ middle}

def signed (a : Arc M E) (σ : ℝ) := Reflected.H a Motion.velocity σ

theorem Measured.active_open (h : Measured a) : IsOpen (active a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [isOpen_Ioo.mem_nhds hx.1,
    (h.local hx.1).tendsto.eventually (middle_nhds hx.1.1 hx.2)] with y hy hy'
  exact ⟨hy, hy'⟩

/-- A stationary-contact test on a reflected frozen profile. The
normalized force `J` is W/V along the actual profile. -/
structure Instant (a : Arc M E) (J : ℝ → ℝ) (σ t : ℝ) extends Frozen a t where
  Jm : ℝ → ℝ
  S : ℝ
  Sm : ℝ
  actual : Reflected.ResponseAt a.z J t S
  model : Reflected.ResponseAt z Jm t Sm
  frozen : (fun u => Motion.velocity (u, z u, T u)) =ᶠ[𝓝 t] deriv z
  test : J t = Jm t → Nonempty (Reflected.Test σ S Sm)

/-- These assumptions refer to the measured curves and the profiles
at instantaneous matches. The derivative test is used only at zeros. -/
structure Lower (a : Arc M E) (J : ℝ → ℝ) (σ : ℝ) : Prop extends Measured a where
  location : ∀ t ∈ Ioc 0 (a.τ E), higher t (a.z t) (a.T t)
  speed : ∀ t ∈ Ioo 0 (a.τ E), HasDerivAt a.z (Reflected.rate a.z J t) t
  contacts : ∀ t ∈ active a, Nonempty (Instant a J σ t)
  nonneutral : ∃ t ∈ Ioo 0 (a.τ E), a.z t ≠ zStar t
  initial : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -A * t ^ 7 ≤ a.gap R σ t
  start : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ active a → 0 < signed a σ t

variable {J : ℝ → ℝ}

theorem Lower.mem (h : Lower a J σ) (ht : t ∈ active a) : data a t ∈ lowerStrip :=
  middle_mem ht.1.1 (h.location t ⟨ht.1.1, ht.1.2.le⟩) ht.2

theorem Lower.match_at (h : Lower a J σ) (ht : t ∈ active a) :
    Nonempty (Reflected.MatchAt a R Motion.velocity σ t) := by
  obtain ⟨m⟩ := h.contacts t ht
  have hf : a.fitted R =ᶠ[𝓝 t] Motion.response ∘ data a := by
    filter_upwards [h.toMeasured.active_open.mem_nhds ht] with u hu
    exact reflected_middle hu.2
  have hh := h.mem ht
  have hd : ModelDomain t (a.z t) (a.T t) := ⟨ht.1.1, Or.inr ⟨hh.1.2, hh.2⟩⟩
  obtain ⟨q, hq⟩ := hd.polynomial
  have hi : t ∈ Ioc 0 (a.τ E) := ⟨ht.1.1, ht.1.2.le⟩
  exact ⟨{ toFixed := m.toFrozen.fix h.toMeasured ht.1 hd hf
           actual_rate := J
           model_rate := m.Jm
           S := m.S
           Sm := m.Sm
           actual_eq := m.actual
           model_eq := m.model
           smooth_rate := (Motion.velocity_smooth q hq.ne').differentiableAt (by simp)
           frozen := m.frozen
           bounds := ⟨a.z_pos t hi, h.upper t hi⟩
           test := m.test }⟩

theorem Lower.signed_eq (h : Lower a J σ) (ht : t ∈ Ioo 0 (a.τ E)) :
    signed a σ t = σ * (2 * a.z t * (ratioForce (data a t) - J t)) := by
  rw [signed, Reflected.H, (h.speed t ht).deriv, Reflected.rate, velocity_eq]
  unfold data Motion.path
  ring

theorem Lower.signed_cont (h : Lower a J σ) (ht : t ∈ active a) : ContinuousAt (signed a σ) t := by
  obtain ⟨p⟩ := h.match_at ht
  exact p.moving.continuousAt

/-- A genuine transition in the interior of the clock occurs only
at vanishing comparison force. -/
theorem Lower.boundary {l : Filter ℝ} [l.NeBot] (h : Lower a J σ) (ht : t ∈ Ioo 0 (a.τ E))
    (hn : t ∉ active a) (hl : l ≤ 𝓝 t) (ha : active a ∈ l) :
    a.z t ∈ Ioo (zStar t) (zZero t) ∧ a.T t = zeroT t (a.z t) := by
  have hi : t ∈ Ioc 0 (a.τ E) := ⟨ht.1, ht.2.le⟩
  have hm : data a t ∉ middle := fun he => hn ⟨ht, he⟩
  by_contra! hh
  have he := outside ht.1 (a.z_pos t hi) (h.upper t hi) (h.location t hi) hm hh
  have ho := (h.toMeasured.local ht).tendsto.mono_left hl
  obtain ⟨u, hu, hu'⟩ := ((show ∀ᶠ u in l, u ∈ active a from ha).and (ho.eventually he)).exists
  exact hu' hu.2

theorem Lower.boundary_rate {l : Filter ℝ} [l.NeBot] (h : Lower a J σ)
    (ht : t ∈ Ioo 0 (a.τ E)) (hn : t ∉ active a) (hl : l ≤ 𝓝 t) (ha : active a ∈ l) :
    Tendsto (signed a σ) l (𝓝 (σ * (-(2 * a.z t * J t)))) := by
  obtain ⟨hz, he⟩ := h.boundary ht hn hl ha
  have hd : Tendsto (data a) l (𝓝[lowerStrip] (t, a.z t, zeroT t (a.z t))) := by
    rw [← he]
    refine tendsto_nhdsWithin_iff.mpr ⟨(h.toMeasured.local ht).tendsto.mono_left hl, ?_⟩
    filter_upwards [ha] with u hu
    exact h.mem hu
  have hm := (velocity_zero ht.1 hz).comp hd
  have hv := ((h.az t ht).deriv.continuousAt.tendsto.mono_left hl).sub hm
  rw [(h.speed t ht).deriv, Reflected.rate, sub_sub_cancel_left] at hv
  exact hv.const_mul σ

theorem Lower.extend (h : Lower a J σ) {s : ℝ} (hst : s < t)
    (ha : Ioc s t ⊆ active a) (he : Reflected.Entry (signed a σ) t s) :
    ∃ p : Reflected.Region a R σ t, p.g = Motion.velocity := by
  exact ⟨⟨Motion.velocity, s, hst, fun x hx => h.match_at (ha hx), he⟩, rfl⟩

theorem Lower.along (h : Lower a J σ) {s : ℝ} (hst : s < t)
    (ha : Icc s t ⊆ active a) (he : 0 < signed a σ s) :
    ∃ p : Reflected.Region a R σ t, p.g = Motion.velocity := by
  have hf := (h.signed_cont (ha ⟨le_rfl, hst.le⟩)).eventually_const_lt he
  have hi : ∀ᶠ u in 𝓝[>] s, u ∈ Ioo s t := Ioo_mem_nhdsGT hst
  obtain ⟨u, hu, hv⟩ := (hi.and (hf.filter_mono nhdsWithin_le_nhds)).exists
  exact h.extend hst (Ioc_subset_Icc_self.trans ha) (.interior u hu hv.le)

theorem Lower.of_positive (h : Lower a J σ) (ht : t ∈ active a) (hs : 0 < signed a σ t) :
    ∃ p : Reflected.Region a R σ t, p.g = Motion.velocity := by
  have hf : ∀ᶠ u in 𝓝 t, u ∈ active a ∧ 0 < signed a σ u :=
    (show ∀ᶠ u in 𝓝 t, u ∈ active a from h.toMeasured.active_open.mem_nhds ht).and
      ((h.signed_cont ht).eventually_const_lt hs)
  obtain ⟨l, r, ⟨hl, hr⟩, hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  obtain ⟨s, hs, ht⟩ := exists_between hl
  exact h.along ht (fun _ hx => (hh ⟨hs.trans_le hx.1, hx.2.trans_lt hr⟩).1) (hh ⟨hs, ht.trans hr⟩).2

/-- Last entry on the right. At an entry the normalized model force
tends to zero and the measured one is strictly positive. -/
theorem Lower.right_region (h : Lower a J (-1)) (hj : ∀ u ∈ Ioo 0 (a.τ E), 0 < J u)
    (ht : t ∈ active a) : Nonempty (Reflected.Region a R (-1) t) := by
  have hs : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1.1
  obtain ⟨l, hl, he⟩ := (hs.and h.start).exists
  by_cases hi : Icc l t ⊆ active a
  · obtain ⟨p, _⟩ := h.along hl.2 hi (he (hi ⟨le_rfl, hl.2.le⟩))
    exact ⟨p⟩
  have ho : (Icc l t ∩ (active a)ᶜ).Nonempty := by
    rw [not_subset] at hi
    obtain ⟨s, hs, hv⟩ := hi
    exact ⟨s, hs, hv⟩
  have hc : IsCompact (Icc l t ∩ (active a)ᶜ) :=
    isCompact_Icc.inter_right h.toMeasured.active_open.isClosed_compl
  obtain ⟨s, ⟨hs, hn⟩, hmax⟩ := hc.exists_isMaxOn ho continuousOn_id
  have hst : s < t := lt_of_le_of_ne hs.2 (fun he => hn (he.symm ▸ ht))
  have hsi : s ∈ Ioo 0 (a.τ E) := ⟨hl.1.trans_le hs.1, hst.trans ht.1.2⟩
  have ha : Ioc s t ⊆ active a := by
    intro u hu
    by_contra he
    exact hu.1.not_ge (hmax ⟨⟨hs.1.trans hu.1.le, hu.2⟩, he⟩)
  have hu : active a ∈ 𝓝[>] s := mem_of_superset (Ioo_mem_nhdsGT hst) (Ioo_subset_Ioc_self.trans ha)
  have hh := h.boundary_rate hsi hn nhdsWithin_le_nhds hu
  have hp := a.z_pos s ⟨hsi.1, hsi.2.le⟩
  have hq := hj s hsi
  obtain ⟨p, _⟩ := h.extend hst ha (.reentry _ (by simp; positivity) hh)
  exact ⟨p⟩

/-- First exit on the left. A positive measured force excludes any
earlier exit. Once this force is nonpositive, the strict order is
automatic at each return to the middle region. -/
theorem Lower.left_active (h : Lower a J 1) (h₀ : active a ∈ 𝓝[>] (0 : ℝ))
    (hp : ∀ u v, 0 < u → u ≤ v → v < a.τ E → 0 < J v → 0 < J u)
    (ht : t ∈ Ioo 0 (a.τ E)) (hj : 0 < J t) :
    t ∈ active a ∧ Nonempty (Reflected.Region a R 1 t) := by
  have hs : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
  obtain ⟨l, ⟨hl, hv⟩, he⟩ := ((hs.and h₀).and h.start).exists
  have hi : Icc l t ⊆ active a := by
    by_contra hbad
    have ho : (Icc l t ∩ (active a)ᶜ).Nonempty := by
      rw [not_subset] at hbad
      obtain ⟨s, hs, hv⟩ := hbad
      exact ⟨s, hs, hv⟩
    have hc : IsCompact (Icc l t ∩ (active a)ᶜ) :=
      isCompact_Icc.inter_right h.toMeasured.active_open.isClosed_compl
    obtain ⟨s, ⟨hs, hn⟩, hmin⟩ := hc.exists_isMinOn ho continuousOn_id
    have hls : l < s := lt_of_le_of_ne hs.1 (fun he => hn (he ▸ hv))
    have hsi : s ∈ Ioo 0 (a.τ E) := ⟨hl.1.trans hls, hs.2.trans_lt ht.2⟩
    have ha : Ico l s ⊆ active a := by
      intro u hu
      by_contra he
      exact hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans hs.2⟩, he⟩)
    have hu : active a ∈ 𝓝[<] s := mem_of_superset (Ioo_mem_nhdsLT hls) (Ioo_subset_Ico_self.trans ha)
    have hh := h.boundary_rate hsi hn nhdsWithin_le_nhds hu
    have hw : 0 ≤ (1 : ℝ) * (-(2 * a.z s * J s)) := by
      apply ge_of_tendsto hh
      filter_upwards [Ioo_mem_nhdsLT hls] with u hu
      obtain ⟨q, hq⟩ := h.along hu.1 (fun _ hx => ha ⟨hx.1, hx.2.trans_lt hu.2⟩) (he hv)
      have he' := q.positive one_ne_zero
      rw [hq] at he'
      exact he'.le
    have hz := a.z_pos s ⟨hsi.1, hsi.2.le⟩
    have he' := hp s t hsi.1 hs.2 ht.2 hj
    linarith only [hw, mul_pos hz he']
  obtain ⟨p, _⟩ := h.along hl.2 hi (he hv)
  exact ⟨hi ⟨hl.2.le, le_rfl⟩, ⟨p⟩⟩

theorem Lower.left_region (h : Lower a J 1) (h₀ : active a ∈ 𝓝[>] (0 : ℝ))
    (hp : ∀ u v, 0 < u → u ≤ v → v < a.τ E → 0 < J v → 0 < J u)
    (ht : t ∈ active a) : Nonempty (Reflected.Region a R 1 t) := by
  by_cases hj : 0 < J t
  · exact (h.left_active h₀ hp ht.1 hj).2
  have hs : 0 < signed a 1 t := by
    rw [h.signed_eq ht.1, one_mul]
    have hz := a.z_pos t ⟨ht.1.1, ht.1.2.le⟩
    exact mul_pos (by positivity) (sub_pos.mpr ((le_of_not_gt hj).trans_lt (ratioForce_pos (h.mem ht))))
  obtain ⟨p, _⟩ := h.of_positive ht hs
  exact ⟨p⟩

/-- The rate comparison for a right excursion with the ordinary
affine profile at the same asymmetry. -/
def rises (a : Arc M E) := ∀ t ∈ Ioo 0 (a.τ E), a.z t < zStar t →
  Motion.velocity (t, a.z t, Ta t (a.z t)) < deriv a.z t

theorem Measured.affine_edge (h : Measured a) (ht : t ∈ Ioo 0 (a.τ E)) (hz : a.z t < zStar t)
    (he : Motion.velocity (t, a.z t, Ta t (a.z t)) < deriv a.z t) :
    Nonempty (ReflectedAffine a R t) := by
  have hi : a.z t ∈ Ioo 0 (zStar t) := ⟨a.z_pos t ⟨ht.1, ht.2.le⟩, hz⟩
  have hg := (h.az t ht).continuousAt.eventually_lt Strip.star_cont.continuousAt hz
  exact ⟨⟨Ta t (a.z t), (ordinary_hits ht.1 hi).1, hz.le, (above .affine ht.1 hi).le,
    hg.mono (fun y hy => reflected_affine (x := data a y) hy), (h.az t ht).differentiableAt, he⟩⟩

theorem Lower.zero_edge (h : Lower a J σ) (ht : t ∈ Ioo 0 (a.τ E)) (hm : t ∉ active a)
    (hz : zStar t < a.z t) (hJ : σ * J t ≤ 0)
    (hEq : a.T t = zeroT t (a.z t) → EqOn a.T (fun y => zeroT y (a.z y)) (Ioo 0 (a.τ E))) :
    Nonempty (ZeroForce a R t σ) := by
  have hi : t ∈ Ioc 0 (a.τ E) := ⟨ht.1, ht.2.le⟩
  have hno : data a t ∉ middle := fun he => hm ⟨ht, he⟩
  have hh : ∀ᶠ u in 𝓝 t, data a u ∉ middle := by
    by_cases he : a.T t = zeroT t (a.z t)
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact fun h => (hEq he hy).not_lt h.2.2
    · exact (h.toMeasured.local ht).tendsto.eventually
        (outside ht.1 (a.z_pos t hi) (h.upper t hi) (h.location t hi) hno (fun _ => he))
  have hfit : a.fitted R =ᶠ[𝓝 t] fun y => zeroG y (a.z y) := by
    filter_upwards [hh, Strip.star_cont.continuousAt.eventually_lt (h.az t ht).continuousAt hz]
      with y hy hv
    exact reflected_zero hy hv.le
  exact ⟨⟨J t, 1, zero_lt_one, hJ, hz, h.upper t hi, hfit, by simpa [Reflected.rate] using h.speed t ht⟩⟩

theorem Lower.cover (h : Lower a J σ) (regions : ∀ t ∈ active a, Nonempty (Reflected.Region a R σ t))
    (ordinary : ∀ t ∈ Ioo 0 (a.τ E), a.z t < zStar t → σ = -1 ∧
      Motion.velocity (t, a.z t, Ta t (a.z t)) < deriv a.z t)
    (zero : ∀ t ∈ Ioo 0 (a.τ E), t ∉ active a → σ * J t ≤ 0) : Reflected.Cover a R σ := by
  classical
  refine ⟨h.toMeasured.reflected_cont h.location, h.initial, ?_⟩
  intro l r hl _ hr
  obtain ⟨X, hX⟩ := analytic_contacts h.az (fun t _ => analytic_neutral t) hl hr
  obtain ⟨Y, hY⟩ := analytic_contacts h.aT h.toMeasured.analytic_zero hl hr
  refine ⟨X ∪ Y, ?_⟩
  intro t ht hj
  have hi : t ∈ Ioo 0 (a.τ E) := ⟨hl.trans ht.1, ht.2.trans hr⟩
  by_cases hm : t ∈ active a
  · exact Or.inl (regions t hm)
  rw [Finset.mem_union, not_or] at hj
  obtain ⟨s, hs, he⟩ := h.nonneutral
  have hn : a.z t ≠ zStar t := fun hv => he (hX t ht hj.1 hv hs)
  rcases lt_or_gt_of_ne hn with hlo | hhi
  · obtain ⟨hv, hp⟩ := ordinary t hi hlo
    exact Or.inr (Or.inr ⟨hv, h.toMeasured.affine_edge hi hlo hp⟩)
  · exact Or.inr (Or.inl (h.zero_edge hi hm hhi (zero t hi hm) (hY t ht hj.2)))

/-- The force on the left can change sign only from positive to
nonpositive as elapsed time increases. -/
structure Left (a : Arc M E) (J : ℝ → ℝ) : Prop extends Lower a J 1 where
  above : ∀ t ∈ Ioo 0 (a.τ E), zStar t < a.z t
  first_middle : active a ∈ 𝓝[>] (0 : ℝ)
  positive_before : ∀ u v, 0 < u → u ≤ v → v < a.τ E → 0 < J v → 0 < J u

structure Right (a : Arc M E) (J : ℝ → ℝ) : Prop extends Lower a J (-1) where
  force : ∀ t ∈ Ioo 0 (a.τ E), 0 < J t
  affine : rises a

theorem Left.cover (h : Left a J) : Reflected.Cover a R 1 := by
  apply h.toLower.cover (fun _ ht => h.toLower.left_region h.first_middle h.positive_before ht)
    (fun t ht hv => ((h.above t ht).not_gt hv).elim)
  intro t ht hn
  rw [one_mul]
  exact le_of_not_gt (fun he => hn (h.toLower.left_active h.first_middle h.positive_before ht he).1)

theorem Left.strict (h : Left a J) :
    ∃ t ∈ Ioo 0 (a.τ E), Nonempty (Reflected.Region a R 1 t) := by
  obtain ⟨t, ht⟩ := (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ active a from h.first_middle).exists
  exact ⟨t, ht.1, h.toLower.left_region h.first_middle h.positive_before ht⟩

theorem Right.cover (h : Right a J) : Reflected.Cover a R (-1) := by
  apply h.toLower.cover (fun _ ht => h.toLower.right_region h.force ht)
    (fun t ht hv => ⟨rfl, h.affine t ht hv⟩)
  intro t ht _
  simpa only [neg_one_mul, neg_nonpos] using (h.force t ht).le

def field (x : Point) := (Motion.velocity x, x.2.2 / (2 * x.2.1) - Response.B x.1 x.2.1)

theorem field_smooth {t z T : ℝ} (h : ModelDomain t z T) : ContDiffAt ℝ 1 field (t, z, T) := by
  obtain ⟨q, hp⟩ := h.polynomial
  have hv : ContDiffAt ℝ 1 Motion.velocity (t, z, T) :=
    (Motion.velocity_smooth q hp.ne').of_le (by simp)
  have hz : 0 < z := q.c.z_pos
  have hu := sub_pos.mpr q.c.z_lt_one
  refine hv.prodMk ?_
  unfold Response.B
  fun_prop (disch := positivity)

/-- One exterior match for which the model and measured power
curvatures differ. A Lipschitz field is constructed locally from the
chart, without requiring any uniform bound over all matches. -/
structure Witness (a : Arc M E) where
  t : ℝ
  interior : t ∈ Ioo 0 (a.τ E)
  profile : Frozen a t
  arc : Ordinary.Sample a.z t
  model : Ordinary.Sample profile.z t
  concave : iteratedDeriv 2 (Ordinary.power arc.W) (arc.height t) < 0
  affine : iteratedDeriv 2 (Ordinary.power model.W) (model.height t) = 0
  frozen : ∀ᶠ y in 𝓝 t, HasDerivAt (fun u => (profile.z u, profile.T u)) (field (y, profile.z y, profile.T y)) y

theorem Upper.separate (h : Upper a (-1)) (p : Witness a) : Nonempty (Ordinary.Separation a K) := by
  let t := p.t
  have ho := h.exterior (by norm_num) t p.interior
  have hd := ho.domain p.interior.1
  let m := p.profile.fix h.toMeasured p.interior hd (h.regular p.interior ho)
  obtain ⟨B, U, hU, hb⟩ := (field_smooth hd).exists_lipschitzOnWith
  let F := fun (y : ℝ) (x : ℝ × ℝ) => field (y, x)
  let V := fun (y : ℝ) => {x : ℝ × ℝ | (y, x) ∈ U}
  have hf : ∀ y, LipschitzOnWith B (F y) (V y) := by
    intro y v hv w hw
    have hh := hb (show (y, v) ∈ U from hv) (show (y, w) ∈ U from hw)
    simpa only [Prod.edist_eq, edist_self, zero_le, max_eq_right, F] using hh
  have hc : ContinuousAt (Motion.path p.profile.z p.profile.T) t :=
    continuousAt_id.prodMk (p.profile.rate.continuousAt.prodMk p.profile.first.continuousAt)
  have he : Motion.path p.profile.z p.profile.T t = data a t := by
    unfold Motion.path data
    rw [p.profile.zm, p.profile.Tm]
    rfl
  have hu : ∀ᶠ y in 𝓝 t, Motion.path p.profile.z p.profile.T y ∈ U := by
    have he' := hc.tendsto
    rw [he] at he'
    exact he'.eventually hU
  refine ⟨⟨t, p.interior, m, p.arc, p.model, p.concave, p.affine, F, V, B, .of_forall hf, ?_, ?_⟩⟩
  · filter_upwards [p.frozen, hu] with y hy hv
    exact ⟨hy, hv⟩
  · filter_upwards [isOpen_Ioo.mem_nhds p.interior, h.open_nhds p.interior ho,
      (h.toMeasured.local p.interior).tendsto.eventually hU] with y hy ho hu
    obtain ⟨m, hm⟩ := h.tested hy ho
    exact ⟨hu, m, hm, Prod.ext m.speed.symm m.first.deriv.symm⟩

end FourCycles.Cubic.Cap

namespace FourCycles

/-- The strict cubic alternatives of §4.3, using the canonical clipped
comparisons. Smooth profiles, their locations, the instantaneous tests
and short-time estimates are explicit inputs. -/
def ClippedComparison (MI MO : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ (i : Cubic.Arc MI E) (o : Cubic.Arc MO E),
    (Cubic.Cap.Upper i 1 ∧ Cubic.Cap.Upper o (-1) ∧ Nonempty (Cubic.Cap.Witness o)) ∨
    (∃ Ji Jo : ℝ → ℝ, Cubic.Cap.Left i Ji ∧ Cubic.Cap.Right o Jo)

theorem ClippedComparison.profiles {MI MO : ℝ → ℝ} {E : ℝ} (h : ClippedComparison MI MO E) :
    ProfileComparison MI MO E := by
  obtain ⟨i, o, h⟩ := h
  rcases h with ⟨hi, ho, ⟨p⟩⟩ | ⟨Ji, Jo, hi, ho⟩
  · exact ⟨i, o, Cubic.Cap.K, Or.inl ⟨hi.cover, ho.cover, ho.separate p⟩⟩
  · exact ⟨i, o, Cubic.Cap.R, Or.inr ⟨hi.cover, ho.cover, hi.strict⟩⟩

theorem ClippedComparison.positive {MI MO : ℝ → ℝ} {E : ℝ} (h : ClippedComparison MI MO E)
    (hi : ContDiffAt ℝ 3 MI E) (ho : ContDiffAt ℝ 3 MO E)
    (h₀ : (MI - MO) E = 0) (h₁ : deriv (MI - MO) E = 0) (h₂ : iteratedDeriv 2 (MI - MO) E = 0) :
    0 < iteratedDeriv 3 (MI - MO) E := by
  have he := h.profiles
  obtain ⟨_, o, _⟩ := h
  have hM : 0 < deriv MO E := by rw [o.energy.eq_of_nhds]; exact Real.exp_pos _
  exact direct_positive he.direct hi ho hM h₀ h₁ h₂

end FourCycles
