module

public import FourCycles.JacobiKinetic
public import FourCycles.MeasuredCurve

@[expose] public section

/-!
# Jacobi coordinates on physical flights

Inverting the strictly increasing projective coordinate gives the
rate and curvature functions on the unit interval. No endpoint
regularity of the inverse is used in the derivative formulas.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response FourCycles.Flight
open scoped Topology ContDiff

namespace Columns

variable (C : Columns)

def time := Function.invFunOn C.r (Icc 0 C.t)

theorem time_r {s : ℝ} (hs : s ∈ Icc 0 C.t) : C.time (C.r s) = s :=
  C.r_strictMono.injOn.leftInvOn_invFunOn hs

theorem time_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C.time x ∈ Icc 0 C.t := by
  rw [← C.r_image] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  rwa [C.time_r hs]

theorem r_time {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C.r (C.time x) = x := by
  rw [← C.r_image] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  rw [C.time_r hs]

theorem time_open {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : C.time x ∈ Ioo 0 C.t := by
  rw [← C.r_image_open] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  rwa [C.time_r (Ioo_subset_Icc_self hs)]

theorem time_cont : ContinuousOn C.time (Icc 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨C.r '' (Icc 0 C.t ∩ u),
    ((isCompact_Icc.inter_right hu).image_of_continuousOn (C.r_cont.mono inter_subset_left)).isClosed,?_⟩
  ext x
  constructor
  · exact fun h => ⟨⟨C.time x, ⟨C.time_mem h.2, h.1⟩, C.r_time h.2⟩,h.2⟩
  · rintro ⟨⟨s,⟨hs,hu⟩,rfl⟩,hx⟩
    exact ⟨by simpa only [mem_preimage,C.time_r hs] using hu,hx⟩

def J := C.rate ∘ C.time

theorem J_r {s : ℝ} (hs : s ∈ Icc 0 C.t) : C.J (C.r s) = C.rate s := by
  rw [J,Function.comp_apply,C.time_r hs]

theorem J_cont : ContinuousOn C.J (Icc 0 1) :=
  C.rate_cont.comp C.time_cont (fun _ h => C.time_mem h)

theorem time_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt C.time (C.J x)⁻¹ x := by
  have hn := Icc_mem_nhds hx.1 hx.2
  exact HasDerivAt.of_local_left_inverse (C.time_cont.continuousAt hn)
    (C.r_deriv (C.time_open hx)) (C.rate_pos (C.time_mem (Ioo_subset_Icc_self hx))).ne'
    (Eventually.mono hn fun _ hy => C.r_time hy)

def eRate (s : ℝ) := -1 - 2*((deriv C.U s + deriv C.V s)/C.Y s)

theorem J_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt C.J (C.eRate (C.time x)) x := by
  let s := C.time x
  have hs : s ∈ Ioo 0 C.t := C.time_open hx
  have hy := (C.y_pos (Ioo_subset_Icc_self hs)).ne'
  have hr := (C.rate_pos (Ioo_subset_Icc_self hs)).ne'
  have dy : HasDerivAt C.Y (deriv C.U s+deriv C.V s) s :=
    (C.uDiff _ hs).hasDerivAt.add (C.vDiff _ hs).hasDerivAt
  have hd : HasDerivAt C.rate (C.eRate s*C.rate s) s := by
    convert! (((hasDerivAt_id s).neg.exp.const_mul C.ρ).div (dy.pow 2) (pow_ne_zero 2 hy)) using 1
    unfold eRate rate
    simp only [Pi.pow_apply,Pi.neg_apply,id_eq]
    field_simp
    ring
  convert! hd.comp x (C.time_deriv hx) using 1
  change C.eRate s = C.eRate s*C.rate s*(C.rate s)⁻¹
  rw [mul_assoc,mul_inv_cancel₀ hr,mul_one]

def cRate (s : ℝ) := (4*C.a s-1+(C.eRate s)^2)/(2*C.rate s)

theorem J_second {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv C.J) (C.cRate (C.time x)) x := by
  let s := C.time x
  have hs : s ∈ Ioo 0 C.t := C.time_open hx
  have hy := (C.y_pos (Ioo_subset_Icc_self hs)).ne'
  have hr := (C.rate_pos (Ioo_subset_Icc_self hs)).ne'
  have dy : HasDerivAt C.Y (deriv C.U s+deriv C.V s) s :=
    (C.uDiff _ hs).hasDerivAt.add (C.vDiff _ hs).hasDerivAt
  have hd : HasDerivAt C.eRate (C.cRate s*C.rate s) s := by
    convert! (((((C.uEq _ hs).add (C.vEq _ hs)).div dy hy).const_mul 2).const_sub (-1)) using 1
    unfold cRate eRate
    simp only [Pi.add_apply]
    field_simp
    unfold Y
    ring
  have hh : deriv C.J =ᶠ[𝓝 x] C.eRate ∘ C.time := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (C.J_deriv hy).deriv
  convert! (hd.comp x (C.time_deriv hx)).congr_of_eventuallyEq hh using 1
  change C.cRate s = C.cRate s*C.rate s*(C.rate s)⁻¹
  rw [mul_assoc,mul_inv_cancel₀ hr,mul_one]

theorem J_third {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ha : DifferentiableAt ℝ C.a (C.time x)) :
    DifferentiableAt ℝ (deriv (deriv C.J)) x := by
  have hp := C.rate_pos (C.time_mem (Ioo_subset_Icc_self hx))
  have h₁ := (C.J_deriv hx).differentiableAt
  have h₂ := (C.J_second hx).differentiableAt
  have h₃ := ha.comp x (C.time_deriv hx).differentiableAt
  have he : deriv (deriv C.J) =ᶠ[𝓝 x]
      (fun y => (4*C.a (C.time y)-1+deriv C.J y ^ 2)/(2*C.J y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [(C.J_second hy).deriv,(C.J_deriv hy).deriv]
    rfl
  exact ((((h₃.const_mul 4).sub_const 1).add (h₂.pow 2)).div (h₁.const_mul 2)
    (mul_ne_zero (by norm_num) hp.ne')).congr_of_eventuallyEq he

def Z (b : ℝ → ℝ) (x : ℝ) := 2*b (C.time x)*C.Y (C.time x)/(C.J x)^2

theorem Z_cont {b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 C.t)) : ContinuousOn (C.Z b) (Ioo 0 1) := by
  have hc := C.time_cont.mono Ioo_subset_Icc_self
  have h₁ := hb.comp hc (fun _ hx => C.time_open hx)
  have h₂ := (C.uCont.add C.vCont).comp hc (fun _ hx => C.time_mem (Ioo_subset_Icc_self hx))
  exact ((continuousOn_const.mul h₁).mul h₂).div ((C.J_cont.mono Ioo_subset_Icc_self).pow 2)
    (fun _ hx => pow_ne_zero _ (C.rate_pos (C.time_mem (Ioo_subset_Icc_self hx))).ne')

theorem coordinates {b : ℝ → ℝ}
    (he : ∀ s ∈ Ioo 0 C.t, HasDerivAt C.a (b s*(C.U s-C.V s)) s) :
    C.Rate C.J (C.Z b) b where
  eqRate := fun _ hs => C.J_r hs
  diff₀ := fun _ hx => (C.J_deriv hx).differentiableAt
  diff₁ := fun _ hx => (C.J_second hx).differentiableAt
  diff₂ := fun _ hx => C.J_third hx (he _ (C.time_open hx)).differentiableAt
  chain := he
  eqCurvature := fun _ hs => by rw [Z,C.time_r (Ioo_subset_Icc_self hs)]

end Columns

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

theorem profile : slope v.a v.b = v.slope := by
  have he : v.force = -load v.a v.b := by ext x; exact neg_div _ _
  ext x
  rw [Traversal.slope,he,deriv.neg]
  exact (neg_div _ _).symm

theorem slope_smooth {x : ℝ} (hx : x ∈ Ioc 0 v.h) : ContDiffAt ℝ ω v.slope x :=
  ((v.force_smooth hx).derivWithin le_top).div
    (v.ca x (Ioc_subset_Icc_self hx)) (v.damping x hx).ne'

def curvature (s : ℝ) := deriv v.slope (eval v v.Y s) / v.a (eval v v.Y s)

variable (hv : DX v.V (E,v.out v.h) ≠ 0)
include hv

theorem position_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt (eval v v.Y) (eval v v.V s/v.a (eval v v.Y s)) s := by
  have h := jet v (Ioo_subset_Icc_self hs)
  have hp := (drag_pos v hs).ne'
  refine eval_deriv v hs hv h.evo.position ?_
  simp only [eval,Function.comp_apply]
  field_simp
  linarith only [h.height]

theorem slope_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt (slopeAlong v) (curvature v s*(column₁ v s-column₂ v s)) s := by
  have he := (slope_smooth v (position v hs)).differentiableAt (by simp)
  rw [slopeAlong,profile,difference]
  apply (he.hasDerivAt.comp s (position_deriv v hv hs)).congr_deriv
  unfold curvature
  simp only [eval,Function.comp_apply]
  ring

theorem curvature_cont : ContinuousOn (curvature v) (Ioo 0 (τ E)) := by
  intro s hs
  have hp := position v hs
  have hk : ContDiffAt ℝ ω (deriv v.slope) (v.Y (label v s)) := (slope_smooth v hp).derivWithin le_top
  have hc := (hk.div (v.ca _ (Ioc_subset_Icc_self hp)) (v.damping _ hp).ne').continuousAt
  exact (hc.comp_of_eq (position_deriv v hv hs).continuousAt rfl).continuousWithinAt

variable (hd : 0 < deriv τ E)

theorem rate : let C := columns v hv hd; C.Rate C.J (C.Z (curvature v)) (curvature v) :=
  (columns v hv hd).coordinates (fun _ hs => slope_deriv v hv hs)

/-- Analytic endpoint input for the excursion. -/
abbrev Boundary := GreenBounds (columns v hv hd).J ((columns v hv hd).Z (curvature v))
  (deriv τ E) (iteratedDeriv 2 τ E)

/-- The physical columns solve the singular flight conditions once
the normalized Green identity and pole bound have been checked. -/
def singular (h : Boundary v hv hd) : SingularFlight (deriv τ E) (iteratedDeriv 2 τ E) where
  C := columns v hv hd
  J := (columns v hv hd).J
  Z := (columns v hv hd).Z (curvature v)
  b := curvature v
  rate := rate v hv hd
  jCont := (columns v hv hd).J_cont
  zCont := (columns v hv hd).Z_cont (curvature_cont v hv)
  green := h
  tE_pos := hd
  wronskian := normalization v hv hd

theorem singular_speed (h : Boundary v hv hd) : (singular v hv hd h).vel = eval v v.V :=
  funext (difference v)

end Motion

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

/-- Height measured from the launch by integrating the damping. An
explicit primitive can be used in either oblique chart. -/
structure Fold where
  f : ℝ → ℝ
  start : f 0 = 0
  cont : ContinuousOn f (Icc 0 v.h)
  derivative : ∀ x ∈ Ioc 0 v.h, HasDerivAt f (v.a x) x

def fold : Fold v where
  f := fun x => ∫ u in (0:ℝ)..x, v.a u
  start := by simp
  cont := by
    have hc : ContinuousOn v.a (Icc 0 v.h) := fun _ hx => (v.ca _ hx).continuousAt.continuousWithinAt
    rw [←uIcc_of_le v.pos.le] at hc ⊢
    exact intervalIntegral.continuousOn_primitive_interval (hc.integrableOn_compact isCompact_uIcc)
  derivative := by
    intro x hx
    have hx' := v.ca x (Ioc_subset_Icc_self hx)
    have he : ∀ᶠ y in 𝓝 x, ContinuousAt v.a y := (hx'.eventually (by simp)).mono (fun _ h => h.continuousAt)
    obtain ⟨s,hs,ho,hm⟩ := mem_nhds_iff.mp he
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact fun y hy => (v.ca _ ⟨hy.1,hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
    · exact ContinuousOn.stronglyMeasurableAtFilter ho (fun _ h => (hs h).continuousWithinAt) x hm
    · exact hx'.continuousAt

namespace Fold

variable {v} (p : Fold v)

def H := p.f v.h
def X := Function.invFunOn p.f (Icc 0 v.h)
def Y := p.f ∘ eval v v.Y
def W := v.force ∘ p.X

theorem mono : StrictMonoOn p.f (Icc 0 v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.cont
  rw [interior_Icc]
  intro x hx
  rw [(p.derivative _ (Ioo_subset_Ioc_self hx)).deriv]
  exact v.damping _ (Ioo_subset_Ioc_self hx)

theorem pos : 0 < p.H := by
  have h := p.mono (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  rwa [p.start] at h

theorem onto : SurjOn p.f (Icc 0 v.h) (Icc 0 p.H) := by
  simpa only [p.start,H] using! intermediate_value_Icc v.pos.le p.cont

theorem X_f {x : ℝ} (hx : x ∈ Icc 0 v.h) : p.X (p.f x) = x :=
  p.mono.injOn.leftInvOn_invFunOn hx
theorem X_mem {x : ℝ} (hx : x ∈ Icc 0 p.H) : p.X x ∈ Icc 0 v.h := p.onto.mapsTo_invFunOn hx
theorem f_X {x : ℝ} (hx : x ∈ Icc 0 p.H) : p.f (p.X x) = x := p.onto.rightInvOn_invFunOn hx

theorem X_reg {x : ℝ} (hx : x ∈ Ico 0 p.H) : p.X x ∈ Ico 0 v.h := by
  have hi := Ico_subset_Icc_self hx
  have h := p.X_mem hi
  exact ⟨h.1,h.2.lt_of_ne (by intro he; exact hx.2.ne ((p.f_X hi).symm.trans (congrArg p.f he)))⟩

theorem X_open {x : ℝ} (hx : x ∈ Ioo 0 p.H) : p.X x ∈ Ioo 0 v.h := by
  obtain ⟨hl,hr⟩ := p.X_reg (Ioo_subset_Ico_self hx)
  refine ⟨hl.lt_of_ne ?_,hr⟩
  intro hn
  have h := p.f_X (Ioo_subset_Icc_self hx)
  rw [← hn,p.start] at h
  exact hx.1.ne h

theorem X_cont : ContinuousOn p.X (Icc 0 p.H) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨p.f '' (Icc 0 v.h ∩ u),
    ((isCompact_Icc.inter_right hu).image_of_continuousOn (p.cont.mono inter_subset_left)).isClosed,?_⟩
  ext x
  constructor
  · exact fun h => ⟨⟨p.X x, ⟨p.X_mem h.2, h.1⟩, p.f_X h.2⟩,h.2⟩
  · rintro ⟨⟨s,⟨hs,hu⟩,rfl⟩,hx⟩
    exact ⟨by simpa only [mem_preimage,p.X_f hs] using hu,hx⟩

theorem X_deriv {x : ℝ} (hx : x ∈ Ioo 0 p.H) : HasDerivAt p.X (v.a (p.X x))⁻¹ x := by
  have hn := Icc_mem_nhds hx.1 hx.2
  have hi := Ioo_subset_Ioc_self (p.X_open hx)
  exact HasDerivAt.of_local_left_inverse (p.X_cont.continuousAt hn)
    (p.derivative _ hi) (v.damping _ hi).ne' (Eventually.mono hn fun _ hy => p.f_X hy)

theorem W_deriv {x : ℝ} (hx : x ∈ Ioo 0 p.H) : HasDerivAt p.W (v.slope (p.X x)) x := by
  have hd := (v.force_smooth (Ioo_subset_Ioc_self (p.X_open hx))).differentiableAt (by simp)
  exact (hd.hasDerivAt.comp x (p.X_deriv hx)).congr_deriv (div_eq_mul_inv _ _).symm

theorem Y_first {x : ℝ} (hx : x ∈ Icc 0 v.h) : p.Y (firstTime v x) = p.f x := by
  simp only [Y,eval,Function.comp_apply,label_out v hx,v.yo _ hx]
theorem Y_last {x : ℝ} (hx : x ∈ Icc 0 v.h) : p.Y (lastTime v x) = p.f x := by
  simp only [Y,eval,Function.comp_apply,label_ret v hx,v.yr _ hx]
theorem Y_zero : p.Y 0 = 0 := by simpa [first_zero,p.start] using p.Y_first (left_mem_Icc.mpr v.pos.le)
theorem Y_turn : p.Y (firstTime v v.h) = p.H := p.Y_first (right_mem_Icc.mpr v.pos.le)
theorem Y_cont : ContinuousOn p.Y (Icc 0 (τ E)) := by
  refine p.cont.comp (eval_cont v fun _ hs => (jet v hs).evo.position.continuousAt) ?_
  intro s hs
  rcases branches v hs with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [eval,Function.comp_apply,label_out v hx,v.yo _ hx] using hx
  · simpa only [eval,Function.comp_apply,label_ret v hx,v.yr _ hx] using hx

theorem Y_mem {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) : p.Y s ∈ Ioc 0 p.H := by
  have hx := position v hs
  have h := Ioc_subset_Icc_self hx
  have hl := p.mono (left_mem_Icc.mpr v.pos.le) h hx.1
  rw [p.start] at hl
  exact ⟨hl,p.mono.monotoneOn h (right_mem_Icc.mpr v.pos.le) hx.2⟩

theorem Y_deriv {s : ℝ} (hv : DX v.V (E,v.out v.h) ≠ 0) (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt p.Y (eval v v.V s) s := by
  have hp := (drag_pos v hs).ne'
  apply ((p.derivative _ (position v hs)).comp s (position_deriv v hv hs)).congr_deriv
  simp only [eval,Function.comp_apply]
  field_simp

theorem load {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    eval v (accel v.Y v.V v.a v.b) s = -eval v v.V s - p.W (p.Y s) := by
  simp only [W,Y,eval,Function.comp_apply,p.X_f (Ioc_subset_Icc_self (position v hs)),accel,Motion.load,
    Traversal.force, Pi.div_apply]
  ring

end Fold

end Motion

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

theorem map_first {x : ℝ} (hx : x ∈ Ioo 0 v.h) : firstTime v x ∈ Ioo 0 (firstTime v v.h) := by
  have hh := Ioo_subset_Icc_self hx
  have hl := first_mono v (left_mem_Icc.mpr v.pos.le) hh hx.1
  rw [first_zero] at hl
  exact ⟨hl,first_mono v hh (right_mem_Icc.mpr v.pos.le) hx.2⟩

theorem map_last {x : ℝ} (hx : x ∈ Ioo 0 v.h) : lastTime v x ∈ Ioo (firstTime v v.h) (τ E) := by
  have hh := Ioo_subset_Icc_self hx
  have hr := last_anti v (left_mem_Icc.mpr v.pos.le) hh hx.1
  have hl := last_anti v hh (right_mem_Icc.mpr v.pos.le) hx.2
  rw [last_zero] at hr
  rw [last_turn] at hl
  exact ⟨hl,hr⟩

theorem first_speed {x : ℝ} (hx : x ∈ Ico 0 v.h) :
    eval v v.V (firstTime v x) = speed v.f (E,x) := by
  have hh := Ico_subset_Icc_self hx
  simp only [eval,Function.comp_apply,label_out v hh,speed,v.energy_f hh,energy]
  rw [show 2*(v.V (E,v.out x)^2/2) = v.V (E,v.out x)^2 by ring,Real.sqrt_sq (v.vo _ hx).1.le]

theorem last_speed {x : ℝ} (hx : x ∈ Ico 0 v.h) :
    -eval v v.V (lastTime v x) = speed v.g (E,x) := by
  have hh := Ico_subset_Icc_self hx
  simp only [eval,Function.comp_apply,label_ret v hh,speed,v.energy_g hh,energy]
  rw [show 2*(v.V (E,v.ret x)^2/2) = (-v.V (E,v.ret x))^2 by ring,
    Real.sqrt_sq (neg_nonneg.mpr (v.vr _ hx).1.le)]

theorem both {t : ℝ} (ht : t ∈ Icc 0 (τ E)) :
    firstTime v (v.X t)+t = lastTime v (v.X t) := by rw [times v (v.X_mem ht),v.TX ht]

variable {v} (p : Fold v) {hv : DX v.V (E,v.out v.h) ≠ 0} {hd : 0 < deriv τ E}
  (h : Boundary v hv hd)

/-- The two visits are the physical crossings at the common cut.
The argument is the remaining duration. -/
def Fold.visits : Visits (singular v hv hd h) (τ E) where
  s := firstTime v ∘ v.X
  Y := p.Y
  W := p.W
  duration := rfl
  cont := (first_cont v).comp v.X_cont (fun _ hx => v.X_mem hx)
  diff := fun t ht => ((first_deriv v (v.X_interior ht)).comp t (v.X_deriv ht)).differentiableAt
  turn := by
    have he := v.XT (right_mem_Icc.mpr v.pos.le)
    rw [v.stop] at he
    simp only [Function.comp_apply,he]
    rfl
  launch := by
    have he := v.XT (left_mem_Icc.mpr v.pos.le)
    rw [v.start] at he
    simp only [Function.comp_apply,he,first_zero]
  out := fun _ ht => map_first v (v.X_interior ht)
  back := by
    intro t ht
    rw [Function.comp_apply,both v (Ioo_subset_Icc_self ht)]
    exact map_last v (v.X_interior ht)
  meet := by
    intro t ht
    have hx := v.X_mem (Ioo_subset_Icc_self ht)
    rw [Function.comp_apply,both v (Ioo_subset_Icc_self ht),p.Y_first hx,p.Y_last hx]
  height := by
    rw [singular_speed]
    exact fun _ hs => p.Y_deriv hv hs
  force := by
    rw [singular_speed]
    intro s hs
    rw [← p.load hs]
    exact velocity_deriv v hv hs

theorem Fold.speeds {t : ℝ} (ht : t ∈ Ioc 0 (τ E)) :
    (p.visits h).p t = v.p t ∧ (p.visits h).n t = v.n t := by
  have hx := v.X_regular ht
  simp only [Visits.p,Visits.n,Visits.r,Pi.neg_apply,Function.comp_apply,singular_speed]
  change eval v v.V (firstTime v (v.X t)) = _ ∧ -eval v v.V (firstTime v (v.X t)+t) = _
  rw [both v (Ioc_subset_Icc_self ht)]
  exact ⟨first_speed v hx,last_speed v hx⟩

theorem Fold.imbalance {t : ℝ} (ht : t ∈ Ioc 0 (τ E)) : (p.visits h).z t = v.z t := by
  rw [Visits.z,(p.speeds h ht).1,(p.speeds h ht).2,v.z_eq]

theorem Fold.input {t : ℝ} (ht : t ∈ Icc 0 (τ E)) : (p.visits h).input t = v.input t := by
  change slopeAlong v (firstTime v (v.X t)) = _
  simp only [slopeAlong,profile,eval,Function.comp_apply,label_out v (v.X_mem ht),
    v.yo _ (v.X_mem ht),Traversal.input]

include p in
theorem Fold.terminal : (singular v hv hd h).C.U 0 = Real.sqrt (2*E) ∧
    (singular v hv hd h).C.V (τ E) = Real.sqrt (2*M E) := by
  have he := (p.visits h).ends
  obtain ⟨hp,hn⟩ := p.speeds h (right_mem_Ioc.mpr v.duration_pos)
  have hx := v.XT (left_mem_Icc.mpr v.pos.le)
  rw [v.start] at hx
  have h₁ : v.f (E,0) = E := v.initial.eq_of_nhds
  have h₂ : v.g (E,0) = M E := v.final.eq_of_nhds
  rw [Traversal.p,speed,hx,h₁] at hp
  rw [Traversal.n,speed,hx,h₂] at hn
  exact ⟨he.1.symm.trans hp, he.2.symm.trans hn⟩

end Motion

namespace Motion.Fold

variable {M τ : ℝ → ℝ} {E : ℝ} {v : Traversal M τ E} (p : Fold v)
  {hv : DX v.V (E,v.out v.h) ≠ 0} {hd : 0 < deriv τ E} (h : Boundary v hv hd)

def P (w : ℝ) := speed v.f (E,p.X w)
def N (w : ℝ) := speed v.g (E,p.X w)

theorem positive {w : ℝ} (hw : w ∈ Ico 0 p.H) : 0 < p.P w ∧ 0 < p.N w :=
  ⟨(v.left (p.X_reg hw)).1.positive,(v.right (p.X_reg hw)).1.positive⟩

theorem continuous_speed : ContinuousOn p.P (Icc 0 p.H) ∧ ContinuousOn p.N (Icc 0 p.H) := by
  have he (f : Family) (hf : ContinuousOn (fun x => f (E,x)) (Icc 0 v.h)) :
      ContinuousOn (fun w => speed f (E,p.X w)) (Icc 0 p.H) :=
    ((continuousOn_const.mul hf).sqrt).comp p.X_cont (fun _ hx => p.X_mem hx)
  exact ⟨he _ v.energies.1,he _ v.energies.2⟩

theorem turn_speed : p.P p.H = 0 ∧ p.N p.H = 0 := by
  have hx := right_mem_Icc.mpr v.pos.le
  simp [P,N,H,p.X_f hx,speed,v.energy_f hx,v.energy_g hx,energy,← v.turn,v.rest]

theorem P_eq {s : ℝ} (hs : s ∈ Icc 0 (firstTime v v.h)) :
    p.P (p.Y s) = eval v v.V s := by
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc v.pos.le (first_cont v)
    (show s ∈ Icc (firstTime v 0) (firstTime v v.h) from (first_zero v).symm ▸ hs)
  rcases hx.2.eq_or_lt with he | hl
  · rw [he,p.Y_turn,p.turn_speed.1,speed_turn]
  · rw [P,p.Y_first hx,p.X_f hx,first_speed v ⟨hx.1,hl⟩]

theorem N_eq {s : ℝ} (hs : s ∈ Icc (firstTime v v.h) (τ E)) :
    p.N (p.Y s) = -eval v v.V s := by
  have hh : s ∈ Icc (lastTime v v.h) (lastTime v 0) := by rwa [last_turn,last_zero]
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' v.pos.le (last_cont v) hh
  rcases hx.2.eq_or_lt with he | hl
  · rw [he,last_turn,p.Y_turn,p.turn_speed.2,speed_turn,neg_zero]
  · rw [N,p.Y_last hx,p.X_f hx,last_speed v ⟨hx.1,hl⟩]

theorem kinetic {w : ℝ} (hw : w ∈ Ioo 0 p.H) :
    HasDerivAt p.P (-1-p.W w/p.P w) w ∧ HasDerivAt p.N (1-p.W w/p.N w) w := by
  have hx := p.X_open hw
  have he := v.branches (Ioo_subset_Ico_self hx)
  have ha := (v.damping _ (Ioo_subset_Ioc_self hx)).ne'
  have hp := he.left.positive.ne'
  have hn := he.right.positive.ne'
  have d₁ := (((he.left.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero he.left.pos.ne')).comp w (p.X_deriv hw))
  have d₂ := (((he.right.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero he.right.pos.ne')).comp w (p.X_deriv hw))
  change HasDerivAt p.P (2*(-v.a (p.X w)*p.P w+v.b (p.X w))/(2*p.P w)*(v.a (p.X w))⁻¹) w at d₁
  change HasDerivAt p.N (2*(v.a (p.X w)*p.N w+v.b (p.X w))/(2*p.N w)*(v.a (p.X w))⁻¹) w at d₂
  refine ⟨d₁.congr_deriv ?_,d₂.congr_deriv ?_⟩ <;>
    simp only [P,N,W,Function.comp_apply,Traversal.force] <;> field_simp <;> ring

def data : HeightData (singular v hv hd h) where
  H := p.H
  Y := p.Y
  p := p.P
  n := p.N
  W := p.W
  heightPos := p.pos
  heightCont := p.Y_cont.mono (Icc_subset_Icc_right (turn v).2.le)
  heightStart := p.Y_zero
  heightTurn := p.Y_turn
  heightDeriv := fun s hs => (p.visits h).height s ⟨hs.1,hs.2.trans (turn v).2⟩
  onHeight := fun _ hs => (p.P_eq hs).trans (difference v _).symm
  pCont := p.continuous_speed.1
  nCont := p.continuous_speed.2
  pPos := fun _ hw => (p.positive hw).1
  nPos := fun _ hw => (p.positive hw).2
  pTurn := p.turn_speed.1
  nTurn := p.turn_speed.2
  pDeriv := fun _ hw => (p.kinetic hw).1
  nDeriv := fun _ hw => (p.kinetic hw).2

theorem data_end : (p.data h).n 0 = (singular v hv hd h).C.V (τ E) := by
  have hi := p.Y_last (left_mem_Icc.mpr v.pos.le)
  rw [last_zero,p.start] at hi
  have he := p.N_eq (right_mem_Icc.mpr (turn v).2.le)
  rw [hi,← difference,c₁_zero v hd.ne',zero_sub,neg_neg] at he
  exact he

end Motion.Fold

end FourCycles.Jacobi
