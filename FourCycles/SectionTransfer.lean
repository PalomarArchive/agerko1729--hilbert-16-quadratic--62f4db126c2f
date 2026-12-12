module

public import FourCycles.AscendingVariation

@[expose] public section

/-!
# Transfer from an arbitrary transverse section

We carry the section and its parameter along the flow to the
ascending crossing. The return time changes by the difference
of the two passage times. The displacement as a function of
the three input variables stays exactly the same.
-/

namespace FourCycles.Variation

open Set Filter Restoration
open scoped Topology

noncomputable section

variable {p : Params} {D : Family} {x : ℝ}

/-- The dependence of all twelve physical coefficients is smooth. -/
theorem vary_smooth (p : Params) : ContDiff ℝ 2 (fun u : Input => Flow.coefficients (p.vary u.2).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,Params.vary,Params.field] <;> fun_prop

def next (D : Family) (u : Input) : Input := u + D u • radial

theorem next_snd (D : Family) (u : Input) : (next D u).2 = u.2 := by simp [next,radial]

/-- Data for a local transverse return at an unperturbed periodic orbit. -/
structure Germ (p : Params) (D : Family) (x : ℝ) where
  sec : Input → Plane
  time : Input → ℝ
  pos : 0 < time (point x 0)
  root : D (point x 0) = 0
  disp : ContDiffAt ℝ 2 D (point x 0)
  section_smooth : ContDiffAt ℝ 2 sec (point x 0)
  time_smooth : ContDiffAt ℝ 1 time (point x 0)
  orientation : wedge (p.field.eval (sec (point x 0))) (fderiv ℝ sec (point x 0) radial) < 0
  returns : ∀ᶠ u in 𝓝 (point x 0), ∃ z : ℝ → Plane, z 0 = sec u ∧ z (time u) = sec (next D u) ∧
    ∀ t ∈ Icc 0 (time u), HasDerivAt z ((p.vary u.2).field.eval (z t)) t
  upper : 0 < (sec (point x 0)).2
  off : p.admissible → (sec (point x 0)).2 ≠ p.A
  first : ∀ z : ℝ → Plane, z 0 = sec (point x 0) →
    (∀ t ∈ Icc 0 (time (point x 0)), HasDerivAt z (p.field.eval (z t)) t) →
    ∀ t ∈ Ioo 0 (time (point x 0)), z t ≠ z 0

namespace Germ

variable (v : Germ p D x)

def T := v.time (point x 0)
def start := v.sec (point x 0)

include v in
theorem fixed : next D (point x 0) = point x 0 := by rw [next,v.root,zero_smul,add_zero]

include v in
theorem next_smooth : ContDiffAt ℝ 2 (next D) (point x 0) :=
  contDiffAt_id.add (v.disp.smul contDiffAt_const)

include v in
theorem next_lim : Tendsto (next D) (𝓝 (point x 0)) (𝓝 (point x 0)) := by
  simpa only [v.fixed] using v.next_smooth.continuousAt.tendsto

theorem loop : ∃ L : Loop p.field, L.T = v.T ∧ L.z 0 = v.start := by
  obtain ⟨z,h₀,hT,hd⟩ := v.returns.self_of_nhds
  rw [v.fixed] at hT
  rw [show p.vary (point x 0).2 = p from p.vary_zero] at hd
  obtain ⟨f,hf,hper,he,_⟩ := Field.extend_closed v.pos (hT.trans h₀.symm) hd
  obtain ⟨m,hm,h'm⟩ := exists_between v.pos
  have h' := he ⟨le_rfl,v.pos.le⟩
  have hn : f m ≠ f 0 := by
    rw [he ⟨hm.le,h'm.le⟩,h']
    exact v.first z h₀ hd _ ⟨hm,h'm⟩
  exact ⟨⟨f,hf,⟨m,0,hn⟩,v.T,v.pos,hper⟩,rfl,h'.trans h₀⟩

variable {L : Loop p.field}

theorem passage (hp : p.admissible) (hT : L.T = v.T) (he : L.z 0 = v.start) :
    (∀ t, 0 < (L.z t).2) ∧ ∃ s ∈ Ioo 0 v.T, (L.z s).2 = p.A ∧ 0 < (p.field.eval (L.z s)).2 := by
  obtain ⟨d⟩ := Saddle.arcs_of_positive (Exterior.saddleRange hp) L
    ⟨0,by rw [he]; exact v.upper⟩
  have hh : p.A ∈ Icc (d.y d.a) (d.y d.b) := ⟨d.middle.1.le,d.middle.2.le⟩
  obtain ⟨u,hu,h₁⟩ := intermediate_value_Icc d.ab.le d.y_cont.continuousOn hh
  have h₂ : u ∈ Ioo d.a d.b :=
    ⟨hu.1.lt_of_ne (fun eq => d.middle.1.ne ((congrArg d.y eq).trans h₁)),
      hu.2.lt_of_ne (fun eq => d.middle.2.ne' ((congrArg d.y eq.symm).trans h₁))⟩
  have hz : L.z u ∈ L.z '' Icc 0 L.T := by
    have h := L.per.image_Icc L.pos 0
    rw [zero_add] at h
    rw [h]
    exact mem_range_self _
  obtain ⟨s,hs,h₃⟩ := hz
  have h₄ : (L.z s).2 = p.A := by rw [h₃]; exact h₁
  have hn : L.z s ≠ L.z 0 := by intro e; rw [e,he] at h₄; exact v.off hp h₄
  have h₅ : s ∈ Ioo 0 L.T :=
    ⟨hs.1.lt_of_ne (fun e => hn (by rw [←e])),
      hs.2.lt_of_ne (fun e => hn (by rw [e]; simpa using L.per 0))⟩
  exact ⟨d.pos,s,hT ▸ h₅,h₄,by rw [h₃]; exact d.rising _ h₂⟩

/-- Flow along three periods, with a margin of local existence. -/
structure Window (v : Germ p D x) (L : Loop p.field) where
  flow : ℝ × Input → Plane
  period : L.T = v.T
  begins : L.z 0 = v.start
  δ : ℝ
  pos : 0 < δ
  agrees : ∀ t ∈ Icc 0 (3*v.T), flow (t,point x 0) = L.z t
  smooth : ∀ t ∈ Icc 0 (3*v.T), ContDiffAt ℝ 2 flow (t,point x 0)
  ode : ∀ᶠ u in 𝓝 (point x 0), flow (0,u) = v.sec u ∧ ∀ t ∈ Ioo (-δ) (3*v.T+δ),
    HasDerivAt (fun s => flow (s,u)) ((p.vary u.2).field.eval (flow (t,u))) t

theorem window (hT : L.T = v.T) (he : L.z 0 = v.start) : Nonempty (Window v L) := by
  have ht : 0 ≤ 3*v.T := mul_nonneg (by norm_num) v.pos.le
  obtain ⟨f,U,hU,δ,hδ,hh,hf⟩ := Flow.analytic_along (Flow.coefficients p.field) ht (fun t _ => L.ode t)
  let w := fun u : Input => (Flow.coefficients (p.vary u.2).field,v.sec u)
  have hw : ContDiffAt ℝ 2 w (point x 0) := (vary_smooth p).contDiffAt.prodMk v.section_smooth
  have h₀ : w (point x 0) = (Flow.coefficients p.field,L.z 0) := by simp [w,he,start]
  have hz := hw.continuousAt.eventually (h₀.symm ▸ hU)
  let g := fun z : ℝ × Input => (w z.2,z.1)
  refine ⟨⟨f ∘ g,hT,he,δ,hδ,?_,?_,?_⟩⟩
  · intro t ht
    simpa only [Function.comp_apply,g,h₀] using hh _ ht
  · intro t ht
    have hd := ((hf _ hz.self_of_nhds).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩).1
    have hg : ContDiffAt ℝ 2 g (t,point x 0) :=
      (hw.comp (t,point x 0) contDiffAt_snd).prodMk contDiffAt_fst
    exact hd.contDiffAt.comp (t,point x 0) hg
  · filter_upwards [hz] with u hu
    exact ⟨(hf _ hu).1,fun t ht => ((hf _ hu).2 t ht).2⟩

namespace Window

variable {v} (w : Window v L)

theorem time_near : ∀ᶠ u in 𝓝 (point x 0), v.time u ∈ Ioo 0 (2*v.T) := by
  have he : v.time (point x 0) < 2*v.T := by unfold T; linarith [v.pos]
  exact v.time_smooth.continuousAt.eventually (Ioo_mem_nhds v.pos he)

theorem in_range {s : ℝ} (hs : s ∈ Icc 0 (3*v.T)) : s ∈ Ioo (-w.δ) (3*v.T+w.δ) :=
  ⟨by linarith [hs.1,w.pos],by linarith [hs.2,w.pos]⟩

theorem returns : ∀ᶠ u in 𝓝 (point x 0), w.flow (v.time u,u) = v.sec (next D u) := by
  filter_upwards [w.ode,v.returns,time_near (v := v)] with u hu hh ht
  obtain ⟨z,h₀,hT,hz⟩ := hh
  have h₁ : Icc 0 (v.time u) ⊆ Icc 0 (3*v.T) := Icc_subset_Icc_right (by linarith [ht.2,ht.1])
  have hi := Field.segment_unique (f := fun t => w.flow (t,u))
    (fun t h => hu.2 _ (w.in_range (h₁ h))) hz (hu.1.trans h₀.symm) ⟨ht.1.le,le_rfl⟩
  exact hi.trans hT

def maps : Maps := ⟨w.flow,v.time,v.sec⟩

theorem regular : Regular w.maps p D (point x 0) := by
  have sub : Icc 0 v.T ⊆ Icc 0 (3*v.T) := Icc_subset_Icc_right (by have := w.period ▸ L.pos; linarith)
  refine ⟨v.pos,v.section_smooth,v.time_smooth,v.disp,w.ode.mono (fun _ h => h.1),w.returns,
    ?_,?_,fun t ht => w.smooth _ (sub ht),?_⟩
  · simpa only [Maps.normal,Maps.tangent,maps,point_zero,Params.vary_zero,neg_pos] using v.orientation
  · intro t ht
    change 0 < (w.flow (t,point x 0)).2
    rw [w.agrees _ (sub ht)]
    rcases Perko.Chart.half_plane (c := Saddle.chart p) L with h | h
    · exact h t
    have hi : (L.z 0).2 < 0 := h 0
    rw [w.begins] at hi
    exact (v.upper.not_gt hi).elim
  · intro t ht
    have h₁ := (continuous_snd.tendsto (t,point x 0)).eventually w.ode
    have h₂ := (continuous_fst.tendsto (t,point x 0)).eventually
      (isOpen_Ioo.mem_nhds (w.in_range (sub ht)))
    filter_upwards [h₁,h₂] with u hu hv
    exact hu.2 _ hv

structure Crossing (w : Window v L) where
  s : ℝ
  positive : 0 < s
  before : s < v.T
  moves : 0 < (p.field.eval (L.z s)).2
  τ : Input → ℝ
  time_eq : τ (point x 0) = s
  smooth : ContDiffAt ℝ 2 τ (point x 0)
  hits : ∀ᶠ u in 𝓝 (point x 0), (w.flow (τ u,u)).2 = p.A

theorem crossing (hp : p.admissible) : Nonempty (Crossing w) := by
  obtain ⟨_,s,hs,h₁,h₂⟩ := v.passage hp w.period w.begins
  have ht : s ∈ Icc 0 (3*v.T) := ⟨hs.1.le,by linarith [hs.1,hs.2]⟩
  let u := point x 0
  let f := fun z : Input × ℝ => (w.flow (z.2,z.1)).2
  have hf : ContDiffAt ℝ 2 f (u,s) :=
    ((w.smooth _ ht).comp (u,s) (contDiffAt_snd.prodMk contDiffAt_fst)).snd
  have h₀ : f (u,s) = p.A := by simp only [f,u,w.agrees _ ht,h₁]
  have hd : HasDerivAt (fun t => f (u,t)) (fderiv ℝ f (u,s) (0,1)) s :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
  have hu := w.ode.self_of_nhds.2 _ (w.in_range ht)
  rw [show p.vary (point x 0).2 = p from p.vary_zero,w.agrees _ ht] at hu
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := w.flow (s,u))).comp_hasDerivAt s hu
  have hn : fderiv ℝ f (u,s) (0,1) ≠ 0 := (hd.unique hv).symm ▸ h₂.ne'
  have hi : (fderiv ℝ f (u,s) ∘L .inr ℝ Input ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn),?_⟩
    ext
    simp
  have hr : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨⟨s,hs.1,hs.2,h₂,hf.implicitFunction hr hi,hf.implicitFunction_apply_self hr hi,
    hf.contDiffAt_implicitFunction hr hi,?_⟩⟩
  exact (hf.eventually_apply_implicitFunction hr hi).mono (fun _ h => h.trans h₀)

namespace Crossing

variable {w} (c : Crossing w)

def maps : Maps where
  z z := w.flow (z.1+c.τ z.2,z.2)
  time u := v.time u + c.τ (next D u) - c.τ u
  sec u := w.flow (c.τ u,u)

theorem time : c.maps.time (point x 0) = v.T := by
  simp only [maps,v.fixed,add_sub_cancel_right]
  rfl

theorem near_time : ∀ᶠ u in 𝓝 (point x 0), c.τ u ∈ Ioo 0 v.T := by
  have he : c.τ (point x 0) ∈ Ioo 0 v.T := by rw [c.time_eq]; exact ⟨c.positive,c.before⟩
  exact c.smooth.continuousAt.eventually (isOpen_Ioo.mem_nhds he)

theorem add_mem {t : ℝ} (ht : t ∈ Icc 0 v.T) : t+c.s ∈ Icc 0 (3*v.T) := by
  constructor <;> linarith [ht.1,ht.2,c.positive,c.before]

theorem mem : c.s ∈ Icc 0 (3*v.T) := ⟨c.positive.le,by linarith [c.before,c.positive]⟩

theorem run {t : ℝ} (ht : t ∈ Icc 0 v.T) :
    c.maps.run (point x 0) t = L.z (t+c.s) := by
  simp only [Maps.run,maps,c.time_eq,w.agrees _ (c.add_mem ht)]

theorem start : c.maps.sec (point x 0) = L.z c.s := by
  simp only [maps,c.time_eq,w.agrees _ c.mem]

theorem chart : ContDiffAt ℝ 2 c.maps.sec (point x 0) := by
  have hs := w.smooth _ c.mem
  rw [←c.time_eq] at hs
  exact hs.comp (f := fun u => (c.τ u,u)) (point x 0) (c.smooth.prodMk contDiffAt_id)

theorem dtime : ContDiffAt ℝ 1 c.maps.time (point x 0) := by
  have hc : ContDiffAt ℝ 1 c.τ (point x 0) := c.smooth.of_le (by norm_num)
  have hd : ContDiffAt ℝ 1 c.τ (next D (point x 0)) := by rwa [v.fixed]
  exact (v.time_smooth.add (hd.comp _ (v.next_smooth.of_le (by norm_num)))).sub hc

theorem returns : ∀ᶠ u in 𝓝 (point x 0), c.maps.z (c.maps.time u,u) = c.maps.sec (next D u) := by
  filter_upwards [w.ode,v.next_lim.eventually w.ode,w.returns,time_near (v := v),
    v.next_lim.eventually c.near_time] with u hu hv hh ht hs
  have hd (a : ℝ) (ha : a ∈ Icc 0 (c.τ (next D u))) : a+v.time u ∈ Icc 0 (3*v.T) := by
    constructor <;> linarith [ha.1,ha.2,ht.1,ht.2,hs.2]
  have he (a : ℝ) (ha : a ∈ Icc 0 (c.τ (next D u))) : a ∈ Icc 0 (3*v.T) :=
    ⟨ha.1,by linarith [ha.2,hs.1,hs.2]⟩
  have h₀ : w.flow (0+v.time u,u) = w.flow (0,next D u) := by rw [zero_add,hh,hv.1]
  rw [next_snd] at hv
  have h := Field.segment_unique (a := 0) (b := c.τ (next D u))
    (f := fun t => w.flow (t+v.time u,u)) (g := fun t => w.flow (t,next D u))
    (fun t hh => (hu.2 _ (w.in_range (hd _ hh))).comp_add_const t (v.time u))
    (fun t hh => hv.2 _ (w.in_range (he _ hh))) h₀ ⟨hs.1.le,le_rfl⟩
  simpa only [maps,sub_add_cancel,add_comm (v.time u)] using h

theorem tangent : c.maps.tangent (point x 0) = w.maps.column (point x 0) radial c.s +
    fderiv ℝ c.τ (point x 0) radial • p.field.eval (L.z c.s) := by
  let u := point x 0
  have dr : HasDerivAt (fun y => point y 0) radial x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (0:Plane))
  have dh := (c.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x dr
  have dt := (c.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x dr
  have ds := ((w.smooth _ c.mem).differentiableAt (by norm_num)).hasFDerivAt
  have df := ds.comp_hasDerivAt_of_eq x (dt.prodMk dr) (by simp only [Function.comp_apply,c.time_eq])
  have he := dh.unique df
  have hr := ds.comp_hasDerivAt c.s ((hasDerivAt_id c.s).prodMk (hasDerivAt_const c.s u))
  have ha := w.ode.self_of_nhds.2 _ (w.in_range c.mem)
  have hh := hr.unique ha
  rw [show p.vary (point x 0).2 = p from p.vary_zero,w.agrees _ c.mem] at hh
  have ev (t : ℝ) : (t,radial) = (0,radial) + t • ((1,0) : ℝ × Input) := by simp
  rw [ev,map_add,map_smul,hh] at he
  exact he

theorem orientation (_hp : p.admissible) : 0 < c.maps.normal p (point x 0) := by
  have r := w.regular
  have h := r.homogeneous c.s ⟨c.positive.le,c.before.le⟩
  have he : w.maps.run (point x 0) c.s = L.z c.s := w.agrees _ c.mem
  have hf : p.vary (point x 0).2 = p := p.vary_zero
  rw [he,hf] at h
  have hm : wedge (p.field.eval (L.z c.s)) (w.maps.column (point x 0) radial c.s) < 0 :=
    neg_of_mul_neg_right (h.symm ▸ neg_neg_of_pos r.orientation) (Real.exp_pos _).le
  have hu (z y : Plane) (t : ℝ) : wedge z (y + t • z) = wedge z y := by simp [wedge]; ring
  rw [Maps.normal,hf,c.start,c.tangent,hu,neg_pos]
  exact hm

theorem regular (hp : p.admissible) : Regular c.maps p D (point x 0) := by
  have hc (t : ℝ) : ContDiffAt ℝ 2 (fun u : ℝ × Input => (u.1+c.τ u.2,u.2)) (t,point x 0) :=
    (contDiffAt_fst.add (c.smooth.comp (t,point x 0) contDiffAt_snd)).prodMk contDiffAt_snd
  refine ⟨by rw [c.time]; exact v.pos,c.chart,c.dtime,v.disp,?_,c.returns,c.orientation hp,?_,?_,?_⟩
  · exact Eventually.of_forall (fun u => by simp [maps])
  · intro t ht
    rw [c.time] at ht
    rw [c.run ht]
    exact (v.passage hp w.period w.begins).1 _
  · intro t ht
    rw [c.time] at ht
    have hh := w.smooth _ (c.add_mem ht)
    rw [←c.time_eq] at hh
    exact hh.comp (f := fun u : ℝ × Input => (u.1+c.τ u.2,u.2)) _ (hc _)
  · intro t ht
    rw [c.time] at ht
    have h₁ := (continuous_snd.tendsto (t,point x 0)).eventually w.ode
    have h₂ : t+c.τ (point x 0) ∈ Ioo (-w.δ) (3*v.T+w.δ) := by rw [c.time_eq]; exact w.in_range (c.add_mem ht)
    have h₃ := (hc t).continuousAt.fst.eventually (isOpen_Ioo.mem_nhds h₂)
    filter_upwards [h₁,h₃] with u hu hv
    exact (hu.2 _ hv).comp_add_const u.1 (c.τ u.2)

theorem ascending (hp : p.admissible) : Ascending ((c.regular hp).path v.root) := by
  let h := (c.regular hp).path v.root
  have h₀ : h.z 0 = L.z c.s := ((c.regular hp).start_eq v.root).trans c.start
  have ht : h.T = v.T := c.time
  refine ⟨?_,?_,?_⟩
  · change (h.z 0).2 = p.A
    rw [h₀,←c.start]
    exact c.hits.self_of_nhds
  · change 0 < ((shift p 0).field.eval (h.z 0)).2
    rw [h₀,shift_zero]
    exact c.moves
  intro t hs he
  change t ∈ Ioo 0 h.T at hs
  rw [ht] at hs
  have hf : L.z (t+c.s) = L.z c.s := (c.run (Ioo_subset_Icc_self hs)).symm.trans (he.trans h₀)
  have hper := L.period_of_hit hf
  rw [add_sub_cancel_right] at hper
  exact v.first L.z w.begins (fun t _ => L.ode t) _ hs (by simpa using hper 0)

def onSection (hp : p.admissible) : OnSection p D x where
  maps := c.maps
  regular := c.regular hp
  root := v.root
  ascending := c.ascending hp
  horizontal := by
    have hc : ContinuousAt (fun u : Plane => point u.1 u.2) (x,0) := by unfold point; fun_prop
    exact hc.eventually c.hits

theorem original (hp : p.admissible) :
    ∃ s ∈ Icc 0 (c.onSection hp).path.T, (c.onSection hp).path.z s = v.start := by
  have he : (c.onSection hp).path.T = v.T := c.time
  have hs : v.T-c.s ∈ Icc 0 v.T := ⟨sub_nonneg.mpr c.before.le,sub_le_self _ c.positive.le⟩
  refine ⟨_,by rw [he]; exact hs,?_⟩
  change c.maps.run (point x 0) (v.T-c.s) = _
  rw [c.run hs,sub_add_cancel,←w.period]
  simpa only [zero_add] using (L.per 0).trans w.begins

end Crossing
end Window

/-- Preserve the parameter and displacement and move the section to
the ascending crossing. The previous launch remains on the tour. -/
theorem transfer (hp : p.admissible) :
    ∃ u : OnSection p D x, ∃ t ∈ Icc 0 u.path.T, u.path.z t = v.start := by
  obtain ⟨L,hT,he⟩ := v.loop
  obtain ⟨w⟩ := v.window hT he
  obtain ⟨c⟩ := w.crossing hp
  exact ⟨c.onSection hp,c.original hp⟩

end Germ

namespace Ascending

variable {h k : Trajectory (shift p 0)} (u : Ascending h) (v : Ascending k)

include u v in
private theorem same (he : h.x 0 = k.x 0) : h.T = k.T ∧ EqOn h.z k.z (Icc 0 k.T) := by
  have hz : h.z 0 = k.z 0 := Prod.ext he (u.starts.trans v.starts.symm)
  have aux {h k : Trajectory (shift p 0)} (v : Ascending k) (he : h.z 0 = k.z 0) : k.T ≤ h.T := by
    by_contra! hn
    have ht := Field.segment_unique h.solution
      (fun t hh => k.solution _ (Icc_subset_Icc_right hn.le hh)) he ⟨h.pos.le,le_rfl⟩
    exact v.first _ ⟨h.pos,hn⟩ (ht.symm.trans (h.closed.trans he))
  have ht := (aux u hz.symm).antisymm (aux v hz)
  exact ⟨ht,Field.segment_unique (fun t hh => h.solution t (ht.symm ▸ hh)) k.solution hz⟩

include u v in
theorem order_at (hp : p.admissible) {s t : ℝ} (hs : s ∈ Icc 0 h.T) (ht : t ∈ Icc 0 k.T)
    (hy : h.y s = k.y t) (hq : 0 < h.Q s) (hv : h.x s < k.x t) : h.x 0 < k.x 0 := by
  have hb : (shift p 0).admissible := by simpa using hp
  have hspeed : h.Q s < k.Q t := by
    rw [Exterior.Q_eq,Exterior.Q_eq,hy]
    exact add_lt_add_left (mul_lt_mul_of_pos_right hv (k.upper t ht)) _
  obtain ⟨a⟩ := u.lap hb
  obtain ⟨b⟩ := v.lap hb
  rcases lt_trichotomy (h.x 0) (k.x 0) with he|he|he
  · exact he
  · obtain ⟨hp,hh⟩ := u.same v he
    have hu : s ∈ Icc 0 k.T := hp ▸ hs
    have he₁ : h.Q s = k.Q s := congrArg (fun z => ((shift p 0).field.eval z).2) (hh hu)
    have he₂ : h.y s = k.y s := congrArg Prod.snd (hh hu)
    rw [he₁] at hq hspeed
    rw [he₂] at hy
    have up (r : ℝ) (hr : r ∈ Icc 0 k.T) (hq : 0 < k.Q r) : k.Q r = b.rising (k.y r) :=
      (b.sheets hr).resolve_right (fun he => hq.not_ge (he.symm ▸ b.down_nonpos (b.range hr)))
    have hq' := hq.trans hspeed
    rw [up s hu hq,up t ht hq',hy] at hspeed
    exact (lt_irrefl _ hspeed).elim
  · have hu := b.same_faster a he t ht s hs hy.symm
    exact (hspeed.not_ge (sub_pos.mp (pos_of_mul_pos_right hu hq.le)).le).elim

end Ascending

theorem moments_of_germs {L R : ℝ} (hp : p.admissible)
    (G : ∀ x, Neutral (slice D 0) L R x → Germ p D x)
    (pos : ∀ x hx, 0 < (p.field.eval (G x hx).start).2)
    (ordered : ∀ x y hx hy, x < y →
      (G x hx).start.2 = (G y hy).start.2 ∧ (G x hx).start.1 < (G y hy).start.1) :
    Moments D p L R := by
  choose U t hr he using fun x hx => (G x hx).transfer hp
  apply moments_of_ascending hp U
  intro x y hx hy hxy
  obtain ⟨h₁,h₂⟩ := ordered x y hx hy hxy
  let a := (U x hx).path
  let b := (U y hy).path
  have ex : a.z (t x hx) = (G x hx).start := he x hx
  have ey : b.z (t y hy) = (G y hy).start := he y hy
  have hq : 0 < a.Q (t x hx) := by rw [Trajectory.Q,ex,shift_zero]; exact pos x hx
  have ht : a.y (t x hx) = b.y (t y hy) := by simp only [Trajectory.y,ex,ey]; exact h₁
  have hu : a.x (t x hx) < b.x (t y hy) := by simp only [Trajectory.x,ex,ey]; exact h₂
  exact (U x hx).ascending.order_at (U y hy).ascending hp (hr x hx) (hr y hy) ht hq hu

end
end FourCycles.Variation
