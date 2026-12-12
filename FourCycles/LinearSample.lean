module

public import FourCycles.LinearClock

@[expose] public section

/-!
# Realizing the constant-input clock by analytic traversals

The section label is total duration. Local inversion of the
launch energy gives precisely the two-variable variation family
used for the measured responses and the cubic test.
-/

noncomputable section
namespace FourCycles.Slide.Linear.Roots

open Set Filter DoubleParams Response
open scoped Topology ContDiff
variable {μ t x s : ℝ} {r : Roots μ}
namespace Peak
variable (d : r.Peak t)

def A : Pullback (r.X t) 0 d.c 0 d.height :=
  (Pullback.of_mono d.mem.1.le (fun x _ => (r.Xd t x).continuousAt.continuousWithinAt)
    d.rise (r.launch t).1 rfl).some
def B : Pullback (r.X t) d.c t 0 d.height :=
  (Pullback.of_anti d.mem.2.le (fun x _ => (r.Xd t x).continuousAt.continuousWithinAt)
    d.fall rfl (r.back d.time).1).some

def out (x : ℝ) := d.A.x (projIcc 0 d.height d.height_pos.le x)
def ret (x : ℝ) := d.B.x (projIcc 0 d.height d.height_pos.le x)
theorem out_c : Continuous d.out := d.A.cont.comp_continuous
  (continuous_subtype_val.comp continuous_projIcc) (fun x => (projIcc _ _ _ x).property)
theorem ret_c : Continuous d.ret := d.B.cont.comp_continuous
  (continuous_subtype_val.comp continuous_projIcc) (fun x => (projIcc _ _ _ x).property)

theorem out_eq (hx : x ∈ Icc 0 d.height) : d.out x = d.A.x x := by rw [out,projIcc_of_mem _ hx]
theorem ret_eq (hx : x ∈ Icc 0 d.height) : d.ret x = d.B.x x := by rw [ret,projIcc_of_mem _ hx]

theorem initial : d.out 0=0 := by
  rw [d.out_eq (left_mem_Icc.mpr d.height_pos.le)]
  have h := d.A.left 0 (left_mem_Icc.mpr d.mem.1.le)
  rwa [(r.launch t).1] at h

theorem final : d.ret 0=t := by
  rw [d.ret_eq (left_mem_Icc.mpr d.height_pos.le)]
  have h := d.B.left t (right_mem_Icc.mpr d.mem.2.le)
  rwa [(r.back d.time).1] at h

theorem turnO : d.out d.height=d.c :=
  (d.out_eq (right_mem_Icc.mpr d.height_pos.le)).trans (d.A.left d.c (right_mem_Icc.mpr d.mem.1.le))
theorem turnR : d.ret d.height=d.c :=
  (d.ret_eq (right_mem_Icc.mpr d.height_pos.le)).trans (d.B.left d.c (left_mem_Icc.mpr d.mem.2.le))

theorem rightO (hx : x ∈ Icc 0 d.height) : r.X t (d.out x)=x := by rw [d.out_eq hx,d.A.right x hx]
theorem rightR (hx : x ∈ Icc 0 d.height) : r.X t (d.ret x)=x := by rw [d.ret_eq hx,d.B.right x hx]

theorem positive (hx : x ∈ Ico 0 d.height) : 0 < r.W t (d.out x) := by
  rcases hx.1.eq_or_lt with rfl|hp
  · rw [d.initial,(r.launch t).2]; exact r.ppos d.time
  rw [d.out_eq (Ico_subset_Icc_self hx)]
  exact d.pos (Ioo_subset_Ico_self (d.A.interior ⟨hp,hx.2⟩))

theorem negative (hx : x ∈ Ico 0 d.height) : r.W t (d.ret x) < 0 := by
  rcases hx.1.eq_or_lt with rfl|hp
  · rw [d.final,(r.back d.time).2]; exact neg_neg_of_pos (r.npos d.time)
  rw [d.ret_eq (Ico_subset_Icc_self hx)]
  exact d.neg (d.B.interior ⟨hp,hx.2⟩).1

def ix := (r.regular d.time).exists_local.some

def Y (q : Plane) := r.X (d.ix.i q.1) q.2
def U (q : Plane) := r.W (d.ix.i q.1) q.2

theorem Y_eq (s : ℝ) : d.Y (r.graph.E t,s)=r.X t s := by unfold Y; rw [d.ix.value]
theorem U_eq (s : ℝ) : d.U (r.graph.E t,s)=r.W t s := by unfold U; rw [d.ix.value]

theorem smooth (s : ℝ) : ContDiffAt ℝ ω d.Y (r.graph.E t,s) ∧ ContDiffAt ℝ ω d.U (r.graph.E t,s) := by
  let q : Plane := (r.graph.E t,s)
  have hi : ContDiffAt ℝ ω (r.p ∘ d.ix.i) (r.graph.E t) :=
    (r.smoothp (d.ix.value.symm ▸ d.time)).comp _ d.ix.smooth.contDiffAt
  have hp : ContDiffAt ℝ ω (fun z : Plane => r.p (d.ix.i z.1)) q := hi.comp q contDiffAt_fst
  have hk : ContDiffAt ℝ ω (fun z : Plane => r.K z.2) q := (r.smoothK _).comp q contDiffAt_snd
  have hl : ContDiffAt ℝ ω (fun z : Plane => r.L z.2) q := (r.smoothL _).comp q contDiffAt_snd
  have hu : ContDiffAt ℝ ω (fun z : Plane => r.U z.2) q := (r.smoothU _).comp q contDiffAt_snd
  exact ⟨(hp.mul hk).sub hl,(hp.mul hu).sub hk⟩

theorem kinetic (s : ℝ) : Kinetic d.Y d.U drag (pull μ) (r.graph.E t,s) := by
  obtain ⟨hY,hV⟩ := d.smooth s
  refine ⟨hY,hV,?_⟩
  filter_upwards [hY.eventually (by simp),hV.eventually (by simp)] with q hY hV
  have hx : DX d.Y q=d.U q := (derivative_DX hY).unique (r.Xd (d.ix.i q.1) q.2)
  have hv : HasDerivAt (fun u => d.U (q.1,u)) (pull μ (d.Y q)-d.U q) q.2 :=
    (r.Wd (d.ix.i q.1) q.2).congr_deriv (r.acceleration _ _)
  have hk : ContDiffAt ℝ ω (Response.energy d.U) q := (hV.pow 2).div_const 2
  rw [hx,drag,one_mul,(derivative_DX hk).unique ((hv.pow 2).div_const 2)]
  simp only [Prod.mk.eta]
  ring

theorem DX_eq (s : ℝ) : DX d.Y (r.graph.E t,s)=r.W t s := by
  have h : (fun u => d.Y (r.graph.E t,u))=r.X t := funext d.Y_eq
  exact (derivative_DX (d.smooth s).1).unique (h.symm ▸ r.Xd t s)

theorem DDU : DX d.U (r.graph.E t,d.c)=r.p t*r.V d.c-r.U d.c := by
  have h : (fun u => d.U (r.graph.E t,u))=r.W t := funext d.U_eq
  exact (derivative_DX (d.smooth _).2).unique (h.symm ▸ r.Wd t d.c)

theorem DDX : iteratedDeriv 2 (fun u => d.Y (r.graph.E t,u)) d.c < 0 := by
  rw [show (fun u => d.Y (r.graph.E t,u))=r.X t from funext d.Y_eq,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one,show deriv (r.X t)=r.W t from funext (fun u => (r.Xd t u).deriv),
    (r.Wd t d.c).deriv]
  exact d.stop

theorem near : ∀ᶠ u in 𝓝 (r.graph.E t), 0 < d.ix.i u := by
  have h : 0 < d.ix.i (r.graph.E t) := d.ix.value.symm ▸ d.time
  exact d.ix.smooth.continuousAt.eventually_const_lt h

theorem init : ∀ᶠ u in 𝓝 (r.graph.E t), d.Y (u,0)=0 ∧ Response.energy d.U (u,0)=id u := by
  filter_upwards [d.ix.right] with x hx
  have he := r.launch (d.ix.i x)
  exact ⟨he.1,(congrArg (fun v => v^2/2) he.2).trans hx⟩

theorem end_eq : ∀ᶠ u in 𝓝 (r.graph.E t),
    d.Y (u,d.ix.i u)=0 ∧ Response.energy d.U (u,d.ix.i u)=d.ix.M u := by
  filter_upwards [d.near] with x hx
  have he := r.back hx
  refine ⟨he.1,?_⟩
  change r.W (d.ix.i x) (d.ix.i x)^2/2=r.n (d.ix.i x)^2/2
  rw [he.2,neg_sq]

def physical : Traversal d.ix.M d.ix.τ (r.graph.E t) where
  Y := d.Y
  V := d.U
  a := drag
  b := pull μ
  h := d.height
  pos := d.height_pos
  damping := fun _ _ => zero_lt_one
  ca := fun _ _ => contDiffAt_const
  cb := fun _ _ => by unfold pull; fun_prop
  out := d.out
  ret := d.ret
  co := fun _ _ => d.out_c.continuousAt
  cr := fun _ _ => d.ret_c.continuousAt
  ko := fun _ _ => d.kinetic _
  kr := fun _ _ => d.kinetic _
  yo := fun _ h => (d.Y_eq _).trans (d.rightO h)
  yr := fun _ h => (d.Y_eq _).trans (d.rightR h)
  vo := fun _ h => ⟨(d.positive h).trans_eq (d.U_eq _).symm,(d.DX_eq _).trans_ne (d.positive h).ne'⟩
  vr := fun _ h => ⟨(d.U_eq _).trans_lt (d.negative h),(d.DX_eq _).trans_ne (d.negative h).ne⟩
  turn := d.turnO.trans d.turnR.symm
  rest := by rw [d.U_eq,d.turnO,d.zero]
  initial := atRow_event (τ := fun _ => 0) (d.smooth _).1
    ((d.Y_eq _).trans (d.rightO (left_mem_Icc.mpr d.height_pos.le)))
    ((d.DX_eq _).trans_ne (d.positive (left_mem_Ico.mpr d.height_pos)).ne') d.out_c.continuousAt
    continuousAt_const d.initial.symm d.init
  final := atRow_event (d.smooth _).1 ((d.Y_eq _).trans (d.rightR (left_mem_Icc.mpr d.height_pos.le)))
    ((d.DX_eq _).trans_ne (d.negative (left_mem_Ico.mpr d.height_pos)).ne) d.ret_c.continuousAt
    d.ix.smooth.continuousAt (d.ix.value.trans d.final.symm) d.end_eq
  duration := (d.ix.analytic (r.regular d.time)).2.contDiffAt
  multiplier := d.ix.energy (r.regular d.time)

def continued : d.physical.Continuation := (d.physical.continuation
  (by change DX d.Y (r.graph.E t,d.out d.height)=0; rw [d.turnO,d.DX_eq,d.zero])
  (by change iteratedDeriv 2 (fun s => d.Y (r.graph.E t,s)) (d.out d.height)<0; rw [d.turnO]; exact d.DDX)
  (by change DX d.U (r.graph.E t,d.out d.height)≠0; rw [d.turnO,d.DDU]; exact d.stop.ne)).some

def fold : d.physical.Folding where
  H := id
  W := fun x => 1+μ*x
  S := fun _ => μ
  origin := rfl
  height := fun x _ => hasDerivAt_id x
  folded := by intro x hx; change -(-(1+μ*x))/1=1+μ*x; ring
  slope := fun x _ => (((hasDerivAt_id' x).const_mul μ).const_add 1).congr_deriv (mul_one _)

theorem clock_eq : t=d.ix.τ (r.graph.E t) := (d.ix.τ_eq.trans (r.duration d.time)).symm

def sample : Sample r.graph t t where
  regular := r.regular d.time
  i := d.ix
  arc := d.continued.excursion
  wave := d.continued.observed d.fold d.clock_eq
  τ := rfl
  actual := Cubic.Ordinary.actual d.continued d.fold d.clock_eq

theorem fixed : Cubic.Ordinary.constant d.sample.wave.toCurve μ := fun _ h => d.sample.wave.value _ h

theorem reflected : Cubic.Reflected.Actual d.sample.arc d.sample.wave :=
  Cubic.Reflected.actual d.continued d.fold d.clock_eq

end Peak
variable (r)
def clock := Slide.clock r.graph.path id

theorem unit (hs : μ < 1/4) (ht : 0 < t) : Unit r.clock t := by
  let m := (r.peak ht).some
  let v := m.sample
  have hp := v.motion.self_of_nhds
  have he : r.graph.path.t =ᶠ[𝓝 t] id := (eventually_gt_nhds ht).mono fun _ h => r.duration h
  have h₁ := hp.time.unique ((hasDerivAt_id _).congr_of_eventuallyEq he)
  have hu : 0 < r.graph.path.u t := pos_of_mul_pos_right (h₁.symm ▸ zero_lt_one) hp.pos.le
  have hx := Cubic.Reflected.constant_zero m.fixed hs (right_mem_Ioc.mpr ht)
  rw [←m.sample.readings.1,Cubic.Strip.zZero_exp] at hx
  have hz : 0 < A t (r.graph.path.z t) := by
    apply A_pos hp.bounds.1 hp.bounds.2
    let X := Real.exp (t/2)
    have hX : 0 < X := Real.exp_pos _
    change r.graph.path.z t < (X-1)/(X+1) at hx
    rw [lt_div_iff₀ (by positivity)] at hx
    have he : e t=X⁻¹ := by rw [e,neg_div,Real.exp_neg]
    rw [he,inv_mul_lt_iff₀ hX]
    linarith only [hx]
  exact hp.unit (g := id) hu hz continuousAt_id he

theorem analytic (ht : 0 < t) : AnalyticAt ℝ r.clock.z t := by
  have hv : ∀ x ∈ Icc t t, Nonempty (Sample r.graph x (r.graph.duration x)) := by
    intro x hx
    have he := ht.trans_le hx.1
    rw [r.duration he]
    exact ⟨(r.peak he).some.sample⟩
  exact (interior_of_sample hv).value t ⟨le_rfl,le_rfl⟩

end FourCycles.Slide.Linear.Roots

namespace FourCycles.Slide
variable {μ : ℝ}

/-- Reflected affine comparison for any constant slope in the open
interval between the distinguished slope and the quarter slope. -/
theorem mirror_clock_exists (hl : 2/9 < μ) (hu : μ < 1/4) : ∃ w : Clock, MirrorClock w μ := by
  let r := Linear.roots hu
  refine ⟨r.clock,fun _ h => r.unit hu h,fun _ h => r.analytic h,?_⟩
  intro t ht
  let v := (r.peak ht).some
  exact ⟨r.graph,t,v.sample,⟨hl,hu,v.fixed⟩,v.sample.readings⟩

/-- The same trajectory supplies the ordinary affine edge below
the distinguished slope, including zero and negative slopes. -/
theorem affine_clock_exists (hl : μ < 2/9) : ∃ w : Clock, AffineClock w μ := by
  have hu : μ < 1/4 := by linarith only [hl]
  let r := Linear.roots hu
  refine ⟨r.clock,fun _ h => r.unit hu h,fun _ h => r.analytic h,?_⟩
  intro t ht
  let v := (r.peak ht).some
  exact ⟨r.graph,t,v.sample,⟨hl,v.fixed⟩,v.sample.readings⟩

end FourCycles.Slide
