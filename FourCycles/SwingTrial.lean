module

public import FourCycles.SwingFamily
public import FourCycles.MeasuredVariation

@[expose] public section

/-!
# Response of an analytic mechanical swing

The multiplier is positive by ordering and local invertibility
of the opposite swing. Its negative logarithm supplies the
signed clock of the measured trajectory.
-/

namespace FourCycles.Shooting
open Set Filter Response
open scoped Topology ContDiff
noncomputable section

variable {a b : ℝ → ℝ} {E H : ℝ} {test : ℝ → Prop}

def clock (a b : ℝ → ℝ) (E : ℝ) := -Real.log (deriv (output a b) E)

structure Data (a b : ℝ → ℝ) (E h : ℝ) (test : ℝ → Prop := fun x => 0 < x) where
  v : Traversal (output a b) (clock a b) E test
  height : v.h = h
  drag : v.a = a
  force : v.b = b
  stop : DX v.Y (E,v.out v.h) = 0
  peak : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0
  simple : DX v.V (E,v.out v.h) ≠ 0
  restoring : b h < 0

def Data.curve {h : ℝ} (d : Data a b E h) : Order.Varying (clock a b E) :=
  d.v.varying d.stop d.peak d.simple

namespace Voyage
variable (v : Voyage a b E H)

def out (x : ℝ) := v.A.x (projIcc 0 v.h v.height.le x)
def ret (x : ℝ) := v.B.x (projIcc 0 v.h v.height.le x)

theorem out_eq {x : ℝ} (hx : x ∈ Icc 0 v.h) : v.out x = v.A.x x := by rw [out,projIcc_of_mem _ hx]
theorem ret_eq {x : ℝ} (hx : x ∈ Icc 0 v.h) : v.ret x = v.B.x x := by rw [ret,projIcc_of_mem _ hx]

theorem out_in {x : ℝ} (hx : x ∈ Icc 0 v.h) : v.out x ∈ Icc 0 v.T := by
  rw [v.out_eq hx]; exact Icc_subset_Icc_right v.middle.2.le (v.A.closed hx)
theorem ret_in {x : ℝ} (hx : x ∈ Icc 0 v.h) : v.ret x ∈ Icc 0 v.T := by
  rw [v.ret_eq hx]; exact Icc_subset_Icc_left v.middle.1.le (v.B.closed hx)

theorem out_c : Continuous v.out := v.A.cont.comp_continuous
  (continuous_subtype_val.comp continuous_projIcc) (fun s => (projIcc _ _ _ s).property)
theorem ret_c : Continuous v.ret := v.B.cont.comp_continuous
  (continuous_subtype_val.comp continuous_projIcc) (fun s => (projIcc _ _ _ s).property)

end Voyage

namespace Run
variable {v : Voyage a b E H} (w : Run a (fun _ => b) (0,E) v) {t : ℝ}

def y (q : Plane) := w.x ((0,q.1),q.2)
def V (q : Plane) := w.n ((0,q.1),q.2)

theorem refY (ht : t ∈ Icc 0 v.T) : w.y (E,t) = v.X t := congrArg Prod.fst (w.ref t ht)
theorem refU (ht : t ∈ Icc 0 v.T) : w.V (E,t) = v.V t := congrArg Prod.snd (w.ref t ht)

theorem law (ht : t ∈ Icc 0 v.T) :
    ∀ᶠ q in 𝓝 (E,t), HasDerivAt (fun t => w.y (q.1,t)) (w.V q) q.2 ∧
      HasDerivAt (fun t => w.V (q.1,t)) (b (w.y q)-a (w.y q)*w.V q) q.2 := by
  have hc : ContinuousAt (fun q : Plane => (((0:ℝ),q.1),q.2)) (E,t) := by fun_prop
  filter_upwards [hc.tendsto.eventually (w.ode _ ht)] with q hq
  exact ⟨hq.fst,hq.snd⟩

theorem kinetic (ht : t ∈ Icc 0 v.T) : Kinetic w.y w.V a b (E,t) := by
  have hc : ContDiffAt ℝ ω (fun q : Plane => (((0:ℝ),q.1),q.2)) (E,t) := by fun_prop
  have hz := (w.smooth t ht).comp (E,t) hc
  have h₁ : ContDiffAt ℝ ω w.y (E,t) := hz.fst
  have h₂ : ContDiffAt ℝ ω w.V (E,t) := hz.snd
  refine ⟨h₁,h₂,?_⟩
  filter_upwards [w.law ht,h₁.eventually (by simp),h₂.eventually (by simp)] with q h hd hv
  have hu : ContDiffAt ℝ ω (energy w.V) q := (hv.pow 2).div_const 2
  rw [(derivative_DX hu).unique ((h.2.pow 2).div_const 2),(derivative_DX hd).unique h.1]
  ring

theorem rate_eq (ht : t ∈ Icc 0 v.T) : DX w.y (E,t) = v.V t :=
  ((derivative_DX (w.kinetic ht).position).unique (w.law ht).self_of_nhds.1).trans (w.refU ht)

theorem peak : DX w.y (E,v.c) = 0 ∧ iteratedDeriv 2 (fun t => w.y (E,t)) v.c < 0 ∧
    DX w.V (E,v.c) ≠ 0 := by
  have ht := Ioo_subset_Icc_self v.middle
  have hd := (w.law ht).self_of_nhds.2
  rw [w.refY ht,w.refU ht,show v.V v.c = 0 from v.peak,mul_zero,sub_zero] at hd
  have he : deriv (fun t => w.y (E,t)) =ᶠ[𝓝 v.c] (fun t => w.V (E,t)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (w.law ht)] with t h
    exact h.1.deriv
  refine ⟨(w.rate_eq ht).trans v.peak,?_,?_⟩
  · rw [iteratedDeriv_succ' (n := 1),iteratedDeriv_one,(hd.congr_of_eventuallyEq he).deriv]
    exact v.turn
  rw [(derivative_DX (w.kinetic ht).velocity).unique hd]
  exact v.turn.ne

end Run

namespace Swing
variable (w : Swing a b E H) (ha : ∀ x ∈ Icc 0 w.h, ContDiffAt ℝ ω a x)
    (hb : ∀ x ∈ Icc 0 w.h, ContDiffAt ℝ ω b x)
include w ha hb

theorem clock_smooth : ContDiffAt ℝ ω (Shooting.clock a b) E :=
  ((((w.regular ha hb).1.derivWithin le_top).log (w.slope ha hb).ne').neg)

theorem multiplier : deriv (Shooting.output a b) =ᶠ[𝓝 E] fun x => Real.exp (-Shooting.clock a b x) := by
  have hc : ContDiffAt ℝ ω (deriv (Shooting.output a b)) E := (w.regular ha hb).1.derivWithin le_top
  filter_upwards [hc.continuousAt.eventually_const_lt (w.slope ha hb)] with x hx
  rw [Shooting.clock,neg_neg,Real.exp_log hx]

theorem measured_run (hd : ∀ x ∈ Ioc 0 w.h, test (a x)) {v : Voyage a b E H}
    (hv : v.h = w.h) (u : Run a (fun _ => b) (0,E) v) :
    ∃ d : Data a b E w.h test, d.v.Y = u.y ∧ d.v.V = u.V ∧ d.v.out = v.out ∧ d.v.ret = v.ret := by
  have hs : Smooth a (fun _ => b) 0 v.h := by rw [hv]; exact Smooth.const ha hb
  obtain ⟨z⟩ := u.events
  let T := fun x => z.R (0,x)
  have hc : ContinuousAt T E := z.hr.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hi : ContinuousAt (fun x : ℝ => ((0:ℝ),x)) E := continuousAt_const.prodMk continuousAt_id
  have hl : ∀ᶠ x in 𝓝 E, u.y (x,0)=0 ∧ energy u.V (x,0) = id x := by
    filter_upwards [hi.tendsto.eventually u.launch,eventually_gt_nhds w.positive.1] with x hx hp
    change (u.z ((0,x),0)).1=0 ∧ (u.z ((0,x),0)).2^2/2 = x
    rw [hx]
    exact ⟨rfl,by dsimp only; linarith only [speed_sq hp.le]⟩
  have hr : ∀ᶠ x in 𝓝 E, u.y (x,T x)=0 ∧ energy u.V (x,T x) = Shooting.output a b x := by
    filter_upwards [hi.tendsto.eventually z.stop,hi.tendsto.eventually (z.agrees hs)] with x hx he
    exact ⟨hx,he.symm⟩
  have ho (x : ℝ) (hx : x ∈ Icc 0 v.h) : u.y (E,v.out x) = x := by
    rw [u.refY (v.out_in hx),v.out_eq hx,v.A.right _ hx]
  have he (x : ℝ) (hx : x ∈ Icc 0 v.h) : u.y (E,v.ret x) = x := by
    rw [u.refY (v.ret_in hx),v.ret_eq hx,v.B.right _ hx]
  have hp (x : ℝ) (hx : x ∈ Ico 0 v.h) : 0 < u.V (E,v.out x) ∧ DX u.y (E,v.out x) ≠ 0 := by
    have ht := v.out_in (Ico_subset_Icc_self hx)
    rw [u.refU ht,u.rate_eq ht,v.out_eq (Ico_subset_Icc_self hx)]
    exact ⟨v.A_pos hx,(v.A_pos hx).ne'⟩
  have hn (x : ℝ) (hx : x ∈ Ico 0 v.h) : u.V (E,v.ret x) < 0 ∧ DX u.y (E,v.ret x) ≠ 0 := by
    have ht := v.ret_in (Ico_subset_Icc_self hx)
    rw [u.refU ht,u.rate_eq ht,v.ret_eq (Ico_subset_Icc_self hx)]
    exact ⟨v.B_neg hx,(v.B_neg hx).ne⟩
  have h₀ := left_mem_Icc.mpr v.height.le
  have h₁ := right_mem_Icc.mpr v.height.le
  have h₂ := left_mem_Ico.mpr v.height
  have hf : v.out v.h = v.c := (v.out_eq h₁).trans v.A₁
  have hg : v.ret v.h = v.c := (v.ret_eq h₁).trans v.B₁
  let y : Traversal (Shooting.output a b) (Shooting.clock a b) E test := {
    Y := u.y
    V := u.V
    a := a
    b := b
    h := v.h
    pos := v.height
    damping := by rw [hv]; exact hd
    ca := by rw [hv]; exact ha
    cb := by rw [hv]; exact hb
    out := v.out
    ret := v.ret
    co := fun _ _ => v.out_c.continuousAt
    cr := fun _ _ => v.ret_c.continuousAt
    ko := fun _ hx => u.kinetic (v.out_in hx)
    kr := fun _ hx => u.kinetic (v.ret_in hx)
    yo := ho
    yr := he
    vo := hp
    vr := hn
    turn := hf.trans hg.symm
    rest := by rw [hf,u.refU (Ioo_subset_Icc_self v.middle)]; exact v.peak
    initial := atRow_event (τ := fun _ => 0) (u.kinetic (v.out_in h₀)).position (ho _ h₀) (hp _ h₂).2
      v.out_c.continuousAt continuousAt_const ((v.out_eq h₀).trans v.A₀).symm hl
    final := atRow_event (u.kinetic (v.ret_in h₀)).position (he _ h₀) (hn _ h₂).2 v.ret_c.continuousAt
      hc (z.finish.trans ((v.ret_eq h₀).trans v.B₀).symm) hr
    duration := (w.clock_smooth ha hb).of_le le_top
    multiplier := w.multiplier ha hb }
  have ht := u.peak
  rw [←hf] at ht
  exact ⟨⟨y,hv,rfl,rfl,ht.1,ht.2.1,ht.2.2,w.turn⟩,rfl,rfl,rfl,rfl⟩

theorem measured (hd : ∀ x ∈ Ioc 0 w.h, test (a x)) : Nonempty (Data a b E w.h test) := by
  obtain ⟨v,hv⟩ := w.voyage
  change v.h = w.h at hv
  have hs : Smooth a (fun _ => b) 0 v.h := by rw [hv]; exact Smooth.const ha hb
  obtain ⟨u⟩ := Voyage.run (p := (0,E)) (b := fun _ => b) v hs
  obtain ⟨d,_⟩ := w.measured_run ha hb hd hv u
  exact ⟨d⟩

end Swing

end
end FourCycles.Shooting
