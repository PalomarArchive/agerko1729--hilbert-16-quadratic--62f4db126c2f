module

public import FourCycles.SlideMove
public import FourCycles.SaddleFolding
public import FourCycles.RegularNests

@[expose] public section

/-!
# From the two monotone arcs of an orbit to four shots

Each physical leg is read in the chart with reversed time and
horizontal coordinate. Its logarithmic flux is the increment
of the divergence integral between the corresponding times.
-/

namespace FourCycles.Saddle.TwoArcs
open Set Slide
noncomputable section
variable {p : Params} {L : Loop p.field} (d : TwoArcs p L)
  {s : Response.Side (chart p).back} {a k t u : ℝ}

private def mirror (z : Plane) : Plane := (-z.1,z.2)

private theorem mirrored (z : Plane) : (chart p).back.field.eval (mirror z) =
    ((p.field.eval z).1,-(p.field.eval z).2) := by
  apply Prod.ext <;> dsimp [mirror,Perko.Chart.back,chart,Perko.Chart.field,Params.field,
    Field.eval,Poly.eval] <;> ring

private theorem mirror_trace (z : Plane) :
    (chart p).back.field.trace (mirror z)= -p.field.trace z := by
  dsimp [mirror,Perko.Chart.back,chart,Perko.Chart.field,Params.field,Field.trace,Poly.dx,Poly.dy]
  ring

theorem turning_position (ht : d.dy t=0) : L.z t=turn (chart p) (d.y t) := by
  refine Prod.ext ?_ rfl
  rw [d.dy_eq] at ht
  change (L.z t).1= -(p.A/(1+2*p.q))/d.y t
  apply (eq_div_iff (show d.y t ≠ 0 from (d.pos t).ne')).mpr
  unfold Params.t at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

private def J (t : ℝ) := ∫ u in d.a..t, d.trace u
private theorem J_d (t : ℝ) : HasDerivAt d.J (d.trace t) t :=
  intervalIntegral.integral_hasDerivAt_right (d.trace_cont.intervalIntegrable d.a t)
    d.trace_cont.aestronglyMeasurable.stronglyMeasurableAtFilter d.trace_cont.continuousAt

private theorem leg (hk : k^2=1) (hr : d.y t=s.y a) (h₀ : d.dy t=0) (he : d.y u=s.m)
    (hu : 0 < k*(t-u))
    (hs : ∀ x ∈ Ioc 0 (k*(t-u)), 0 < (s.m-d.y t)*(-k*d.dy (t-k*x))) :
    ∃ v : sideShot s k a, v.z v.d=mirror (L.z u) ∧ v.trace=d.J u-d.J t := by
  let X := fun x => t-k*x
  let z := fun x => mirror (L.z (X x))
  have hd (x : ℝ) : HasDerivAt X (-k) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).const_sub t
  have hf (x : ℝ) : HasDerivAt z ((oriented (chart p).back.field k).eval (z x)) x := by
    have h := (L.ode (X x)).scomp x (hd x)
    have h₁ : HasDerivAt (fun u => (L.z (X u)).1) (-k*(p.field.eval (L.z (X x))).1) x := h.fst
    have h₂ : HasDerivAt (fun u => (L.z (X u)).2) (-k*(p.field.eval (L.z (X x))).2) x := h.snd
    apply (h₁.neg.prodMk h₂).congr_deriv
    rw [orient_eval hk,show z x=mirror (L.z (X x)) from rfl,mirrored]
    apply Prod.ext <;> dsimp <;> ring
  have hst : X 0=t := by simp [X]
  have hend : X (k*(t-u))=u := by unfold X; linear_combination (u-t)*hk
  let v : sideShot s k a := {
    z := z
    d := k*(t-u)
    pos := hu
    ode := fun x _ => hf x
    start := by
      rw [show z 0=mirror (L.z (X 0)) from rfl,hst,d.turning_position h₀,hr]
      simp [mirror,turn,Perko.Chart.back,neg_div]
    endrow := by change d.y (X (k*(t-u)))=s.m; rwa [hend]
    forward := by
      intro x hx
      rw [orient_eval hk,show z x=mirror (L.z (X x)) from rfl,mirrored]
      change 0 < (s.m-s.y a)*(k*(-d.dy (X x)))
      rw [←hr,mul_neg,←neg_mul]
      exact hs x hx }
  have hv (x : ℝ) : (oriented (chart p).back.field k).trace (z x)=d.trace (X x)*(-k) := by
    rw [orient_trace hk,show z x=mirror (L.z (X x)) from rfl,mirror_trace]
    unfold trace; ring
  have hJ (x : ℝ) := (d.J_d (X x)).comp x (hd x)
  have hc : Continuous (fun x => d.trace (X x)*(-k)) :=
    (d.trace_cont.comp (by unfold X; fun_prop)).mul continuous_const
  refine ⟨v,by change mirror (L.z (X _))=_; rw [hend],?_⟩
  change (∫ x in 0..k*(t-u), (oriented (chart p).back.field k).trace (z x))=_
  simp_rw [hv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hJ x) (hc.intervalIntegrable _ _)]
  simp only [Function.comp_apply,hend,hst]

def high := d.hi-p.A
def low := p.A-d.lo

theorem high_row : (Measure.upper p).y d.high=d.hi := by change p.A+1*(d.hi-p.A)=_; ring
theorem low_row : (Measure.lower p).y d.low=d.lo := by change p.A+(-1)*(p.A-d.lo)=_; ring

theorem upper_return : Returning (Measure.upper p) d.high := by
  refine ⟨sub_pos.mpr d.middle.2,(d.pos d.a).trans d.middle.1,?_,?_⟩
  · rw [d.high_row]; exact d.pos _
  rw [d.high_row,Perko.Chart.back_force,chart_R,show (Measure.upper p).e=1 from rfl,one_mul]
  exact d.top

theorem lower_return : Returning (Measure.lower p) d.low := by
  refine ⟨sub_pos.mpr d.middle.1,(d.pos d.a).trans d.middle.1,?_,?_⟩
  · rw [d.low_row]; exact d.pos _
  rw [d.low_row,Perko.Chart.back_force,chart_R,show (Measure.lower p).e= -1 from rfl,neg_one_mul]
  exact neg_neg_of_pos d.bottom

private theorem legs :
    ∃ v : Passage (Measure.upper p) d.high, ∃ w : Passage (Measure.lower p) d.low,
    v.launch.z v.launch.d=w.launch.z w.launch.d ∧ v.ret.z v.ret.d=w.ret.z w.ret.d ∧
    (v.launch.trace-v.ret.trace)-(w.launch.trace-w.ret.trace)=d.J d.c-d.J d.a := by
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo d.ab.le d.y_cont.continuousOn d.middle
  have hh : p.A ∈ Ioo (d.y d.c) (d.y d.b) := by rw [d.cy]; exact d.middle
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo' d.bc.le d.y_cont.continuousOn hh
  let s := Measure.upper p
  let r := Measure.lower p
  have ht : d.dy d.c=0 := by unfold dy; rw [d.closed,d.turn_a]
  have ha : 0 < p.A-d.y d.a := sub_pos.mpr d.middle.1
  have hb : p.A-d.y d.b < 0 := sub_neg.mpr d.middle.2
  have hc : 0 < p.A-d.y d.c := by rw [d.cy]; exact ha
  have hi : s.e=1 := rfl
  have hj : r.e= -1 := rfl
  obtain ⟨P,hP,hPt⟩ := d.leg (s := s) (a := d.high) (Passage.rev_unit s)
    d.high_row.symm d.turn_b hv' (by rw [hi]; linarith [hv.1]) (by
      rw [hi]
      intro x hx
      have h : d.dy (d.b-(-1)*x)<0 := d.falling _ ⟨by linarith [hx.1],by linarith [hx.2,hv.2]⟩
      exact mul_pos_of_neg_of_neg hb (by linarith only [h]))
  obtain ⟨N,hN,hNt⟩ := d.leg (s := s) (a := d.high) s.unit
    d.high_row.symm d.turn_b hu' (by rw [hi]; linarith [hu.2]) (by
      rw [hi]
      intro x hx
      have h : 0 < d.dy (d.b-1*x) := d.rising _ ⟨by linarith [hx.2,hu.1],by linarith [hx.1]⟩
      exact mul_pos_of_neg_of_neg hb (by linarith only [h]))
  obtain ⟨P',hP',hPt'⟩ := d.leg (s := r) (a := d.low) (Passage.rev_unit r)
    (d.cy.trans d.low_row.symm) ht hv' (by rw [hj]; linarith [hv.2]) (by
      rw [hj,neg_neg]
      intro x hx
      have h : d.dy (d.c-1*x)<0 := d.falling _ ⟨by linarith [hx.2,hv.1],by linarith [hx.1]⟩
      exact mul_pos hc (by linarith only [h]))
  obtain ⟨N',hN',hNt'⟩ := d.leg (s := r) (a := d.low) r.unit
    d.low_row.symm d.turn_a hu' (by rw [hj]; linarith [hu.1]) (by
      rw [hj]
      intro x hx
      have h : 0<d.dy (d.a-(-1)*x) := d.rising _ ⟨by linarith [hx.1],by linarith [hx.2,hu.2]⟩
      exact mul_pos ha (by linarith only [h]))
  refine ⟨⟨P,N⟩,⟨P',N'⟩,hP.trans hP'.symm,hN.trans hN'.symm,?_⟩
  change P.trace-N.trace-(P'.trace-N'.trace)=_
  rw [hPt,hNt,hPt',hNt']; ring

theorem active_of_passage (hp : p.saddleRange) (hk : s.k=1) (hm : s.m=p.A)
    (ha : Returning s a) (w : Nonempty (Passage s a)) : Active s a := by
  refine ⟨ha,hk,w,?_⟩
  intro x hx
  have hy := ha.rows x (Ioc_subset_Icc_self hx)
  rw [Response.Side.a,Measure.weight hk hy,Perko.Chart.back_damping,chart_damping p hy hp.2.2.2,
      Params.h,show s.y x-p.A=s.e*x by rw [Response.Side.y,hm,add_sub_cancel_left]]
  have hS := S_pos p hy
  have hx' := hx.1
  rcases pm s.unit with h|h <;> rw [h] <;> ring_nf <;> positivity

theorem paired_shots (hp : p.saddleRange) :
    Active (Measure.upper p) d.high ∧ Active (Measure.lower p) d.low ∧
    (graph (Measure.upper p)).E d.high=(graph (Measure.lower p)).E d.low ∧
    (graph (Measure.upper p)).N d.high=(graph (Measure.lower p)).N d.low ∧
    (graph (Measure.upper p)).duration d.high-(graph (Measure.lower p)).duration d.low=
      ∫ t in d.a..d.c, p.field.trace (L.z t) := by
  obtain ⟨v,w,hP,hN,ht⟩ := d.legs
  refine ⟨active_of_passage hp rfl rfl d.upper_return ⟨v⟩,
    active_of_passage hp rfl rfl d.lower_return ⟨w⟩,?_,?_,?_⟩
  · change _^2/2=_^2/2
    rw [sideShot.velocity_eq v.launch,sideShot.velocity_eq w.launch,hP]
    rfl
  · change _^2/2=_^2/2
    rw [sideShot.velocity_eq v.ret,sideShot.velocity_eq w.ret,hN]
    rfl
  rw [v.trace d.upper_return,w.trace d.lower_return,ht,J,J,intervalIntegral.integral_same,sub_zero]
  rfl

end
end FourCycles.Saddle.TwoArcs
