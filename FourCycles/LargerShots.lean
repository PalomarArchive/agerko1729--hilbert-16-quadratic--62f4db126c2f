module

public import FourCycles.OpposedHits
public import FourCycles.DoubleWall

@[expose] public section

/-! # Equal-energy shots at the upper damping root (§10) -/

open Set
noncomputable section

namespace FourCycles.Slide

variable {c : Perko.Chart} {s : Response.Side c} {x : ℝ}

/-- A pair of regular shots, allowing damping of either sign. -/
structure SignedShots (s : Response.Side c) (x : ℝ) : Prop extends Returning s x where
  unit : s.k=1
  shots : Nonempty (Passage s x)

namespace SignedShots
variable (w : SignedShots s x)
include w

theorem regular : (graph s).Regular x := w.shots.some.graph_regular w.toReturning

theorem energies : 0 < (graph s).E x ∧ 0 < (graph s).N x := by
  have he {k : ℝ} (q : sideShot s k x) (hk : k^2=1) : 0 < energy s k x := by
    have ht := q.sign w.pos hk w.unit ⟨q.pos,le_rfl⟩ (q.endrow.symm ▸ w.positive)
    have hn : s.v (q.z q.d) ≠ 0 := right_ne_zero_of_mul ht.ne'
    unfold energy
    rw [q.velocity_eq]
    positivity
  exact ⟨he w.shots.some.launch (Passage.rev_unit s),he w.shots.some.ret s.unit⟩

theorem fill {y : ℝ} (v : SignedShots s y) (hs : ∀ t ∈ Icc x y, s.e*c.R (s.y t)<0) :
    ∀ t ∈ Icc x y, SignedShots s t := by
  intro t ht
  have hi := w.pos.trans_le ht.1
  have hr : Returning s t := ⟨hi,w.positive,v.toReturning.rows _ ⟨hi.le,ht.2⟩,hs _ ht⟩
  exact ⟨hr,w.unit,w.shots.some.longer w.pos ht.1 hr (fun _ hu => hs _ (Icc_subset_Icc_right ht.2 hu))⟩

def trial (i : Graph.Local (graph s) x) : s.SignedTrial i.M i.τ ((graph s).E x) x :=
  Response.Side.trial (w.shots.some.swing w.pos w.unit w.toReturning.rows w.restoring (fun _ _ => trivial))
    (w.shots.some.bundle w.toReturning i).some (i.analytic w.regular).2.contDiffAt (i.energy w.regular)

end SignedShots
end FourCycles.Slide

namespace FourCycles.DoubleParams
open Slide

abbrev exteriorSide (p : DoubleParams) := Response.upperSide p.chart p.K
abbrev interiorSide (p : DoubleParams) := Response.lowerSide p.chart p.K

namespace MarkedLoop
open Perko.Chart (frame height)
variable {p : DoubleParams} {m : Plane} (w : MarkedLoop p m)

def y (t : ℝ) := (w.L.z t).2
def dy (t : ℝ) := (p.field.eval (w.L.z t)).2
def trace (t : ℝ) := p.field.trace (w.L.z t)
def J (t : ℝ) := ∫ u in w.S.a..t, w.trace u
def high := w.g.h-p.K
def low := p.K-w.g.l

theorem high_row : p.exteriorSide.y w.high=w.y w.S.b := by
  change p.K+1*(w.g.h-p.K)=(w.L.z w.S.b).2
  rw [←w.h]; ring
theorem low_row : p.interiorSide.y w.low=w.y w.S.a := by
  change p.K+(-1)*(p.K-w.g.l)=(w.L.z w.S.a).2
  rw [←w.l]; ring

theorem upper_return (hm : m.2<p.K) (hh : p.K<w.g.h) : Returning p.exteriorSide w.high := by
  have h := w.g.lp.trans (w.g.mark.1.trans hm)
  have he : p.exteriorSide.y w.high = w.g.h := w.high_row.trans w.h.symm
  refine ⟨sub_pos.mpr hh,h,he.symm ▸ h.trans hh,?_⟩
  rw [he,show p.exteriorSide.e=1 from rfl,one_mul]
  exact w.g.above _ ⟨w.g.mark.2,le_rfl⟩

theorem lower_return (hm : m.2<p.K) : Returning p.interiorSide w.low := by
  have h := w.g.mark.1.trans hm
  have he : p.interiorSide.y w.low = w.g.l := w.low_row.trans w.l.symm
  refine ⟨sub_pos.mpr h,w.g.lp.trans h,he.symm ▸ w.g.lp,?_⟩
  rw [he,show p.interiorSide.e= -1 from rfl,neg_one_mul]
  exact neg_neg_of_pos (w.g.below _ ⟨le_rfl,w.g.mark.1⟩)

theorem tc : Continuous w.trace := by
  have h := w.L.continuous
  unfold trace Field.trace Poly.dx Poly.dy
  fun_prop

theorem Jd (t : ℝ) : HasDerivAt w.J (w.trace t) t :=
  intervalIntegral.integral_hasDerivAt_right (w.tc.intervalIntegrable _ _)
    w.tc.aestronglyMeasurable.stronglyMeasurableAtFilter w.tc.continuousAt

private theorem leg {s : Response.Side p.chart} {a k t u : ℝ}
    (hk : k^2=1) (hr : w.y t=s.y a) (h₀ : frame.y (p.chart.field.eval (w.L.z t))=0)
    (he : w.y u=s.m) (hu : 0 < k*(u-t))
    (hs : ∀ x ∈ Ioc 0 (k*(u-t)), 0 < (s.m-w.y t)*(k*w.dy (t+k*x))) :
    ∃ v : sideShot s k a, v.z v.d=w.L.z u ∧ v.trace=w.J u-w.J t := by
  let X := fun x => t+k*x
  have hd (x : ℝ) : HasDerivAt X k x := by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).const_add t
  have hst : X 0=t := by simp [X]
  have hend : X (k*(u-t))=u := by unfold X; linear_combination (u-t)*hk
  let v : sideShot s k a := {
    z := w.L.z ∘ X
    d := k*(u-t)
    pos := hu
    ode := by
      intro x _
      rw [orient_eval hk]
      exact (w.L.ode (X x)).scomp x (hd x)
    start := by
      rw [Function.comp_apply,hst,w.turn h₀]
      exact congrArg _ hr
    endrow := by change w.y (X (k*(u-t)))=s.m; rwa [hend]
    forward := by
      intro x hx
      rw [orient_eval hk]
      change 0 < (s.m-s.y a)*(k*w.dy (X x))
      rw [←hr]
      exact hs x hx }
  have hv (x : ℝ) : (oriented p.chart.field k).trace (w.L.z (X x))=w.trace (X x)*k := by
    rw [orient_trace hk]
    exact mul_comm _ _
  have hJ (x : ℝ) := (w.Jd (X x)).comp x (hd x)
  have hc : Continuous (fun x => w.trace (X x)*k) :=
    (w.tc.comp (by unfold X; fun_prop)).mul continuous_const
  refine ⟨v,congrArg w.L.z hend,?_⟩
  change (∫ x in 0..k*(u-t), (oriented p.chart.field k).trace (w.L.z (X x)))=_
  simp_rw [hv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hJ x) (hc.intervalIntegrable _ _)]
  simp only [Function.comp_apply,hend,hst]

private theorem legs (hm : m.2<p.K) (hh : p.K<w.g.h) :
    ∃ a : Passage p.exteriorSide w.high, ∃ b : Passage p.interiorSide w.low,
    a.launch.z a.launch.d=b.launch.z b.launch.d ∧ a.ret.z a.ret.d=b.ret.z b.ret.d ∧
    (b.launch.trace-b.ret.trace)-(a.launch.trace-a.ret.trace)=w.g.exponent := by
  have hc : Continuous w.y := w.L.continuous.snd
  have mid : p.K ∈ Ioo (w.y w.S.a) (w.y w.S.b) := by
    unfold y
    rw [←w.l,←w.h]
    exact ⟨w.g.mark.1.trans hm,hh⟩
  have hy : w.y w.S.c=w.y w.S.a := congrArg Prod.snd w.S.closed
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo w.S.ab.le hc.continuousOn mid
  have mid' : p.K ∈ Ioo (w.y w.S.c) (w.y w.S.b) := by rw [hy]; exact mid
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo' w.S.bc.le hc.continuousOn mid'
  let s := p.exteriorSide
  let r := p.interiorSide
  have ht : frame.y (p.chart.field.eval (w.L.z w.S.c))=0 := by rw [w.S.closed,w.S.bottom]
  have ha : 0 < p.K-w.y w.S.a := sub_pos.mpr mid.1
  have hb : p.K-w.y w.S.b < 0 := sub_neg.mpr mid.2
  have hd : 0 < p.K-w.y w.S.c := sub_pos.mpr mid'.1
  have hi : s.e=1 := rfl
  have hj : r.e= -1 := rfl
  have rise {t : ℝ} (h : t ∈ Ioo w.S.a w.S.b) : 0 < w.dy t := by
    change 0 < (p.chart.field.eval (w.L.z t)).2
    simpa only [height] using w.S.up t h
  have fall {t : ℝ} (h : t ∈ Ioo w.S.b w.S.c) : w.dy t < 0 := by
    change (p.chart.field.eval (w.L.z t)).2 < 0
    simpa only [height] using w.S.down t h
  obtain ⟨P,hP,hPt⟩ := w.leg (s := s) (a := w.high) (Passage.rev_unit s)
    w.high_row.symm w.S.top hu' (by rw [hi]; linarith only [hu.2]) (by
      rw [hi]
      intro x hx
      have h : 0 < w.dy (w.S.b+(-1)*x) := rise ⟨by linarith [hx.2,hu.1],by linarith [hx.1]⟩
      exact mul_pos_of_neg_of_neg hb (by linarith only [h]))
  obtain ⟨N,hN,hNt⟩ := w.leg (s := s) (a := w.high) s.unit
    w.high_row.symm w.S.top hv' (by rw [hi]; linarith only [hv.1]) (by
      rw [hi]
      intro x hx
      have h : w.dy (w.S.b+1*x)<0 := fall ⟨by linarith [hx.1],by linarith [hx.2,hv.2]⟩
      exact mul_pos_of_neg_of_neg hb (by linarith only [h]))
  obtain ⟨P',hP',hPt'⟩ := w.leg (s := r) (a := w.low) (Passage.rev_unit r)
    w.low_row.symm w.S.bottom hu' (by rw [hj]; linarith only [hu.1]) (by
      rw [hj,neg_neg]
      intro x hx
      have h : 0 < w.dy (w.S.a+1*x) := rise ⟨by linarith [hx.1],by linarith [hx.2,hu.2]⟩
      exact mul_pos ha (by linarith only [h]))
  obtain ⟨N',hN',hNt'⟩ := w.leg (s := r) (a := w.low) r.unit
    (hy.trans w.low_row.symm) ht hv' (by rw [hj]; linarith only [hv.2]) (by
      rw [hj]
      intro x hx
      have h : w.dy (w.S.c+(-1)*x)<0 := fall ⟨by linarith [hx.2,hv.1],by linarith [hx.1]⟩
      exact mul_pos hd (by linarith only [h]))
  refine ⟨⟨P,N⟩,⟨P',N'⟩,hP.trans hP'.symm,hN.trans hN'.symm,?_⟩
  change P'.trace-N'.trace-(P.trace-N.trace)=_
  rw [hPt,hNt,hPt',hNt',w.exp_eq,show w.J w.S.a = 0 by simp [J]]
  change _=w.J w.S.c
  ring

theorem paired (hm : m.2<p.K) (hh : p.K<w.g.h) :
    SignedShots p.interiorSide w.low ∧ SignedShots p.exteriorSide w.high ∧
    (graph p.exteriorSide).E w.high=(graph p.interiorSide).E w.low ∧
    (graph p.exteriorSide).N w.high=(graph p.interiorSide).N w.low ∧
    (graph p.interiorSide).duration w.low-(graph p.exteriorSide).duration w.high=w.g.exponent := by
  obtain ⟨v,u,hP,hN,ht⟩ := w.legs hm hh
  refine ⟨⟨w.lower_return hm,rfl,⟨u⟩⟩,⟨w.upper_return hm hh,rfl,⟨v⟩⟩,?_,?_,?_⟩
  · change _^2/2=_^2/2
    rw [sideShot.velocity_eq v.launch,sideShot.velocity_eq u.launch,hP]
    rfl
  · change _^2/2=_^2/2
    rw [sideShot.velocity_eq v.ret,sideShot.velocity_eq u.ret,hN]
    rfl
  rw [v.trace (w.upper_return hm hh),u.trace (w.lower_return hm),ht]

theorem far {J : ℝ} (hm : m.2<p.K) (hJ : p.K<J) (hR : p.R J=0) : w.high < J-p.K := by
  apply sub_lt_sub_right
  by_contra! hn
  exact (w.g.above _ ⟨hm.trans hJ,hn⟩).ne hR

end MarkedLoop

end FourCycles.DoubleParams
