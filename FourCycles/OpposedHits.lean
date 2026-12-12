module

public import FourCycles.LargeNegative
public import FourCycles.PrimaryContinuation
public import FourCycles.ShotMatches

@[expose] public section

/-!
# From four hyperbolic cycles to two upper-active returns (§10)

The two intervening nonattracting returns must reach the upper
damping root. The second hyperbolic cycle is between them.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

open Perko.Chart (frame height)
variable {p : DoubleParams} {m : Plane} {x y : ℝ}

structure MarkedLoop (p : DoubleParams) (m : Plane) where
  L : Loop p.chart.field
  around : Surrounds (range L.z) m
  S : frame.Span L
  ρ : NestAnnulus.Radius L m
  g : Graph p m.2
  l : g.l=(L.z S.a).2
  h : g.h=(L.z S.b).2
  exp_eq : g.exponent=∫ t in S.a..S.c, p.field.trace (L.z t)

namespace MarkedLoop

theorem build (hp : p.regular) (ha : 0<m.2) (he : p.field.eval m=0) (L : Loop p.chart.field)
    (hm : Surrounds (range L.z) m) : ∃ w : MarkedLoop p m, w.L=L := by
  have hy : ∀ t, 0 < (L.z t).2 := by
    rcases Perko.Chart.half_plane L with hy | hy
    · exact hy
    obtain ⟨t, ht⟩ := (frame.surrounds_level hm).2
    simp only [height] at ht
    exact ((hy t).not_gt (ha.trans ht)).elim
  obtain ⟨s⟩ := frame.nonempty_span L p.chart.hor_T
  obtain ⟨r⟩ := NestAnnulus.radius L p.chart.hor_T he hm
  obtain ⟨g,hl,hu,hg⟩ := p.graph_of_span hp L s hy hm he
  exact ⟨⟨L,hm,s,r,g,hl,hu,hg⟩,rfl⟩

variable (w v : MarkedLoop p m)

theorem periodic : p.field.PeriodicOrbit (range w.L.z) :=
  ⟨w.L.z,w.L.ode,w.L.moves,⟨w.L.T,w.L.pos,w.L.per⟩,rfl⟩

theorem fixed (he : p.field.eval m=0) : rayReturn p.field m w.ρ.r=w.ρ.r :=
  Confinement.periodic_fixed w.periodic w.around he p.chart.hor_T w.ρ.pos w.ρ.hit

theorem range_eq (hr : w.ρ.r=v.ρ.r) : range w.L.z = range v.L.z :=
  w.periodic.eq_of_mem v.periodic w.ρ.hit (hr.symm ▸ v.ρ.hit)

theorem projection (t : ℝ) : (w.L.z t).2 ∈ Icc w.g.l w.g.h := by
  rw [w.l,w.h]
  simpa only [height] using! And.intro (w.S.lo t) (w.S.hi t)

theorem included (hr : w.ρ.r ≤ v.ρ.r) : range w.L.z ⊆ frame.chords v.L := by
  obtain ⟨a,ha⟩ := w.ρ.hit
  have hin : w.L.z a ∈ frame.chords v.L := ha.symm ▸ (v.ρ.interval _ w.ρ.pos.le).mpr hr
  rintro _ ⟨t,rfl⟩
  rcases le_total a t with h | h
  · exact (frame.arc_chords_iff p.chart.hor_T v.L (fun u _ => w.L.ode u)
      (right_mem_Icc.mpr h)).mpr hin
  exact (frame.arc_chords_iff p.chart.hor_T v.L (fun u _ => w.L.ode u)
    (right_mem_Icc.mpr h)).mp hin

theorem order (hr : w.ρ.r ≤ v.ρ.r) : v.g.l ≤ w.g.l ∧ w.g.h ≤ v.g.h := by
  have h (t : ℝ) : (w.L.z t).2 ∈ Icc v.g.l v.g.h := by
    obtain ⟨s,u,hs,_⟩ := w.included v hr (mem_range_self t)
    simp only [height] at hs
    rw [←hs]
    exact v.projection s
  rw [w.l,w.h]
  exact ⟨(h w.S.a).1,(h w.S.b).2⟩

theorem turn {t : ℝ} (ht : frame.y (p.chart.field.eval (w.L.z t)) = 0) :
    w.L.z t=Slide.turn p.chart (w.L.z t).2 := by
  have h := w.g.lp.trans_le (w.projection t).1
  rw [height] at ht
  simp only [Perko.Chart.field,Field.eval,Poly.eval] at ht
  refine Prod.ext ?_ rfl
  change (w.L.z t).1= -p.chart.g/(w.L.z t).2
  apply (eq_div_iff h.ne').mpr
  linarith only [ht]

theorem strict (he : p.field.eval m=0) (hr : w.ρ.r < v.ρ.r) : v.g.l < w.g.l := by
  apply (w.order v hr.le).1.lt_of_ne
  intro h
  have hl := w.turn w.S.bottom
  have hu := v.turn v.S.bottom
  rw [←w.l] at hl
  rw [←v.l,h] at hu
  have hh := w.periodic.eq_of_mem v.periodic ⟨w.S.a,hl⟩ ⟨v.S.a,hu⟩
  exact hr.ne (NestAnnulus.unique_hit v.L p.chart.hor_T he v.around w.ρ.pos v.ρ.pos (hh ▸ w.ρ.hit) v.ρ.hit)

theorem above (hp : p.regular) (hl : p.largeNegative) (h : 0 ≤ w.g.exponent) : p.K < w.g.h := by
  by_contra! hn
  apply h.not_gt
  exact w.g.exponent_neg hp.1 (fun _ a => a.attracts_reference hp (by linarith only [hl.2.1])
    hl.2.2.2.1 hl.2.2.2.2.1 hl.2.2.2.2.2) (fun _ a => (a.stop.not_ge hn).elim)

theorem between (hp : p.regular) (ha : 0<m.2) (he : p.field.eval m=0) (hr : w.ρ.r < v.ρ.r) :
    ∃ u : MarkedLoop p m, u.ρ.r ∈ Icc w.ρ.r v.ρ.r ∧ 0 ≤ u.g.exponent := by
  have hg := Confinement.disk_return v.periodic v.around he p.chart.hor_T v.ρ.pos v.ρ.hit
  have reg (x : ℝ) (hx : x ∈ Icc w.ρ.r v.ρ.r) := hg _ ⟨w.ρ.pos.trans_le hx.1,hx.2⟩
  let f := rayReturn p.field m-id
  obtain ⟨x,hx,hf,hd⟩ := Moving.find_upcross (f := f) hr
    (fun x hx => ((reg x hx).regular he).1.sub analyticAt_id)
    (sub_nonpos.mpr (w.fixed he).le) (sub_nonneg.mpr (v.fixed he).ge)
  have hh := (reg x hx).hit
  rw [show rayReturn p.field m x=x from sub_eq_zero.mp hf] at hh
  have hx' := w.ρ.pos.trans_le hx.1
  obtain ⟨L,hm,hs,hno,hder⟩ := Perko.Chart.hit_loop he ha hx' hh
  obtain ⟨u,hu⟩ := build hp ha he L hs
  subst L
  have heq := NestAnnulus.unique_hit u.L p.chart.hor_T he hs hx' u.ρ.pos hm u.ρ.hit
  refine ⟨u,heq ▸ hx,?_⟩
  change 0 ≤ deriv (rayReturn p.field m-id) x at hd
  rw [(Moving.gap_derivs ((reg x hx).regular he).1).1,sub_nonneg] at hd
  have ht : deriv (rayReturn p.field m) x=Real.exp u.g.exponent := by
    rw [u.exp_eq]
    change _=Real.exp (∫ t in u.S.a..u.S.c, p.chart.field.trace (u.L.z t))
    rw [span_integral_eq u.S hno]
    exact hder
  rwa [ht,←Real.exp_zero,Real.exp_le_exp] at hd

theorem of_hyperbolic (hp : p.regular) (ha : 0<m.2) {Γ : Orbit} (hc : Γ ∈ p.field.hyperbolicNest m) :
    ∃ w : MarkedLoop p m, range w.L.z = Γ ∧ w.g.exponent ≠ 0 := by
  obtain ⟨P,r,hP,hd⟩ := hc.2
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,hm⟩ := hP.multiplier
  let L : Loop p.chart.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  obtain ⟨w,hw⟩ := build hp ha hc.1.2.1 L (hΓ.symm ▸ hc.1.2.2)
  refine ⟨w,by rw [hw]; exact hΓ,fun ht => hd ?_⟩
  have hn : ∀ t ∈ Ioo 0 w.L.T, w.L.z t ≠ w.L.z 0 := by rw [hw]; exact hno
  have he : w.g.exponent = ∫ t in 0..T, p.field.trace (z t) := by
    rw [w.exp_eq]
    change (∫ t in w.S.a..w.S.c, p.chart.field.trace (w.L.z t)) = _
    rw [span_integral_eq w.S hn,hw]
    rfl
  rw [hm,←he,ht,Real.exp_zero]

theorem four (hp : p.regular) (ha : 0<m.2) (hc : 4 ≤ (p.field.hyperbolicNest m).encard) :
    ∃ a b c d : MarkedLoop p m,
      a.ρ.r < b.ρ.r ∧ b.ρ.r < c.ρ.r ∧ c.ρ.r < d.ρ.r ∧ b.g.exponent ≠ 0 := by
  classical
  obtain ⟨Γ,hi,hΓ⟩ := Retention.enumerate (n := 4) hc
  choose w hw hd using fun j => of_hyperbolic hp ha (hΓ j)
  let x := fun j => (w j).ρ.r
  have hx : Function.Injective x := by
    intro i j he
    exact hi ((hw i).symm.trans (((w i).range_eq (w j) he).trans (hw j)))
  let s := Finset.univ.image x
  have hs : s.card=4 := by simp [s,Finset.card_image_of_injective _ hx]
  let y := s.orderEmbOfFin hs
  have hy (i : Fin 4) : ∃ j, (w j).ρ.r=y i := by
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j,he⟩
  choose j hj using hy
  have hm {a b : Fin 4} (h : a < b) : (w (j a)).ρ.r < (w (j b)).ρ.r := by
    rw [hj,hj]
    exact y.strictMono h
  exact ⟨w (j 0),w (j 1),w (j 2),w (j 3),hm (by decide),hm (by decide),hm (by decide),hd _⟩

theorem opposed (hp : p.regular) (hl : p.largeNegative) (hf : p.upperSource) :
    ∃ (m : Plane) (a b c : MarkedLoop p m), m.2 ∈ Ioo 1 p.K ∧
      c.g.l < b.g.l ∧ b.g.l ≤ a.g.l ∧ p.K<a.g.h ∧ p.K<b.g.h ∧ p.K<c.g.h ∧
      0 ≤ a.g.exponent ∧ b.g.exponent ≠ 0 ∧ 0 ≤ c.g.exponent := by
  obtain ⟨m,ha,htr,hnum⟩ := hf
  obtain ⟨Γ,hΓ⟩ := Perko.Chart.strong_mark hnum
  have he := hΓ.2.1
  have hA : p.A m.2 < 0 := neg_pos.mp ((p.trace_at_zero hp m he) ▸ mul_pos htr ha)
  have hm : m.2 ∈ Ioo 1 p.K := by
    obtain ⟨h₁,h₂⟩ := (mul_neg_iff.mp hA).resolve_right (fun h => by linarith only [h.1,h.2,hp.1])
    exact ⟨sub_pos.mp h₁,sub_neg.mp h₂⟩
  obtain ⟨l,b,j,r,hlb,hbj,hjr,hb⟩ := four hp ha hnum
  obtain ⟨a,hab,ha'⟩ := l.between b hp ha he hlb
  obtain ⟨c,hjc,hc⟩ := j.between r hp ha he hjr
  have hu := a.above hp hl ha'
  have hh := a.order b hab.2
  exact ⟨m,a,b,c,hm,b.strict c he (hbj.trans_le hjc.1),hh.1,hu,hu.trans_le hh.2,
    c.above hp hl hc,ha',hb,hc⟩

end MarkedLoop

end FourCycles.DoubleParams
