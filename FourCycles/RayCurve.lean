module

public import FourCycles.PhysicalCurve
public import FourCycles.DoubleSides

@[expose] public section

/-!
# Oriented horizontal-ray returns

On the right ray through a positive equilibrium the transverse flux
is positive. The same holds for either launch in the real radial
chart. Thus neutral curvature has the sign of the unmarked minus
marked first response.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles

noncomputable section

open Return Response

/-- A primitive orbit carrying the specified horizontal return. -/
structure RayVisit (F : Field) (m : Plane) (r : ℝ) where
  L : Loop F
  hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0
  ret : ReturnAt F (range L.z) (rayReturn F m) r
  pos : 0 < r
  hit : launch m r ∈ range L.z
  up : 0 < (F.eval (launch m r)).2
  near : ∀ᶠ x in 𝓝 r, rayReturn F m x ∈ Ioo 0 (r+1) ∧
    F.FirstHit (launch m '' Ioo 0 (r+1)) (launch m x) (launch m (rayReturn F m x))

theorem ray_visit {F : Field} {m : Plane} {r : ℝ} (hm : F.eval m = 0) (hr : 0 < r)
    (hf : F.FirstHit (markRay m) (launch m r) (launch m r)) (hu : 0 < (F.eval (launch m r)).2) :
    Nonempty (RayVisit F m r) := by
  obtain ⟨hc,hh⟩ := rayReturn_regular hm hr hr hu.ne' hu.ne' hf
  have he := rayReturn_eq hr hf
  have hr' : r ∈ Ioo 0 (r+1) := ⟨hr, lt_add_one r⟩
  have hhit : ∀ᶠ x in 𝓝 r, rayReturn F m x ∈ Ioo 0 (r+1) ∧
      F.FirstHit (launch m '' Ioo 0 (r+1)) (launch m x) (launch m (rayReturn F m x)) := by
    have ht : rayReturn F m r ∈ Ioo 0 (r+1) := by rwa [he]
    filter_upwards [hh, hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)] with y hy hret
    obtain ⟨T,hT,z,h₀,h₁,hode,hno⟩ := hy.2
    exact ⟨hret,T,hT,z,h₀,h₁,hode,fun t ht h => hno t ht (image_mono Ioo_subset_Ioi_self h)⟩
  obtain ⟨Γ,hΓ,heq⟩ := hf.periodic ⟨r,hr,rfl⟩
  have hmem : launch m r ∈ Γ ∩ markRay m := by rw [heq]; exact mem_singleton _
  have hP : ReturnAt F Γ (rayReturn F m) r := by
    refine ⟨hΓ,he,hc.contDiffAt,launch m,0,r+1,hr',hmem.1,
      ((launch_analytic m).of_le le_top).contDiffOn,(launch_injective m).injOn,?_,hhit⟩
    rw [(launch_deriv m r).deriv]
    simpa [wedge] using hu.ne'
  obtain ⟨T,hT,z,hz,hper,hz',hno,_⟩ := hP.multiplier
  let L : Loop F := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have hL : range L.z = Γ := hz'
  exact ⟨⟨L,hno,hL.symm ▸ hP,hr,hL.symm ▸ hmem.1,hu,hhit⟩⟩

namespace RayVisit
variable {F : Field} {m : Plane} {r : ℝ} (v : RayVisit F m r)

theorem oriented {l : EnergyLine F} (hl : 0 < l.k) {a E H B : ℝ} (hB : B ∈ Ioo 0 v.L.T)
    (hE : 0 < E) (hH : 0 < H) (ha : v.L.z a = l.side 1 E)
    (hb : v.L.z (a+B) = l.side (-1) H) :
    ∃ s : EnergyPair l (rayReturn F m) r E H B v.L.T, 0 < deriv s.χ r := by
  obtain ⟨s⟩ := energy_pair v.L v.ret v.hno hB hE hH ha hb
  have hσ : 0 < flux F (launch m) r := by
    rw [flux,(launch_deriv m r).deriv]
    simpa [wedge] using v.up
  have hα : 0 < flux F (l.side 1) E := by rw [l.normalized (by norm_num) hE]; exact hl
  have hβ : 0 < flux F (l.side (-1)) H := by rw [l.normalized (by norm_num) hH]; exact hl
  obtain ⟨χ,hi,hc,hd,hpos,he⟩ := transit_identity_at v.L v.ret ⟨v.pos,lt_add_one r⟩ v.hit
    ((launch_analytic m).of_le le_top).contDiffOn hσ.ne' v.near v.hno hB ha
    ((l.smooth 1 hE).of_le le_top) ((l.smooth (-1) hH).of_le le_top)
    hα.ne' hβ.ne' s.i s.o
  exact ⟨⟨hE,hH,hB,s.i,s.o,χ,hi,hc,hd,he⟩,hpos hσ hα⟩

end RayVisit

namespace Perko.Chart

theorem ray_up (p : Perko.Chart) {m : Plane} {r : ℝ} (hm : p.field.eval m = 0)
    (hy : 0 < m.2) (hr : 0 < r) : 0 < (p.field.eval (launch m r)).2 := by
  have he := congrArg Prod.snd hm
  dsimp [Field.eval,field,Poly.eval,launch] at *
  linarith [mul_pos hr hy]

theorem visit_high {p : Perko.Chart} {m : Plane} {r : ℝ}
    (v : RayVisit p.field m r) (hy : 0 < m.2) : ∀ t, 0 < (v.L.z t).2 := by
  rcases half_plane v.L with h | h
  · exact h
  obtain ⟨x,hx⟩ := v.hit
  have hn := h x
  simp only [y,hx,launch,Prod.snd_add,add_zero] at hn
  exact (hn.not_gt hy).elim

theorem visit_mark {p : Perko.Chart} {m : Plane} {r : ℝ}
    (v : RayVisit p.field m r) (hm : p.field.eval m = 0) : Surrounds (range v.L.z) m := by
  obtain ⟨x,hx⟩ := v.hit
  exact frame.projected_enclosed (hor_T p) v.L hm ⟨x,by simp [height,hx,launch]⟩

end Perko.Chart

def Conjugacy.same (F : Field) : Conjugacy F F where
  map := Homeomorph.refl Plane
  scale := 1
  nz := one_ne_zero
  df := differentiable_id
  db := differentiable_id
  velocity x := by change F.eval x = 1 • fderiv ℝ id x (F.eval x); simp

namespace DoubleParams
variable (p : DoubleParams) (hp : p.regular)

def rayLine := (upperSide p.chart p.K).line (zero_lt_one.trans hp.1).ne'

theorem rayLine_pos : 0 < (p.rayLine hp).k :=
  mul_pos (sq_pos_of_ne_zero (inv_ne_zero ((upperSide p.chart p.K).weight_ne p.K)))
    (zero_lt_one.trans hp.1)

abbrev RayPair (L : Loop p.field) :=
  Response.ChartPair (c := p.chart) (Conjugacy.same p.field) (p.rayLine hp) p.K L

/-- Data of two physical passages belonging to a horizontal ray. -/
structure RayData (m : Plane) (r : ℝ) where
  w : RayVisit p.field m r
  v : p.RayPair hp w.L
  s : EnergyPair (p.rayLine hp) (rayReturn p.field m) r v.E v.H v.B w.L.T
  positive : 0 < deriv s.χ r
  outside : p.U ≤ 0 → 1 < v.rows.l

theorem high_ray_data {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hK : 1 < m.2)
    (hact : p.K < m.2 ∨ p.U ≤ 0) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    Nonempty (p.RayData hp m r) := by
  have hy := zero_lt_one.trans hK
  obtain ⟨w⟩ := ray_visit hm hr hf (p.chart.ray_up hm hy hr)
  have hh := Perko.Chart.visit_high (p := p.chart) w hy
  have hmark := Perko.Chart.visit_mark (p := p.chart) w hm
  let e := Conjugacy.same p.field
  let H := e.tour w.L
  have he (t : ℝ) : H.z t = w.L.z t := by change w.L.z (1*t) = _; rw [one_mul]
  have hpos (t : ℝ) : 0 < (H.z t).2 := by rw [he]; exact hh t
  obtain ⟨a⟩ := visits (c := p.chart) H hpos (e.tour_primitive w.L w.hno)
  obtain ⟨f⟩ := Perko.Chart.frame.nonempty_span H (Perko.Chart.hor_T p.chart)
  have hm' : Surrounds (range H.z) m := by rw [funext he]; exact hmark
  obtain ⟨g,hl,hu,_⟩ := p.graph_of_span hp H f hpos hm' hm
  have ha : ∃ t, g.High t := by
    rcases hact with hx | hx
    · exact g.high_active hp.1 hx
    exact ⟨g.l,(g.high_only hp hK hx).1⟩
  obtain ⟨t,ht⟩ := ha
  have hi : a.l < p.K := (a.all f.a).1.trans_lt (hl ▸ (ht.bot.trans_lt ht.start))
  have ho : p.K < a.h := (hu ▸ ht.stop).trans_le (a.all f.b).2
  have hlo : p.U ≤ 0 → 1 < a.l := by
    intro hn
    have h := (g.high_only hp hK hn).2
    rw [hl] at h
    have hx : (H.z f.a).2 ≤ (H.z (a.u a.l)).2 := by
      simpa only [Perko.Chart.height] using f.lo (a.u a.l)
    exact (h.trans_le hx).trans_eq (a.uy _ (left_mem_Icc.mpr a.lh.le))
  have hline : (upperSide p.chart p.K).normalized e (p.rayLine hp) := by
    let s := upperSide p.chart p.K
    intro u
    change ((s.line _).point u).2 = s.m ∧ s.v ((s.line _).point u) = u
    erw [Side.line,EnergyLine.horizontal_point]
    refine ⟨rfl,?_⟩
    dsimp only [Side.v]
    have hn := s.weight_ne s.m
    field_simp
    ring
  let v : p.RayPair hp w.L := ⟨a,⟨hi,ho⟩,contDiff_id,hline⟩
  obtain ⟨s,hs⟩ := w.oriented (p.rayLine_pos hp) v.inside v.energies_pos.1 v.energies_pos.2
    (e.map.injective v.begin_visit) v.terminal
  exact ⟨⟨w,v,s,hs,hlo⟩⟩

theorem ray_data {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hK : p.K < m.2) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    Nonempty (p.RayData hp m r) :=
  p.high_ray_data hp hm (hp.1.trans hK) (.inl hK) hr hf

namespace RayData
variable {p hp} {m : Plane} {r : ℝ} (d : p.RayData hp m r)

theorem above : d.v.above := by
  intro y hy
  have h := hp.1.trans hy.1
  have hn := zero_lt_one.trans h
  rw [p.damping_eq hp hn.ne']
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr hy.1))) hn

theorem below (h : 1 < d.v.rows.l) : d.v.below := by
  intro y hy
  have hl := h.trans_le hy.1
  have hn := zero_lt_one.trans hl
  rw [p.damping_eq hp hn.ne']
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hy.2))) hn

def i := d.v.upperData d.s.i d.above (d.v.times.1 zero_lt_one).1.symm
def o (h : 1 < d.v.rows.l) := d.v.lowerData d.s.o (d.below h) (d.v.times.1 zero_lt_one).2.symm
def time := EnergyArc.loss d.s.i d.v.E

theorem duration (hn : deriv (rayReturn p.field m) r = 1) :
    d.time = EnergyArc.loss d.s.o d.v.E :=
  (d.s.curvature (d.w.ret.smooth.of_le (by norm_num)) d.w.ret.fixed hn
    ((EnergyArc.smooth_loss d.s.i d.s.start d.s.finish).of_le le_top)
    ((EnergyArc.smooth_loss d.s.o d.s.start d.s.finish).of_le le_top)
    (EnergyArc.multiplier d.s.i d.s.start d.s.finish)
    (EnergyArc.multiplier d.s.o d.s.start d.s.finish)).1

/-- Both observations use the common remaining duration. -/
theorem curvature (h : 1 < d.v.rows.l) (hn : deriv (rayReturn p.field m) r = 1) :
    ∃ k : ℝ, 0 < k ∧ iteratedDeriv 2 (rayReturn p.field m) r =
      k * ((d.o h).curve.T d.time - d.i.curve.T d.time) := by
  let i := d.i.arc
  let o := (d.o h).arc
  obtain ⟨ht,he⟩ := d.s.curvature_response (d.w.ret.smooth.of_le (by norm_num)) d.w.ret.fixed hn i o
  refine ⟨deriv d.s.χ r * Response.Q (i.τ d.v.E) i.p i.n,
    mul_pos d.positive (Response.Q_pos i.n_pos i.p_gt),?_⟩
  rw [← ht] at he
  exact he

theorem curvature_neg (h : 1 < d.v.rows.l) (hn : deriv (rayReturn p.field m) r = 1)
    (ht : (d.o h).curve.T d.time < d.i.curve.T d.time) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  obtain ⟨k,hk,he⟩ := d.curvature h hn
  rw [he]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)

end RayData
end DoubleParams

end
end FourCycles
