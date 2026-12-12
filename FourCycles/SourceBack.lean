module

public import FourCycles.SourceTerminal
public import FourCycles.PrimaryContinuation
public import FourCycles.FirstBarrier
public import FourCycles.WeakMatch

@[expose] public section

/-!
# Reversed upper returns in an opposite-root chart

This version reads the analytic rows directly at the two damping
crossings. The physical ray coordinate need not be reversed.
-/
noncomputable section
open Set
namespace FourCycles
namespace Saddle

def WaveTest (p : Params) : Prop :=
  ∀ {l n m r}, SourceRows p l n m → matched p → ∀ a : Waves p l n r,
    (∀ x ∈ Ioc 0 (a.e.U 0), a.e.S x ≤ 1/4) ∧ ∀ t ∈ Ioo 0 r, a.i.z t < a.e.z t

/-- Either comparison of first variations suffices. -/
def ResponseTest (p : Params) : Prop :=
  ∀ {l n m r}, SourceRows p l n m → matched p → ∀ a : Waves p l n r,
    ((∀ t ∈ Ioo 0 r, a.e.input t ≤ 1/4) ∨
      (∀ s t, 0 < s → s < t → t < r → ∀ c : ℝ, 1/4 ≤ c → c < a.i.input s → c ≤ a.i.input t)) ∧
    ∀ t ∈ Ioo 0 r, a.i.z t < a.e.z t

theorem WaveTest.response {p : Params} (h : WaveTest p) : ResponseTest p := by
  intro l n m r hrow hm a
  obtain ⟨he,hz⟩ := h hrow hm a
  refine ⟨.inl ?_,hz⟩
  intro t ht
  rw [a.e.value _ ht]
  exact he _ (Ioo_subset_Ioc_self (a.e.Umem ht))

theorem nonpositive_test {p : Params} (hp : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hA : p.k/(1+p.q) ≤ p.A) : WaveTest p := by
  intro l n m r hr hm a
  obtain ⟨s⟩ := source_of_match hp ha hm (.inl hq)
  have hc := a.curved hr s
  have hj := a.joined hr (p.saddleRange_of_cases (.inl hp))
  exact ⟨fun x hx => (hc.cap x hx).trans hc.quarter,hj.order hc (a.no_bad_of_equal_slope hr s
    (fun hx hy hpos _ he => s.equal_slope hm hq hA hx hy hpos he))⟩

end Saddle

namespace Perko.Chart.Roots
open Return Response
variable {c : Chart} (w : c.Roots)

def affineRep : w.change.AffineRep := ⟨w.matrix,0,w.det_nz,fun _ => rfl⟩
def oriented := w.change.trans (Saddle.chart w.params).backChange
def rep : w.oriented.AffineRep := w.affineRep.trans (Saddle.chart w.params).backRep

theorem neg_scale (h : c.B < 0) : w.change.scale < 0 := inv_lt_zero.mpr (mul_neg_of_neg_of_pos h w.hs)
theorem pos_scale (h : c.B < 0) : 0 < w.oriented.scale :=
  mul_pos_of_neg_of_neg neg_one_lt_zero (w.neg_scale h)

theorem rep_pos (h : c.B < 0) : 0 < w.rep.A.det := by
  have he : w.rep.A.det = (Saddle.chart w.params).backRep.A.det * w.matrix.det := by
    change ((Saddle.chart w.params).backRep.A.mul w.matrix).det = _
    unfold Mat.mul Mat.det
    ring
  have hv : w.matrix.det < 0 := by
    dsimp [matrix,Mat.det]
    simpa only [zero_mul,sub_zero] using! mul_neg_of_neg_of_pos (w.neg_scale h) (inv_pos.mpr w.hs)
  rw [he,back_det]
  exact mul_pos_of_neg_of_neg neg_one_lt_zero hv

theorem reversed (L : Loop c.field) (t : ℝ) :
    ((w.oriented.tour L).z t).2 = ((w.change.tour L).z (-t)).2 := by
  change ((Saddle.chart w.params).backChange.map (w.change.map (L.z (-1*w.change.scale*t)))).2 = _
  rw [back_apply,show (-1)*w.change.scale*t = w.change.scale*(-t) by ring]
  rfl

theorem reverse_integral (h : c.B < 0) (L : Loop c.field) :
    (∫ t in 0..(w.change.tour L).T, w.params.field.trace ((w.change.tour L).z t)) =
      -(∫ t in 0..L.T, c.field.trace (L.z t)) := by
  let u := w.change.scale
  let v := (w.change.tour L).T
  let A := fun t => c.field.trace (L.z t)
  have he (t : ℝ) : w.params.field.trace ((w.change.tour L).z t) = u*A (u*t) := by
    change w.params.field.trace (w.change.map (L.z (u*t))) = _
    rw [w.trace,div_eq_inv_mul]
    rfl
  have hh : u*v = -L.T := by
    have hz := w.change.tour_period L
    rw [abs_of_neg (w.neg_scale h)] at hz
    linarith only [hz]
  have hf : Function.Periodic A L.T := fun _ => congrArg c.field.trace (L.per _)
  have ht := hf.intervalIntegral_add_eq (-L.T) 0
  rw [neg_add_cancel,zero_add] at ht
  simp only [he,intervalIntegral.integral_const_mul]
  change u*(∫ t in 0..v, A (u*t)) = -(∫ t in 0..L.T, A t)
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := v) A u
  simp only [smul_eq_mul,mul_zero,hh] at hi
  rw [hi,intervalIntegral.integral_symm,ht]

theorem terminal_hit (hb : c.B < 0) (hp : w.params.indefinite) (hq : 1/3 ≤ c.q)
    {m : Plane} {r : ℝ} (hm : c.field.eval m = 0) (hy : m.2 = w.r) (hr : 0 < r)
    (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    deriv (rayReturn c.field m) r < 1 := by
  let p := w.params
  have H := p.saddleRange_of_cases (.inl hp)
  have hpos : 0 < m.2 := hy.symm ▸ w.hr
  have he := w.change.equilibrium hm
  have hy' : (w.change.map m).2 = p.A := by rw [w.ordinate,hy];rfl
  have hpos' := hy'.symm ▸ H.1
  have hα : p.α = 0 := by
    rw [Params.nullcline_of_mark hpos' he,p.field_nullcline hpos'.ne',hy'] at he
    have he' : p.R p.A = 0 := congrArg Prod.fst he
    simp only [Params.α,he',neg_zero,zero_div]
  obtain ⟨L,_,hs,hno,hd⟩ := hit_loop hm hpos hr hf
  have hs' : Surrounds (range (w.change.tour L).z) (w.change.map m) := by
    rw [w.change.tour_range]
    exact Conjugacy.surrounds_map _ hs
  obtain ⟨a⟩ := Saddle.nonempty_twoArcs_of_range H.1 H.2.2.2 (w.change.tour L) hpos' hs'
  have h := sub_pos.mpr (Saddle.weak_high_repels hp hq hα (a.paired H))
  rw [a.paired_duration H,a.integral_eq (w.change.tour_primitive L hno),w.reverse_integral hb] at h
  rw [hd,Real.exp_lt_one_iff]
  exact neg_pos.mp h

theorem neutral_profile (hb : c.B < 0) (hp : w.params.saddleRange) (hq : w.params.q ≠ -1)
    {m : Plane} {r : ℝ} (hm : c.field.eval m = 0) (hpos : 0 < m.2)
    (cases : (w.r < m.2 ∧ (w.params.α < 0 → Saddle.ResponseTest w.params)) ∨
      (Saddle.WeakPower.Profile w.params ∧ w.params.α = 0 ∧ ∃ s : Saddle.Shape w.params, Saddle.CubicWeak s))
    (hr : 0 < r)
    (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn c.field m) r = 1) : iteratedDeriv 2 (rayReturn c.field m) r < 0 := by
  let p := w.params
  let a := w.change.map m
  have he : p.field.eval a = 0 := w.change.equilibrium hm
  have hpos' : 0 < a.2 := by unfold a; rw [w.ordinate]; exact div_pos hpos w.hs
  obtain ⟨R⟩ := ray_visit hm hr hf (c.ray_up hm hpos hr)
  let e := w.oriented
  have hscale := w.pos_scale hb
  let L := w.change.tour R.L
  have hs : Surrounds (range L.z) a := by
    rw [w.change.tour_range]
    exact Conjugacy.surrounds_map _ (visit_mark R hm)
  obtain ⟨s⟩ := Saddle.nonempty_twoArcs_of_range hp.1 hp.2.2.2 L hpos' hs
  obtain ⟨g⟩ := visits (e.tour R.L) (fun t => by rw [w.reversed];exact s.pos _)
    (e.tour_primitive R.L R.hno)
  have hmid : p.A ∈ Ioo g.l g.h := by
    have h₁ := g.all (-s.a)
    have h₂ := g.all (-s.b)
    rw [w.reversed,neg_neg] at h₁ h₂
    exact ⟨h₁.1.trans_lt s.straddle.1,s.straddle.2.trans_le h₂.2⟩
  let line := w.rep.pull ((Saddle.Measure.upper p).line hp.1.ne')
  have hline : 0 < line.k := div_pos
    (mul_pos (sq_pos_of_ne_zero (inv_ne_zero ((Saddle.Measure.upper p).weight_ne _))) hp.1)
    (mul_pos hscale (w.rep_pos hb))
  let v : Response.ChartPair (c := (Saddle.chart p).back) e line p.A R.L :=
    ⟨g,hmid,w.rep.smooth,Side.pull_line _ w.rep _⟩
  obtain ⟨z,hz⟩ := R.oriented hline v.inside v.energies_pos.1 v.energies_pos.2
    (e.map.injective v.begin_visit) v.terminal
  have hv₁ : v.above := by
    intro y hy
    have h := hp.1.trans hy.1
    rw [back_damping,Saddle.chart_damping p h hp.2.2.2]
    exact neg_neg_of_pos (div_pos (mul_pos (sub_pos.mpr hy.1) (by linarith)) h)
  have hv₂ : v.below := by
    intro y hy
    have h := g.low.trans_le hy.1
    rw [back_damping,Saddle.chart_damping p h hp.2.2.2]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hy.2) (by linarith)) h)
  let i := v.upperData z.i hv₁ (v.times.1 hscale).1.symm
  let o := v.lowerData z.o hv₂ (v.times.1 hscale).2.symm
  let b := EnergyArc.loss z.i v.E
  obtain ⟨ht,hc⟩ := z.curvature_response (R.ret.smooth.of_le (by norm_num)) R.ret.fixed hn i.arc o.arc
  have ht' : b = EnergyArc.loss z.o v.E := ht
  have h₁ : (Saddle.Measure.upper p).y i.v.h = g.h := by
    have hj : i.v.h = g.h-p.A := i.height
    rw [hj]; change p.A+1*(g.h-p.A) = _;ring
  have h₂ : (Saddle.Measure.lower p).y o.v.h = g.l := by
    have hj : o.v.h = p.A-g.l := o.height
    rw [hj]; change p.A+(-1)*(p.A-g.l) = _;ring
  have hlt : o.curve.T b < i.curve.T b := by
    rcases cases.symm with ⟨H,ha,s,hs⟩ | ⟨hy,test⟩
    · have hv := Saddle.Measure.strict_profile H hs ha i o (h₂.symm ▸ g.low)
        ht.symm (z.o.landing.trans z.i.landing.symm)
      exact (congrArg o.curve.T ht').trans_lt (hv.trans_eq (congrArg i.curve.T ht'.symm))
    have hya : p.A < a.2 := by
      unfold a
      rw [w.ordinate]
      exact div_lt_div_of_pos_right hy w.hs
    have hrows : Saddle.SourceRows p g.l g.h a.2 := by
      obtain ⟨S⟩ := Saddle.hor.nonempty_span L (Saddle.hor_T p)
      have hlow : (L.z S.a).2 ≤ g.l := by
        have h₁ := S.lo (-(g.u g.l))
        simp only [height] at h₁
        rw [←w.reversed] at h₁
        exact h₁.trans_eq (g.uy _ (left_mem_Icc.mpr g.lh.le))
      have hhigh : g.h ≤ (L.z S.b).2 := by
        have h₁ := S.hi (-(g.u g.h))
        simp only [height] at h₁
        rw [←w.reversed] at h₁
        exact (g.uy _ (right_mem_Icc.mpr g.lh.le)).symm.trans_le h₁
      obtain ⟨h₁,h₂⟩ := Saddle.restoring_signs L hp.2.2.2 s.pos S a hs he
      have hz : p.R a.2 = 0 := by
        rw [Params.nullcline_of_mark hpos' he,p.field_nullcline hpos'.ne'] at he
        exact congrArg Prod.fst he
      exact ⟨⟨g.low,hmid.1⟩,hmid.2,hya,hz,fun _ h => h₁ _ ⟨hlow.trans h.1,h.2⟩,
        fun _ h => h₂ _ ⟨h.1,h.2.trans hhigh⟩⟩
    have hα : p.α < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (hrows.below p.A ⟨hmid.1.le,hya⟩))
      (show 0 < 1+p.A by linarith [hp.1])
    let y : Saddle.Waves p g.l g.h b :=
      { i := i.wave (Saddle.Measure.outer i hp hq) rfl
        e := o.wave (Saddle.Measure.inner o hp hq (h₂.symm ▸ g.low)) ht'
        rpos := i.v.duration_pos
        plus := by
          change i.v.p b = o.v.p b
          exact i.v.speed_start.1.trans ((congrArg o.v.p ht').trans o.v.speed_start.1).symm
        minus := by
          change i.v.n b = o.v.n b
          have he := z.o.landing.trans z.i.landing.symm
          exact i.v.speed_start.2.trans (((congrArg o.v.n ht').trans o.v.speed_start.2).trans
            (congrArg (fun x => Real.sqrt (2*x)) he)).symm
        hi := by
          change Saddle.height p ((Saddle.Measure.upper p).y (i.v.X 0)) = _
          rw [i.v.Xstop,h₁]
        he := by
          change Saddle.height p ((Saddle.Measure.lower p).y (o.v.X 0)) = _
          rw [o.v.Xstop,h₂]
        wi := rfl, we := rfl, si := rfl, se := rfl }
    obtain ⟨hlow,hgap⟩ := test hα hrows (s.paired hp).matched y
    rcases hlow with he | hi
    · exact Response.Order.Varying.low.compare_from_below i.curve (o.curve.take ht'.le) he y.rpos hgap
    obtain ⟨t,ht₀,ht₁⟩ := exists_between y.rpos
    exact (i.curve.first_variation (o.curve.take ht'.le) hi (right_mem_Ioc.mpr y.rpos)
      (fun u hu => (hgap u hu).le)).2 ⟨t,⟨ht₀,ht₁⟩,hgap t ⟨ht₀,ht₁⟩⟩
  rw [←ht] at hc
  rw [hc]
  exact mul_neg_of_pos_of_neg (mul_pos hz (Response.Q_pos i.arc.n_pos i.arc.p_gt)) (sub_neg.mpr hlt)

theorem neutral_response (hb : c.B < 0) (hp : w.params.saddleRange) (hq : w.params.q ≠ -1)
    (test : w.params.α < 0 → Saddle.ResponseTest w.params)
    {m : Plane} {r : ℝ} (hm : c.field.eval m = 0) (hy : w.r < m.2) (hr : 0 < r)
    (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn c.field m) r = 1) : iteratedDeriv 2 (rayReturn c.field m) r < 0 :=
  w.neutral_profile hb hp hq hm (w.hr.trans hy) (.inl ⟨hy,test⟩) hr hf hn

theorem neutral_hit (hb : c.B < 0) (hp : w.params.saddleRange) (hq : w.params.q ≠ -1)
    (test : w.params.α < 0 → Saddle.WaveTest w.params)
    {m : Plane} {r : ℝ} (hm : c.field.eval m = 0) (hy : w.r < m.2) (hr : 0 < r)
    (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn c.field m) r = 1) : iteratedDeriv 2 (rayReturn c.field m) r < 0 :=
  w.neutral_response hb hp hq (fun ha => Saddle.WaveTest.response (test ha)) hm hy hr hf hn

end Perko.Chart.Roots
end FourCycles
