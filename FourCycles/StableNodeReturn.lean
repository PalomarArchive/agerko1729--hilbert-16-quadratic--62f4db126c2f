module

public import FourCycles.StableNodeSwitch
public import FourCycles.StableNodeWall
public import FourCycles.StableNodeRatio
public import FourCycles.SourceBack

@[expose] public section

/-!
# Neutral curvature via the node projection

Pull the signed energy section back through both affine changes.
Its scale and oriented flux are positive with the original clock.
-/

open Set
noncomputable section
namespace FourCycles.One.Stable.Node
open Return Response Perko Perko.Chart

private theorem det_mul (A B : Mat) : (A.mul B).det = A.det*B.det := by
  unfold Mat.mul Mat.det
  ring

theorem response {q p : Params} (d : Domain p) {m : Plane} {r : ℝ} (R₀ : Cross q m r)
    (h : Conjugacy q.field p.field) (A : h.AffineRep) (ht : h.scale < 0) (hd : A.A.det < 0)
    (hy : p.A < (h.map m).2) (hn : deriv (rayReturn q.field m) r = 1) :
    iteratedDeriv 2 (rayReturn q.field m) r < 0 := by
  have hp := d.H
  have hq : p.q ≠ -1 := by linarith [d.high]
  let a := h.map m
  have he : p.field.eval a = 0 := h.equilibrium R₀.zero
  have hya : p.A < a.2 := hy
  have hpos' := d.A.trans hya
  let R := R₀.visit
  let e := h.trans (Saddle.chart p).backChange
  let B : e.AffineRep := A.trans (Saddle.chart p).backRep
  have hscale : 0 < e.scale := mul_pos_of_neg_of_neg neg_one_lt_zero ht
  have hdet : 0 < B.A.det := by
    change 0 < ((Saddle.chart p).backRep.A.mul A.A).det
    rw [det_mul,back_det]
    exact mul_pos_of_neg_of_neg neg_one_lt_zero hd
  have rev (t : ℝ) : ((e.tour R.L).z t).2 = ((h.tour R.L).z (-t)).2 := by
    change ((Saddle.chart p).backChange.map (h.map (R.L.z (-1*h.scale*t)))).2 = _
    rw [back_apply,show (-1)*h.scale*t = h.scale*(-t) by ring]
    rfl
  let L := h.tour R.L
  have hs : Surrounds (range L.z) a := by
    rw [h.tour_range]
    exact Conjugacy.surrounds_map _ R₀.surrounds
  obtain ⟨s⟩ := Saddle.nonempty_twoArcs_of_range hp.1 hp.2.2.2 L hpos' hs
  obtain ⟨g⟩ := visits (e.tour R.L) (fun t => by rw [rev];exact s.pos _)
    (e.tour_primitive R.L R.hno)
  have hmid : p.A ∈ Ioo g.l g.h := by
    have h₁ := g.all (-s.a)
    have h₂ := g.all (-s.b)
    rw [rev,neg_neg] at h₁ h₂
    exact ⟨h₁.1.trans_lt s.straddle.1,s.straddle.2.trans_le h₂.2⟩
  let line := B.pull ((Saddle.Measure.upper p).line hp.1.ne')
  have hline : 0 < line.k := div_pos
    (mul_pos (sq_pos_of_ne_zero (inv_ne_zero ((Saddle.Measure.upper p).weight_ne _))) hp.1)
    (mul_pos hscale (hdet))
  let v : Response.ChartPair (c := (Saddle.chart p).back) e line p.A R.L :=
    ⟨g,hmid,B.smooth,Side.pull_line _ B _⟩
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
  have hgap := d.occupation (s.paired hp).matched
  obtain ⟨w⟩ := d.wall
  have hlt : o.curve.T b < i.curve.T b := by
    obtain ⟨hrows,hcut⟩ : Saddle.SourceRows p g.l g.h a.2 ∧
        (p.A*η p < g.l ∧ p.A*ξ p < g.l) := by
      obtain ⟨S⟩ := Saddle.hor.nonempty_span L (Saddle.hor_T p)
      have hlow : (L.z S.a).2 ≤ g.l := by
        have h₁ := S.lo (-(g.u g.l))
        simp only [height] at h₁
        rw [←rev] at h₁
        exact h₁.trans_eq (g.uy _ (left_mem_Icc.mpr g.lh.le))
      have hhigh : g.h ≤ (L.z S.b).2 := by
        have h₁ := S.hi (-(g.u g.h))
        simp only [height] at h₁
        rw [←rev] at h₁
        exact (g.uy _ (right_mem_Icc.mpr g.lh.le)).symm.trans_le h₁
      obtain ⟨h₁,h₂⟩ := Saddle.restoring_signs L hp.2.2.2 s.pos S a hs he
      have hz : p.R a.2 = 0 := by
        rw [Params.nullcline_of_mark hpos' he,p.field_nullcline hpos'.ne'] at he
        exact congrArg Prod.fst he
      have hv : (p.field.eval (L.z S.a)).2 = 0 := by simpa only [height] using S.bottom
      have hh := w.tangency he hpos' hs (mem_range_self S.a) hv
      have hc := w.cutoff (s.pos S.a) hh hgap
      refine ⟨?_,hc.1.trans_le hlow,hc.2.trans_le hlow⟩
      exact ⟨⟨g.low,hmid.1⟩,hmid.2,hya,hz,fun _ h => h₁ _ ⟨hlow.trans h.1,h.2⟩,
        fun _ h => h₂ _ ⟨h.1,h.2.trans hhigh⟩⟩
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
    have H := d.inputs hcut hgap hrows y
    exact DoubleParams.SourceInput.compare (o.curve.take ht'.le) i.curve y.rpos rfl H (y.joined hrows hp).end_eq
  rw [←ht] at hc
  rw [hc]
  exact mul_neg_of_pos_of_neg (mul_pos hz (Response.Q_pos i.arc.n_pos i.arc.p_gt)) (sub_neg.mpr hlt)

private theorem sign {p : Params} {m : Plane} (hp : p.saddleRange) (L : Loop p.field)
    (hs : Surrounds (range L.z) m) (hm : p.field.eval m = 0) (hy : p.A < m.2) : p.α < 0 := by
  obtain ⟨s⟩ := Saddle.nonempty_twoArcs_of_range hp.1 hp.2.2.2 L (hp.1.trans hy) hs
  obtain ⟨v⟩ := Saddle.hor.nonempty_span L (Saddle.hor_T p)
  have hu := v.lo s.a
  simp only [height] at hu
  have hh := (Saddle.restoring_signs L hp.2.2.2 s.pos v m hs hm).1 p.A
    ⟨hu.trans s.straddle.1.le,hy⟩
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hh) (add_pos zero_lt_one hp.1)

theorem negative {p : Params} {b : Positive.Profile} (hb : Positive.Represents p b)
    (hd : b.d < 0) (hc : ¬tilt p) : Neutral p := by
  intro m r c hn
  have H := p.saddleRange_of_positive (hb.A ▸ b.A_pos) (hb.q ▸ b.q_pos) (hb.q ▸ b.q_lt)
  obtain ⟨d,z,hq,hB,hrat⟩ := node hb hd (c.flights H) hc
  let φ := d.change.trans z.change
  let q := z.params
  have hscale : φ.scale < 0 := by
    change z.change.scale*1 < 0
    rw [mul_one]
    exact z.neg_scale hB
  let u : d.change.AffineRep :=
    ⟨Oblique.matrix p d.r,Oblique.shift p d.r,by rw [Oblique.matrix_det];exact abs_ne_zero.mpr d.det.ne',
      fun _ => rfl⟩
  let A : φ.AffineRep := u.trans z.affineRep
  have hdet : A.A.det < 0 := by
    change (z.matrix.mul (Oblique.matrix p d.r)).det < 0
    rw [det_mul,Oblique.matrix_det]
    apply mul_neg_of_neg_of_pos _ (abs_pos.mpr d.det.ne')
    dsimp [Roots.matrix,Mat.det]
    simpa only [zero_mul,sub_zero] using! mul_neg_of_neg_of_pos (z.neg_scale hB) (inv_pos.mpr z.hs)
  have hp : q.saddleRange := d.opposite_reg z hq.ne'
  have hC : q.C < 0 := by
    change d.v.C / d.v.B^2 < 0
    apply div_neg_of_neg_of_pos _ (sq_pos_of_neg hB)
    change p.q * (p.q*d.v.q-1) < 0
    apply mul_neg_of_pos_of_neg d.q
    linarith only [d.B_eq,hB,sub_pos.mp d.k]
  have hs : Surrounds (range (φ.tour c.L).z) (φ.map m) := by
    rw [φ.tour_range]
    exact Conjugacy.surrounds_map _ c.surrounds
  have he : q.field.eval (φ.map m) = 0 := φ.equilibrium c.zero
  have hy : 0 < (φ.map m).2 := by
    change 0 < (z.change.map (d.change.map m)).2
    rw [z.ordinate]
    exact div_pos (d.upper (enclosed_good c.surrounds c.zero) c.pos) z.hs
  have hv : p.field.trace m < 0 := by
    obtain ⟨v⟩ := Saddle.ray_data _ H c.zero c.pos c.ray.pos c.hit
    have hx := (Stable.rows v c.zero c.pos (sink_residue hb hd)).sink.2
    rw [Params.mark_trace H c.pos c.zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (add_pos zero_lt_one c.pos)) c.pos
  have ht : 0 < q.field.trace (φ.map m) := by
    change 0 < z.params.field.trace (z.change.map (d.change.map m))
    rw [z.trace,d.trace]
    exact div_pos_of_neg_of_neg hv (mul_neg_of_neg_of_pos hB z.hs)
  have hA : q.A < (φ.map m).2 := by
    rw [Params.mark_trace hp hy he] at ht
    exact sub_pos.mp (pos_of_mul_pos_left ((div_pos_iff_of_pos_right hy).mp ht) (add_pos zero_lt_one hy).le)
  have hα := sign hp (φ.tour c.L) hs he hA
  exact response (p := q) ⟨hp,hq,hrat,hα,hC⟩ c φ A hscale hdet hA hn

end FourCycles.One.Stable.Node

namespace FourCycles.One

theorem Stable.opposite_neutral {p : Params} {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : b.d < 0) : Neutral p := by
  by_cases ht : tilt p
  · intro m r c hn
    have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
    obtain ⟨d⟩ := Saddle.ray_data p H c.zero c.pos c.ray.pos c.hit
    exact opposite_curvature h hd (.inl ht) d c.zero c.pos hn
  exact Node.negative h hd ht

/-- The attracting case of §9, including the remaining tilt. -/
theorem attracting {p : Params} {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : b.d < 0) : ¬p.field.upperFour := by
  apply attracting_of_neutral h hd
  intro g w t ht
  obtain ⟨a,ha,hd⟩ := w.profile ht
  exact Stable.opposite_neutral ha hd

theorem larger_sink : Definite.LargerSink := fun _ _ h _ hd => attracting h hd

end FourCycles.One
end
