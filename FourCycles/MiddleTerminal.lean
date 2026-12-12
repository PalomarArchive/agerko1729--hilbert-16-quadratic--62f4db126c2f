module

public import FourCycles.MiddleFold
public import FourCycles.MirrorMatched

@[expose] public section

/-!
# Reading the continued pattern on the affine clock

The return energies match by the intercept fit. Thus the
ratio read from the affine left response equals the ratio
read directly from the right speeds.
-/
namespace FourCycles.Shooting.Wing
open Set
noncomputable section
variable (w : Wing) {B s E H : ℝ}

theorem data (h : w.meets B E H s) : ∃ l < w.L, Nonempty (Data w.a (w.F (B,s)) E l) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v.h,hv,v.measured (fun _ hx => w.smoothA _ ⟨hx.1,hx.2.trans_lt hv⟩)
    (fun _ hx => w.analyticF _ ⟨hx.1,hx.2.trans_lt hv⟩) ?_⟩
  exact fun _ hx => w.pos _ ⟨hx.1,hx.2.trans_lt hv⟩

end
end FourCycles.Shooting.Wing

namespace FourCycles.Saddle.Middle.Gate
open Set Slide
noncomputable section
variable {p : Params} (h : Gate p) {q : Slide.Graph} {x : ℝ} {c : Slide.Clock}

theorem reads (hr : h.wing.increasing) (hc : MirrorClock c p.γ)
    (hm : h.wing.paired q 1 x) (hq : q.Regular x) (hx : 0 < q.duration x) :
    0 < h.wing.gap q 1 x ↔ 0 < (-Slide.gap q.path c) x := by
  obtain ⟨l,hl,⟨d⟩⟩ := h.wing.data hm
  let a := d.arc
  let T := a.τ (q.E x)
  have ht : 0 < T := a.duration_pos
  have he : T=Shooting.clock h.wing.a (h.wing.F (1-1,h.wing.fit q (1,x))) (q.E x) := rfl
  let z := d.profile (h.fold d hl) he
  have hz := h.affine d hl (sub_self _) he
  obtain ⟨_,_,v,hv,hv',_⟩ := hc.measure T ht
  have ha : z.z T=c.z T :=
    (Cubic.Ordinary.constant.equal (v := z.toVarying) (w := v.wave.toVarying)
      hz.fixed hv.fixed ⟨ht,le_rfl⟩).1.trans hv'.symm
  have hu := (arc_path a).1
  change Response.z (Slide.speed (q.E x)) (Slide.speed (h.wing.fixed q 1 x (q.E x)))=z.z T at hu
  rw [show h.wing.fixed q 1 x (q.E x)=q.N x from h.wing.value hm] at hu
  have hu' : q.path.z x = c.z T := hu.trans ha
  obtain ⟨k⟩ := hq.exists_local
  have hi : deriv (h.wing.fixed q 1 x) (q.E x)=Real.exp (-T) := a.energy.eq_of_nhds
  have hv : deriv k.M (q.E x)=Real.exp (-q.duration x) := by
    simpa only [k.τ_eq] using (k.energy hq).eq_of_nhds
  have hj : StrictMonoOn c.z (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t ht => (hc.unit t ht).value.continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro t ht
    have hy := hc.unit t ht
    rw [hy.value.deriv]; exact div_pos hy.advance hy.pos
  rw [h.wing.gap_eq q hm hr hq k,hi,hv,mul_pos_iff_of_pos_right hq.e,sub_pos,
    Real.exp_lt_exp,neg_lt_neg_iff,Pi.neg_apply,Slide.gap,neg_pos,sub_neg,hu']
  exact (hj.lt_iff_lt ht hx).symm

theorem pattern {m : Plane} (u : Matches (Measure.upper p) (Measure.lower p) (m.2-p.A) p.A)
    (hr : h.wing.increasing) (ho : h.wing.ordered) (hb : h.wing.bends u) (hs : h.wing.started u)
    (hc : MirrorClock c p.γ) : Slide.pattern (-Slide.gap (graph (Measure.upper p)).path c) u.L u.R := by
  have read (x : ℝ) (hx : x ∈ Icc u.L u.R) := h.reads hr hc
    (h.wing.throughout u hr hs ⟨zero_le_one,le_rfl⟩ hx) (u.active x hx).regular (u.active x hx).pos_time
  obtain ⟨x,y,z,hl,hxy,hyz,hz,h₁,h₂,h₃⟩ := h.wing.persists u hr ho hs hb
  have hx := read x ⟨hl,(hxy.trans hyz).le.trans hz⟩
  have hy := read y ⟨hl.trans hxy.le,hyz.le.trans hz⟩
  have hw := read z ⟨hl.trans (hxy.trans hyz).le,hz⟩
  exact ⟨x,y,z,hl,hxy,hyz,hz,le_of_not_gt (fun hv => h₁.not_gt (hx.mpr hv)),
    hy.mp h₂,le_of_not_gt (fun hv => h₃.not_gt (hw.mpr hv))⟩

end
end FourCycles.Saddle.Middle.Gate
