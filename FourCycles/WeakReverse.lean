module

public import FourCycles.SmallSimple
public import FourCycles.OppositeChart
public import FourCycles.Transit

@[expose] public section

/-!
# Weak focuses under reversal

A time-reversing normalization changes the sign of the
order-two Lyapunov certificate. On the source side of
the negative certificate the small cycle is simple.
-/

namespace FourCycles

open Set Filter
open scoped Topology

noncomputable section

namespace Confinement

variable {F : Field} {a : Plane}

theorem reversed_sink (hg : a∈F.good) (ht : 0<F.trace a) : F.reverse.attractingFocus a := by
  have he : F.reverse.trace a= -F.trace a := by
    unfold Field.trace Field.reverse Poly.negative Poly.dx Poly.dy
    ring
  have hd : F.reverse.det a=F.det a := by
    unfold Field.det Field.reverse Poly.negative Poly.dx Poly.dy
    ring
  refine ⟨⟨by rw [Field.eval_reverse,hg.1,neg_zero],?_⟩,by rw [he]; exact neg_neg_of_pos ht⟩
  rw [he,hd,neg_sq]
  exact hg.2

theorem reverse_hit {S : Set Plane} {x y : Plane} (h : F.FirstHit S x y) :
    F.reverse.FirstHit S y x := by
  obtain ⟨T,hT,z,h₀,h₁,hd,hh⟩ := h
  refine ⟨T,hT,fun t => z (T-t),by simpa using h₁,by simpa using h₀,?_,?_⟩
  · intro t ht
    have he := (hd (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).scomp t ((hasDerivAt_id' t).const_sub T)
    rw [Field.eval_reverse]
    simpa only [Function.comp_def,neg_one_smul] using he
  exact fun t ht => hh (T-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem HasRay.reverse {x : ℝ} (hr : HasRay F a x) :
    HasRay F.reverse a (rayReturn F a x) ∧ rayReturn F.reverse a (rayReturn F a x)=x := by
  have hh := reverse_hit hr.hit
  have he := rayReturn_eq hr.pos hh
  refine ⟨⟨hr.pos',he.symm ▸ hr.pos,?_,?_,?_⟩,he⟩
  · rw [Field.eval_reverse]; exact neg_ne_zero.mpr hr.stop
  · rw [Field.eval_reverse,he]; exact neg_ne_zero.mpr hr.start
  rwa [he]

theorem source_sign (hg : a∈F.good) (ht : 0<F.trace a) :
    ∀ᶠ x in 𝓝 (0:ℝ), HasRay F a x → 0<delta F a x := by
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (sink_sign (reversed_sink hg ht))
  filter_upwards [Iio_mem_nhds hε] with x hx hr
  by_contra! hn
  have hy := sub_nonpos.mp hn
  obtain ⟨hu,hv⟩ := hr.reverse
  have hd := hh (show dist (rayReturn F a x) 0 < ε by
    rw [Real.dist_eq,sub_zero,abs_of_pos hr.pos']; exact hy.trans_lt hx) hu
  rw [delta,hv] at hd
  exact (sub_neg.mp hd).not_ge hy

theorem LyapOrder.small_source (P : LyapOrder F a 2) (h : ZeroTrace F a) (hP : P.c < 0)
    {L : ℝ} (hL : 0 < L) :
    ∀ᶠ d : Flow.Data in 𝓝 (Flow.coefficients F,a), d.2 ∈ (Flow.field d.1).good →
      0 < (Flow.field d.1).trace d.2 →
      (∀ x ∈ Ioo 0 L, HasRay (Flow.field d.1) d.2 x) →
      ∃ x ∈ Ioo 0 L, SimpleRoot (delta (Flow.field d.1) d.2) x := by
  obtain ⟨H⟩ := h.sectionFlow
  let f := Signed.gap H
  let v := (Flow.coefficients F,a)
  have hf := Signed.gap_analytic H
  have hd : radialJet f 2 (v,0) ≠ 0 := ith_nonzero (LyapOrder.analytic H) (P.order h H)
  obtain ⟨ε,hε,he⟩ := prod_radius (hf.eventually_analyticAt.and
    (((radialJet_analytic 2 hf).continuousAt.eventually_ne hd).and (Signed.physical H)))
  obtain ⟨g,hg,hg',hfac⟩ := P.leading h H
  have hp : g 0 < 0 := by rw [hg']; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.Tpos hP) P.pos
  have hneg : ∀ᶠ r in 𝓝[>] (0:ℝ), f (v,r) < 0 := by
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds,
      ((hg.eventually_lt continuousAt_const hp).filter_mono nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with r hr hr' hr''
    change f (v,r) = _ at hr
    rw [hr]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr'') hr'
  obtain ⟨r,hr,h₀⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min ε L) from
    Ioo_mem_nhdsGT (lt_min hε hL)).and hneg).exists
  have hx {x : ℝ} (hx : x ∈ Ioc 0 r) : |x| < ε := by
    rw [abs_of_pos hx.1]
    exact hx.2.trans_lt (lt_min_iff.mp hr.2).1
  have hu : r ∈ Ioc 0 r := ⟨hr.1,le_rfl⟩
  have hneg' : ∀ᶠ d in 𝓝 v, f (d,r) < 0 :=
    (((mem_of_mem_nhds he) r (hx hu)).1.continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl).eventually_lt continuousAt_const h₀
  filter_upwards [he,hneg'] with d hd hp hs ht hc
  let F := Flow.field d.1
  let y (x : ℝ) := f (d,x)
  have hrL := (lt_min_iff.mp hr.2).2
  have heq (x : ℝ) (ht : x ∈ Ioc 0 r) : delta F d.2 x = x*y x :=
    (hd x (hx ht)).2.2 ht.1 hs.1
  obtain ⟨l,hl,hl'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 r from Ioo_mem_nhdsGT hr.1).and
    ((source_sign hs ht).filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := hl' (hc l ⟨hl.1,hl.2.trans hrL⟩)
  rw [heq l ⟨hl.1,hl.2.le⟩] at h₁
  have hsub : Icc l r ⊆ Ioc 0 r := fun _ h => ⟨hl.1.trans_le h.1,h.2⟩
  have han (z : ℝ) (hz : z ∈ Icc l r) : AnalyticAt ℝ y z :=
    ((hd z (hx (hsub hz))).1).comp (analyticAt_const.prod analyticAt_id)
  obtain ⟨x,hm,hx₀,hx'⟩ := simple_between hl.2 han (fun z hz => (hd z (hx (hsub hz))).2.1)
    (mul_neg_of_pos_of_neg (pos_of_mul_pos_right h₁ hl.1.le) hp)
  have he : delta F d.2 =ᶠ[𝓝 x] fun r => r*y r := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with z hz
    exact heq z (hsub (Ioo_subset_Icc_self hz))
  have hder := ((hasDerivAt_id' x).fun_mul (han x (Ioo_subset_Icc_self hm)).differentiableAt.hasDerivAt)
  refine ⟨x,⟨hl.1.trans hm.1,hm.2.trans hrL⟩,?_,?_⟩
  · rw [heq x (hsub (Ioo_subset_Icc_self hm)),hx₀,mul_zero]
  · rw [he.deriv_eq,hder.deriv,hx₀,mul_zero,zero_add]
    exact mul_ne_zero (hl.1.trans hm.1).ne' hx'


end Confinement

namespace Perko.Chart.Roots

open Confinement

variable {c : Chart} (w : c.Roots)

def weakScale (c : Chart) : Plane →L[ℝ] Plane := (Mat.mk 1 0 0 c.B).linear

theorem weakScale_eq (z : Plane) : weakScale c z = (z.1,c.B*z.2) := by
  change (1*z.1+0*z.2,0*z.1+c.B*z.2)=_
  simp

theorem zoom_scale (m z : Plane) (r : ℝ) :
    (zoom w.params.field (w.change.map m) (w.change.scale*r)).eval (weakScale c z) =
      w.change.scale • weakScale c ((zoom c.field m r).eval z) := by
  have hmap : w.change.map m=w.matrix.apply m := by
    change w.matrix.apply m+0=_
    rw [add_zero]
  have hs : w.change.scale = (c.B*w.s)⁻¹ := rfl
  rw [hmap,hs,weakScale_eq,weakScale_eq]
  have hn := w.B_ne
  have hp := w.hs.ne'
  apply Prod.ext <;>
    dsimp [Field.eval,zoom,dilatePoly,Poly.eval,Poly.dx,Poly.dy,params,Params.field,
      matrix,Mat.apply,Chart.field] <;> simp only [w.sum,zero_mul,zero_add,add_zero] <;>
    field_simp
  ring

def weakCurve (z : ℝ → Plane) (t : ℝ) : Plane := weakScale c (z (w.change.scale*t))

theorem zoom_curve {m : Plane} {r t : ℝ} {z : ℝ → Plane}
    (h : HasDerivAt z ((zoom c.field m r).eval (z (w.change.scale*t))) (w.change.scale*t)) :
    HasDerivAt (w.weakCurve z)
      ((zoom w.params.field (w.change.map m) (w.change.scale*r)).eval (w.weakCurve z t)) t := by
  have hd := ((weakScale c).hasFDerivAt.comp_hasDerivAt _ h).scomp t
    ((hasDerivAt_id' t).const_mul w.change.scale)
  rw [mul_one] at hd
  change HasDerivAt _ ((zoom _ _ _).eval (weakScale c (z _))) _
  rw [w.zoom_scale]
  exact hd

theorem zoom_spin {m : Plane} (hz : ZeroTrace c.field m)
    (hz' : ZeroTrace w.params.field (w.change.map m)) :
    w.weakCurve (spin c.field m (1,0)) = spin w.params.field (w.change.map m) (1,0) := by
  have hp : (zoom w.params.field (w.change.map m) 0).Solution (w.weakCurve (spin c.field m (1,0))) := by
    intro t
    have hd := w.zoom_curve (hz.ode (1,0) (w.change.scale*t))
    simpa only [mul_zero] using hd
  exact hp.unique (hz'.ode (1,0)) (a := 0) (by simp [weakCurve,spin,weakScale_eq])

/-- The two powers of the radial scaling in the rate are
offset by one power from the change of time. -/
def weakOrder {m : Plane} (hz : ZeroTrace c.field m) (hz' : ZeroTrace w.params.field (w.change.map m))
    (P : LyapOrder w.params.field (w.change.map m) 2) : LyapOrder c.field m 2 where
  E r z := P.E (w.change.scale*r) (weakScale c z)
  C x := w.change.scale*P.C (w.change.scale*x.1,weakScale c x.2)
  K x := P.K (w.change.scale*x.1,x.2)
  c := w.change.scale*P.c
  nz := mul_ne_zero w.change.nz P.nz
  pos := by simpa using P.pos
  contC := continuous_const.mul (P.contC.comp
    ((continuous_const.mul continuous_fst).prodMk ((weakScale c).continuous.comp continuous_snd)))
  contK := P.contK.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  rate := by
    intro r t z hd
    have he (s : ℝ) : w.change.scale*(s/w.change.scale)=s := by field_simp [w.change.nz]
    have hv := w.zoom_curve (t := t/w.change.scale) (r := r) (m := m) (z := z) (by rwa [he])
    have hp := (P.rate _ hv).comp t ((hasDerivAt_id' t).div_const w.change.scale)
    simp only [weakCurve,Function.comp_def,he] at hp
    convert! hp using 1
    field_simp [w.change.nz]
  ends := by
    intro r x
    simpa only [weakScale_eq,mul_zero] using P.ends (w.change.scale*r) x
  ref := by
    intro t
    have hv := congrFun (w.zoom_spin hz hz') (t/w.change.scale)
    rw [weakCurve,show w.change.scale*(t/w.change.scale)=t by field_simp [w.change.nz]] at hv
    rw [mul_zero,hv,P.ref]

theorem reverse_lyap {m : Plane} (hB : c.B<0) (hzt : ZeroTrace c.field m)
    (hzt' : ZeroTrace w.params.field (w.change.map m)) (_hmark : c.field.eval m = 0)
    (h : ∃ P : LyapOrder w.params.field (w.change.map m) 2, 0<P.c) :
    ∃ P : LyapOrder c.field m 2, P.c<0 := by
  obtain ⟨P,hp⟩ := h
  exact ⟨w.weakOrder hzt hzt' P,mul_neg_of_neg_of_pos
    (inv_lt_zero.mpr (mul_neg_of_neg_of_pos hB w.hs)) hp⟩

end Perko.Chart.Roots

end
end FourCycles
