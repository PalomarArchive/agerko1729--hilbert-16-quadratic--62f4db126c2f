module

public import FourCycles.ShotDivergence
public import FourCycles.SlideRate

@[expose] public section

/-!
# Terminal data when moving the transverse section

The original and each nearby shot coincide on their common
time interval. Expressing them by one extended orbit gives
the derivative of both the terminal point and the divergence
integral, without division by the damping.
-/

namespace FourCycles.Slide
open Set Filter
open scoped Topology
noncomputable section

variable {F : Field} {w : Plane} {m : ℝ}

open Classical in
def divergence (F : Field) (w : Plane) (m : ℝ) :=
  if h : Nonempty (Shot F w m) then h.some.trace else 0

theorem Shot.divergence (q : Shot F w m) : divergence F w m=q.trace := by
  have h : Nonempty (Shot F w m) := ⟨q⟩
  obtain ⟨hd,he⟩ := h.some.agrees q
  rw [Slide.divergence,dif_pos h,Shot.trace,Shot.trace,←hd]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.some.pos.le]
  exact fun t ht => congrArg F.trace (he ht)

theorem Shot.point (q : Shot F w m) (hr : (F.eval w).2=0)
    (hs : 0 < (m-w.2)*acc F w) :
    (∀ᶠ x in 𝓝 m, Nonempty (Shot F w x)) ∧
    HasDerivAt (fun x => (Slide.terminal F w x).2)
      (((F.eval (q.z q.d)).2)⁻¹ • F.eval (q.z q.d)) m ∧
    HasDerivAt (Slide.divergence F w) (F.trace (q.z q.d)/(F.eval (q.z q.d)).2) m := by
  have htube := q.tube (p := m) (c := fun _ => Flow.coefficients F) (w := fun _ => w)
    (m := id) analyticAt_const analyticAt_const analyticAt_id (Filter.Eventually.of_forall (fun _ => hr)) hs
  change AnalyticAt ℝ (Slide.terminal F w) m ∧ (∀ᶠ x in 𝓝 m, Nonempty (Shot F w x)) at htube
  let T := fun x => (Slide.terminal F w x).1
  have hd : HasDerivAt T (deriv T m) m := htube.1.differentiableAt.fst.hasDerivAt
  have he : T m=q.d := congrArg Prod.fst q.terminal
  obtain ⟨f,U,hU,δ,hδ,heq,hf⟩ := Flow.analytic_along (Flow.coefficients F) q.pos.le q.ode
  rw [q.start] at hU heq
  let z := fun t => f ((Flow.coefficients F,w),t)
  have hmem := mem_of_mem_nhds hU
  have ho (t : ℝ) (ht : t ∈ Ioo (-δ) (q.d+δ)) : HasDerivAt z (F.eval (z t)) t :=
    ((hf _ hmem).2 t ht).2
  have hzd : z q.d=q.z q.d := heq _ ⟨q.pos.le,le_rfl⟩
  have hclose : ∀ᶠ x in 𝓝 m, (Slide.terminal F w x).2=z (T x) ∧
      (z (T x)).2=x ∧ Slide.divergence F w x=∫ t in 0..T x, F.trace (z t) := by
    filter_upwards [htube.2,hd.continuousAt.eventually_lt_const (show T m < q.d+δ by rw [he]; linarith)]
      with x hx hb
    let p := hx.some
    have ht : T x=p.d := congrArg Prod.fst p.terminal
    rw [ht] at hb ⊢
    have hz : EqOn p.z z (Icc 0 p.d) := by
      apply Field.segment_unique p.ode
        (fun t h => ho t ⟨by linarith only [hδ,h.1],h.2.trans_lt hb⟩)
      exact p.start.trans (hf _ hmem).1.symm
    have hv := hz ⟨p.pos.le,le_rfl⟩
    refine ⟨(congrArg Prod.snd p.terminal).trans hv,?_,?_⟩
    · rw [←hv,p.endrow]
    rw [p.divergence,Shot.trace]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.pos.le]
    exact fun t ht => congrArg F.trace (hz ht)
  have hi : q.d ∈ Ioo (-δ) (q.d+δ) := ⟨by linarith [q.pos],by linarith⟩
  have hz := (ho (T m) (he.symm ▸ hi)).scomp m hd
  rw [he,hzd] at hz
  have hn := right_ne_zero_of_mul (q.forward q.d ⟨q.pos,le_rfl⟩).ne'
  have hv : deriv T m=((F.eval (q.z q.d)).2)⁻¹ := by
    have hv : HasDerivAt (fun x => (z (T x)).2) (deriv T m*(F.eval (q.z q.d)).2) m := hz.snd
    have hh := (hv.congr_of_eventuallyEq (hclose.mono fun _ h => h.2.1.symm)).unique (hasDerivAt_id' m)
    change deriv T m*(F.eval (q.z q.d)).2=1 at hh
    exact eq_inv_of_mul_eq_one_left hh
  rw [hv] at hz
  refine ⟨htube.2,hz.congr_of_eventuallyEq (hclose.mono fun _ h => h.1),?_⟩
  have hc : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hv' (t : ℝ) (ht : t ∈ Ioo (-δ) (q.d+δ)) : ContinuousAt (fun u => F.trace (z u)) t :=
    hc.continuousAt.comp (ho t ht).continuousAt
  have hint : ContinuousOn (fun u => F.trace (z u)) (uIcc 0 q.d) := by
    rw [uIcc_of_le q.pos.le]
    exact fun t ht => (hv' t ⟨by linarith [ht.1],by linarith [ht.2]⟩).continuousWithinAt
  have hg : HasDerivAt (fun x => ∫ t in 0..x, F.trace (z t)) (F.trace (z q.d)) q.d :=
    intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
      ((show ContinuousOn (fun u => F.trace (z u)) (Ioo (-δ) (q.d+δ)) from
        fun t ht => (hv' t ht).continuousWithinAt).stronglyMeasurableAtFilter isOpen_Ioo _ hi) (hv' _ hi)
  rw [hzd,←he] at hg
  have h' := (hg.comp m hd).congr_of_eventuallyEq (hclose.mono fun _ h => h.2.2)
  rw [hv,he] at h'
  exact h'

end
end FourCycles.Slide
