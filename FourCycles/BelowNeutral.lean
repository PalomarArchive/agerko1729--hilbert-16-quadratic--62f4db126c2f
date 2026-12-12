module

public import FourCycles.BelowSlopes

@[expose] public section

/-!
# Transfer of slope comparison to ray curvature below both roots

Sampling in remaining duration puts the exterior and middle
ordinates in opposite orders. This holds whether the swing across
the section is ordinary, touches K, or goes beyond K.
-/

open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams.BelowData
noncomputable section
open Return Response
variable {p : DoubleParams} {hp : p.regular} {m : Plane} {r : ℝ} (d : p.BelowData hp m r)

theorem floor (hq : 1 < p.q) : Below.floor p < d.v.rows.l := by
  rw [d.bottom]
  apply (div_lt_iff₀ (by linarith : 0 < 2*p.q+1)).mpr
  linarith only [d.restricted (by linarith)]

theorem marked_increasing : StrictMonoOn d.i.y (Ioo 0 d.time) := by
  intro x hx y hy hxy
  have h := row_decreasing d.i.v hx hy hxy
  change 1 + -1*d.i.v.X x < 1 + -1*d.i.v.X y
  linarith only [h]

theorem marked_input (hq : 1 < p.q) (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
    d.i.y t ∈ Ioo (Below.floor p) 1 ∧ d.i.curve.input t = p.slope (d.i.y t) := by
  have h := d.i.v.X_interior ht
  rw [d.i.height] at h
  have hy : d.i.y t ∈ Ioo (Below.floor p) 1 := by
    change Below.floor p < 1 + -1*d.i.v.X t ∧ 1 + -1*d.i.v.X t < 1
    constructor <;> linarith only [h.1,h.2,d.floor hq]
  exact ⟨hy,d.i.input hp ht ((Below.floor_pos p hq).trans hy.1) hy.2.ne (hy.2.trans hp.1).ne⟩

def o (hw : d.v.rows.h < p.K) := (d.ordinary hw).o

theorem ordinary_curvature (hw : d.v.rows.h < p.K) (hn : deriv (rayReturn p.field m) r = 1)
    (hi : PrimaryInput d.time d.i.curve.input (d.o hw).curve.input) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  have hz : d.i.curve.z d.time = (d.o hw).curve.z d.time := by
    have ho := (d.o hw).v.data.1
    have hi := d.i.v.data.1
    erw [← d.duration hn,d.s.o.landing] at ho
    rw [d.s.i.landing] at hi
    exact hi.trans ho.symm
  have ht := PrimaryInput.ordinary d.i.curve (d.o hw).curve d.i.v.duration_pos (d.duration hn) hi hz
  obtain ⟨k,hk,he⟩ := (d.ordinary hw).curvature hn
  rw [he]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)

private theorem first_signed {r b : ℝ} (q : Response.Order.Signed b) (p : Response.Order.Varying r)
    (hr : 0 < r) (h : r = b) (hi : PrimaryInput r p.input q.input) (hz : p.z r = q.z r) :
    q.T r < p.T r := by
  subst b
  exact q.first_variation p hr hi hz

theorem cut_curvature (v : Trial.Segment d.trial.v (p.K-1)) (hn : deriv (rayReturn p.field m) r = 1)
    (hi : PrimaryInput d.time d.i.curve.input v.curve.input) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  have ht := first_signed v.curve d.i.curve d.i.v.duration_pos (d.duration hn) hi (d.middle_match v hn).symm
  obtain ⟨k,hk,he⟩ := d.middle_curvature v hn
  rw [he]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)

theorem of_inputs (hq : 1 < p.q) (hs : ∀ y ∈ Ioc p.K d.v.rows.h, p.slope y < 1/4)
    (hn : deriv (rayReturn p.field m) r = 1)
    (hi : ∀ {u v e i : ℝ → ℝ}, StrictMonoOn u (Ioo 0 d.time) → StrictAntiOn v (Ioo 0 d.time) →
      (∀ t ∈ Ioo 0 d.time, u t ∈ Ioo (Below.floor p) 1 ∧ e t = p.slope (u t)) →
      (∀ t ∈ Ioo 0 d.time, v t ∈ Ioo 1 p.K ∧ i t = p.slope (v t)) → PrimaryInput d.time e i) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  have hh : Ioo 0 d.time ⊆ Ioo 0 (EnergyArc.loss d.s.o d.v.E) := by rw [d.duration hn]
  rcases lt_or_ge d.v.rows.h p.K with hw | hw
  · let v := d.o hw
    have hdec : StrictAntiOn v.y (Ioo 0 d.time) := by
      intro x hx y hy hxy
      have he := row_decreasing v.v (hh hx) (hh hy) hxy
      change 1 + 1*v.v.X y < 1 + 1*v.v.X x
      linarith only [he]
    apply d.ordinary_curvature hw hn
    apply hi d.marked_increasing hdec (d.marked_input hq)
    intro t ht
    have he := v.v.X_interior (hh ht)
    rw [v.height] at he
    change 0 < v.v.X t ∧ v.v.X t < d.v.rows.h-1 at he
    have hy : v.y t ∈ Ioo 1 p.K := by
      change 1 < 1+1*v.v.X t ∧ 1+1*v.v.X t < p.K
      constructor <;> linarith only [he.1,he.2,hw]
    exact ⟨hy,v.input hp (hh ht) (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne⟩
  let v := d.middle hs hw hn
  have hdec : StrictAntiOn v.X (Ioo 0 d.time) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (v.X_deriv (hh ht)).continuousAt.continuousWithinAt)
    intro t ht
    have hx := hh (interior_subset ht)
    rw [(v.X_deriv hx).deriv]
    exact inv_lt_zero.mpr (v.rate_neg (v.X_interior hx))
  have hanti : StrictAntiOn (fun t => 1+v.X t) (Ioo 0 d.time) :=
    fun _ hx _ hy hxy => add_lt_add_right (hdec hx hy hxy) _
  exact d.cut_curvature v hn (hi d.marked_increasing hanti (d.marked_input hq)
    (fun t ht => ⟨d.middle_row v (hh ht),d.middle_input v (hh ht)⟩))

include d

theorem monotone_neutral (hq : 1 < p.q) (hL : 0 < p.L) (hv : 0 < p.V) (h : Below.monotoneRange p)
    (hn : deriv (rayReturn p.field m) r = 1) : iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  have s : Below.Range p := ⟨hp,hq,d.residue,hv⟩
  have hr := d.graph.below_ratio hp hq hL hv.le d.mark
  exact d.of_inputs hq (fun y hy => (below_high hp hq hL s.hu hr hy.1).trans (p.gamma_lt hp)) hn
    (fun hu hv he hi => s.inputs h hu hv he hi)

theorem small_neutral (hq : 1 < p.q) (hQ : p.q ≤ 2) (hL : 0 < p.L) (hv : 0 < p.V)
    (hn : deriv (rayReturn p.field m) r = 1) : iteratedDeriv 2 (rayReturn p.field m) r < 0 :=
  d.monotone_neutral hq hL hv ((Below.Range.mk hp hq d.residue hv).monotone_of_small hQ d.mark d.graph) hn

end
end FourCycles.DoubleParams.BelowData
