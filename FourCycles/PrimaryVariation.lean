module

public import FourCycles.FirstBarrier
public import FourCycles.RayCorrection
public import FourCycles.DoubleRotation
public import FourCycles.FlightSlope

@[expose] public section

/-!
# Strict first variation on an upper primary pair

The two slopes are sampled at the same remaining duration. An
upward crossing of the exterior input relative to the interior
persists strictly by the global primary curvature test.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams
open Response.Order (Varying Curve)

variable {p : DoubleParams} {H r : ℝ}

theorem primaryCurvature.exterior (h : p.primaryCurvature H) :
    StrictAntiOn p.slope (Ioi p.K) := by
  exact strictAntiOn_of_deriv_neg (convex_Ioi _) (fun y hy =>
    (differentiableAt_of_deriv_ne_zero (h.1 y hy).2.ne).continuousAt.continuousWithinAt)
    (fun y hy => (h.1 y (interior_subset hy)).2)

theorem primaryCurvature.middle (h : p.primaryCurvature H) {s t : ℝ}
    (hs : 1 < s) (hst : s < t) (ht : t < p.K) (hv : H ≤ p.slope t) :
    p.slope t < p.slope s := by
  have hm (y : ℝ) (hy : y ∈ Icc s t) : y ∈ Ioo 1 p.K := ⟨hs.trans_le hy.1,hy.2.trans_lt ht⟩
  have hd (y : ℝ) (hy : y ∈ Icc s t) : DifferentiableAt ℝ p.slope y := by
    have h₁ := sub_ne_zero.mpr (hm y hy).1.ne'
    have h₂ := sub_ne_zero.mpr (hm y hy).2.ne
    have ha := mul_ne_zero h₁ h₂
    have hb := pow_ne_zero 2 h₁
    have hc := pow_ne_zero 2 h₂
    unfold slope B A b
    fun_prop
  let f := fun y => p.slope t-p.slope y
  have hder (y : ℝ) (hy : y ∈ Icc s t) : HasDerivAt f (-deriv p.slope y) y :=
    (hd y hy).hasDerivAt.const_sub _
  by_contra! hn
  have he := Excursion.upcross hst (fun y hy => (hder y hy).differentiableAt) (by
    intro y hy hzero
    rw [(hder y hy).deriv]
    exact neg_pos.mpr (h.2 y (hm y hy) (hv.trans_eq (sub_eq_zero.mp hzero)))) (sub_nonneg.mpr hn)
  simp [f] at he

/-- Pointwise properties of the two sampled slopes. -/
structure PrimaryInput (r : ℝ) (e i : ℝ → ℝ) : Prop where
  strict : StrictMonoOn e (Ioo 0 r)
  switch : ∀ s t, 0 < s → s < t → t < r → i s ≤ e s → i t < e t

theorem primaryCurvature.inputs (h : p.primaryCurvature H) {u v e i : ℝ → ℝ}
    (hu : StrictAntiOn u (Ioo 0 r)) (hv : StrictMonoOn v (Ioo 0 r))
    (he : ∀ t ∈ Ioo 0 r, p.K < u t ∧ e t = p.slope (u t))
    (hi : ∀ t ∈ Ioo 0 r, v t ∈ Ioo 1 p.K ∧ i t = p.slope (v t)) : PrimaryInput r e i := by
  have hmono : StrictMonoOn e (Ioo 0 r) := by
    intro s hs t ht hst
    rw [(he s hs).2,(he t ht).2]
    exact h.exterior (he t ht).1 (he s hs).1 (hu hs ht hst)
  refine ⟨hmono,?_⟩
  intro s t hs hst ht hle
  have hs' : s ∈ Ioo 0 r := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Ioo 0 r := ⟨hs.trans hst,ht⟩
  have hp : H < e t := by rw [(he t ht').2]; exact (h.1 _ (he t ht').1).1
  rcases lt_or_ge (i t) H with hlt | hgt
  · exact hlt.trans hp
  apply lt_trans _ (hle.trans_lt (hmono hs' ht' hst))
  rw [(hi t ht').2] at hgt ⊢
  rw [(hi s hs').2]
  exact h.middle (hi s hs').1.1 (hv hs' ht' hst) (hi t ht').1.2 hgt

theorem response_input_agree (e i : Curve r) (hz : ∀ t ∈ Ioo 0 r, e.z t = i.z t) :
    ∀ t ∈ Ioo 0 r, e.input t = i.input t := by
  have ha (t : ℝ) (ht : t ∈ Ioo 0 r) : e.a t = i.a t := by
    have hx : e.x =ᶠ[𝓝 t] i.x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact congrArg _ (hz y hy)
    have he := hx.deriv_eq
    rw [(e.xd ht).deriv,(i.xd ht).deriv,hz t ht] at he
    exact add_left_cancel he
  intro t ht
  have hx : e.a =ᶠ[𝓝 t] i.a := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact ha y hy
  have he := hx.deriv_eq
  rw [(e.ad ht).deriv,(i.ad ht).deriv,hz t ht,ha t ht] at he
  linarith only [he]

theorem PrimaryInput.ordinary {b : ℝ} (e : Varying r) (i : Varying b) (hr : 0 < r)
    (heq : r = b) (h : PrimaryInput r e.input i.input) (hz : e.z r = i.z r) : i.T r < e.T r := by
  subst b
  have hr' : r ∈ Ioc 0 r := ⟨hr,le_rfl⟩
  have hsw : e.toCurve.Upward i.toCurve :=
    fun s t hs hst ht he => (h.switch s t hs hst ht he.le).le
  have hle := e.toCurve.before_switch i.toCurve hsw hr' hz.le
  apply (e.first_variation i (e.upward_of_mono h.strict.monotoneOn) hr'
    (fun t ht => hle t (Ioo_subset_Ioc_self ht))).2
  by_contra! hn
  have he := response_input_agree e.toCurve i.toCurve
    (fun t ht => le_antisymm (hle t (Ioo_subset_Ioc_self ht)) (hn t ht))
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  obtain ⟨s,hs,hst⟩ := exists_between ht
  exact (he t ⟨ht,ht'⟩).not_gt (h.switch s t hs hst ht' (he s ⟨hs,hst.trans ht'⟩).ge)

theorem row_decreasing {M τ : ℝ → ℝ} {E : ℝ} (v : Response.Traversal M τ E) :
    StrictAntiOn v.X (Ioo 0 (τ E)) := by
  intro s hs t ht hst
  have hs' := Ioo_subset_Icc_self hs
  have ht' := Ioo_subset_Icc_self ht
  apply (v.decreasing.lt_iff_gt (v.X_mem hs') (v.X_mem ht')).mp
  rw [v.TX hs',v.TX ht']
  exact hst

namespace RayData
variable {hp : p.regular} {m : Plane} (d : p.RayData hp m r)

theorem marked_decreasing : StrictAntiOn d.i.y (Ioo 0 d.time) := by
  intro s hs t ht hst
  have he := row_decreasing d.i.v hs ht hst
  change p.K+1*d.i.v.X t < p.K+1*d.i.v.X s
  linarith only [he]

theorem marked_input (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
    p.K < d.i.y t ∧ d.i.curve.input t = p.slope (d.i.y t) := by
  have hy : p.K < d.i.y t := by
    change p.K < p.K+1*d.i.v.X t
    linarith only [(d.i.v.X_interior ht).1]
  exact ⟨hy,d.i.input hp ht (zero_lt_one.trans (hp.1.trans hy)) (hp.1.trans hy).ne' hy.ne'⟩

theorem ordinary_inputs (h : p.primaryCurvature H) (hl : 1 < d.v.rows.l)
    (hn : deriv (rayReturn p.field m) r = 1) :
    PrimaryInput d.time d.i.curve.input (d.o hl).curve.input := by
  let q := d.o hl
  have hs : Ioo 0 d.time ⊆ Ioo 0 (Return.EnergyArc.loss d.s.o d.v.E) := by rw [d.duration hn]
  apply h.inputs (v := q.y) d.marked_decreasing _ d.marked_input
  · intro t ht
    have hv := q.v.X_interior (hs ht)
    rw [q.height] at hv
    have hy : q.y t ∈ Ioo 1 p.K := by
      change 1 < p.K + -1*q.v.X t ∧ p.K + -1*q.v.X t < p.K
      constructor <;> linarith only [hv.1,hv.2,hl]
    exact ⟨hy,q.input hp (hs ht) (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne⟩
  intro s hs' t ht hst
  have he := row_decreasing q.v (hs hs') (hs ht) hst
  change p.K + -1*q.v.X s < p.K + -1*q.v.X t
  linarith only [he]

theorem ordinary_curvature (h : p.primaryCurvature H) (hl : 1 < d.v.rows.l)
    (hn : deriv (rayReturn p.field m) r = 1) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  have hz : d.i.curve.z d.time = (d.o hl).curve.z d.time := by
    change d.i.v.z (Return.EnergyArc.loss d.s.i d.v.E) = (d.o hl).v.z d.time
    have hm := d.s.identity.eq_of_nhds
    simp only [Function.comp_apply,d.w.ret.fixed,d.s.initial] at hm
    exact d.i.v.data.1.trans ((congrArg (fun y => Response.z (Real.sqrt (2*d.v.E))
      (Real.sqrt (2*y))) hm).trans ((d.o hl).v.data.1.symm.trans
        (congrArg (d.o hl).v.z (d.duration hn).symm)))
  apply d.curvature_neg hl hn
  exact PrimaryInput.ordinary d.i.curve (d.o hl).curve d.i.v.duration_pos (d.duration hn)
    (d.ordinary_inputs h hl hn) hz

end RayData

end FourCycles.DoubleParams
