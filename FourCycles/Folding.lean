module

public import FourCycles.PhysicalCurve
public import FourCycles.ResponseSection
public import FourCycles.ResponseCompare

@[expose] public section

/-!
# Folding a measured traversal for the tests on lines

The primitive of damping supplies the common height scale. The
constructor does not impose a bound on the slope at the section.
-/

namespace FourCycles.Response.Traversal
open Set Filter
open scoped Topology
noncomputable section

variable {M τ : ℝ → ℝ} {E r : ℝ} (v : Traversal M τ E)

theorem Xstart : v.X (τ E) = 0 := by rw [← v.start, v.XT (left_mem_Icc.mpr v.pos.le)]
theorem Xstop : v.X 0 = v.h := by
  simpa only [v.stop] using v.XT (right_mem_Icc.mpr v.pos.le)

theorem speed_start : v.p (τ E) = Real.sqrt (2*E) ∧ v.n (τ E) = Real.sqrt (2*M E) := by
  have hf : v.f (E,0) = E := v.initial.self_of_nhds
  have hg : v.g (E,0) = M E := v.final.self_of_nhds
  simp [p,n,speed,v.Xstart,hf,hg]

theorem speed_stop : v.p 0 = 0 ∧ v.n 0 = 0 := by
  have hh := right_mem_Icc.mpr v.pos.le
  simp [p,n,speed,v.Xstop,v.energy_f hh,v.energy_g hh,energy,←v.turn,v.rest]

theorem speed_cont : ContinuousOn v.p (Icc 0 (τ E)) ∧ ContinuousOn v.n (Icc 0 (τ E)) := by
  have hs : MapsTo v.X (Icc 0 (τ E)) (Icc 0 v.h) := fun _ h => v.X_mem h
  exact ⟨(continuousOn_const.mul (v.energies.1.comp v.X_cont hs)).sqrt,
    (continuousOn_const.mul (v.energies.2.comp v.X_cont hs)).sqrt⟩

structure Folding where
  H : ℝ → ℝ
  W : ℝ → ℝ
  S : ℝ → ℝ
  origin : H 0 = 0
  height : ∀ x ∈ Icc 0 v.h, HasDerivAt H (v.a x) x
  folded : ∀ x ∈ Ioo 0 v.h, v.force x = W (H x)
  slope : ∀ u ∈ Ioc 0 (H v.h), HasDerivAt W (S u) u

namespace Folding
variable {v} (f : v.Folding) {t x : ℝ}

theorem inc : StrictMonoOn f.H (Icc 0 v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h => (f.height _ h).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(f.height _ (Ioo_subset_Icc_self hx)).deriv]
  exact v.damping _ (Ioo_subset_Ioc_self hx)

theorem interior (hx : x ∈ Ioo 0 v.h) : f.H x ∈ Ioo 0 (f.H v.h) :=
  ⟨f.origin ▸ f.inc ⟨le_rfl,v.pos.le⟩ (Ioo_subset_Icc_self hx) hx.1,
    f.inc (Ioo_subset_Icc_self hx) ⟨v.pos.le,le_rfl⟩ hx.2⟩

theorem input_eq (hx : x ∈ Ioo 0 v.h) : v.slope x = f.S (f.H x) := by
  have he : v.force =ᶠ[𝓝 x] f.W ∘ f.H :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ h => f.folded _ h
  have hd := (f.slope _ (Ioo_subset_Ioc_self (f.interior hx))).comp x
    (f.height _ (Ioo_subset_Icc_self hx))
  rw [Traversal.slope,(hd.congr_of_eventuallyEq he).deriv,
    mul_div_cancel_right₀ _ (v.damping _ (Ioo_subset_Ioc_self hx)).ne']

def U := f.H ∘ v.X

theorem Uc : ContinuousOn f.U (Icc 0 (τ E)) :=
  ContinuousOn.comp (fun _ h => (f.height _ h).continuousAt.continuousWithinAt)
    v.X_cont (fun _ h => v.X_mem h)

theorem Ud (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt f.U (-v.p t*v.n t/(v.p t+v.n t)) t := by
  have hx := v.X_interior ht
  have ha := v.damping _ (Ioo_subset_Ioc_self hx)
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  have hp' := hn.trans hp
  apply ((f.height _ (Ioo_subset_Icc_self hx)).comp t (v.X_deriv ht)).congr_deriv
  change v.a (v.X t)*(-v.a (v.X t)*(1/v.p t+1/v.n t))⁻¹ = _
  field_simp; ring

end Folding
end
end FourCycles.Response.Traversal

namespace FourCycles.Response.Side.Data
open Set Filter
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {M τ : ℝ → ℝ} {E h r : ℝ}
  (d : s.Data M τ E h)

theorem zcont : ContinuousOn d.v.z (Icc 0 (τ E)) := by
  have h := Order.extend d.curve.zcont d.curve.toCurve.z_zero
  have he : d.curve.z 0 = 0 := by
    change d.v.z 0 = 0
    simp [d.v.z_eq,d.v.speed_stop.1,d.v.speed_stop.2]
  have hh := Function.update_eq_self 0 d.curve.z
  rw [he] at hh
  rwa [hh] at h

/-- Both folds can be placed at the same duration without casts on
the functions appearing in the comparisons. -/
def wave (f : d.v.Folding) (hr : r = τ E) : Order.Wave r where
  toCurve := (d.curve.take hr.le).toCurve
  U := f.U
  p := d.v.p
  n := d.v.n
  W := f.W
  S := f.S
  Uc := hr.symm ▸ f.Uc
  pc := hr.symm ▸ d.v.speed_cont.1
  nc := hr.symm ▸ d.v.speed_cont.2
  zc := by change ContinuousOn d.v.z _; rw [hr]; exact d.zcont
  zero := by rw [hr,Traversal.Folding.U,Function.comp_apply,d.v.Xstart,f.origin]
  p0 := d.v.speed_stop.1
  n0 := d.v.speed_stop.2
  speeds _ ht := d.v.velocities ⟨ht.1,ht.2.trans_eq hr⟩
  ratio t _ := d.v.z_eq t
  companion t ht := by
    change d.v.σ t = _
    rw [Traversal.σ,f.folded _ (d.v.X_interior ⟨ht.1,ht.2.trans_eq hr⟩)]
    rfl
  value _ ht := f.input_eq (d.v.X_interior ⟨ht.1,ht.2.trans_eq hr⟩)
  slope x hx := by
    rw [Traversal.Folding.U,Function.comp_apply,d.v.Xstop] at hx
    exact f.slope _ hx
  Ud _ ht := f.Ud ⟨ht.1,ht.2.trans_eq hr⟩
  pd t ht := by
    have ht' : t ∈ Ioo 0 (τ E) := ⟨ht.1,ht.2.trans_eq hr⟩
    have he := (d.v.speed_derivatives ht').1
    rw [f.folded _ (d.v.X_interior ht')] at he
    exact he
  nd t ht := by
    have ht' : t ∈ Ioo 0 (τ E) := ⟨ht.1,ht.2.trans_eq hr⟩
    have he := (d.v.speed_derivatives ht').2
    rw [f.folded _ (d.v.X_interior ht')] at he
    exact he

end
end FourCycles.Response.Side.Data
