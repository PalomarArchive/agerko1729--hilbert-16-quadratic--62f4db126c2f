module

public import FourCycles.DensityPrimitive
public import FourCycles.SwingMutation

@[expose] public section

/-!
# Kernel and turning-height formulas for a mechanical swing

This is the variation identity of Section 6 and its strict infinitesimal
ordering in the deformation of Sections 8–9. The formulas use the physical
coordinate and allow zero damping at launch.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.Shooting
open Response
variable {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {E H c x : ℝ}

/-- Derivative in energy of an observable evaluated at a fixed section. -/
private theorem section_deriv {Y W : Flight.Family} {t : ℝ → ℝ} {m : ℝ}
    (ht : ContDiffAt ℝ ω t E) (hy : ContDiffAt ℝ ω Y (E,t E)) (hw : ContDiffAt ℝ ω W (E,t E))
    (he : ∀ᶠ u in 𝓝 E, Y (u,t u) = 0) (hd : DX W (E,t E) = m * DX Y (E,t E)) :
    HasDerivAt (fun u => W (u,t u)) (D W (E,t E)-m*D Y (E,t E)) E := by
  have h := (Flight.event_deriv (hy.differentiableAt (by simp)) (ht.differentiableAt (by simp))).unique
    ((hasDerivAt_const E (0:ℝ)).congr_of_eventuallyEq he)
  refine (Flight.event_deriv (hw.differentiableAt (by simp)) (ht.differentiableAt (by simp))).congr_deriv ?_
  change D Y (E,t E)+deriv t E*DX Y (E,t E)=0 at h
  change D W (E,t E)+deriv t E*DX W (E,t E) = _
  rw [hd]
  linear_combination m*h

structure ForceVariation (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c E h : ℝ) where
  d : Data a (f c) E h
  W : Flight.Family
  motion : d.v.Motion W (φ f c)
  slope : d.v.R 0 = deriv (output a (f c)) E
  value : varOutput a f c E = d.v.R 0 * d.v.diffRow W 0
  rate : HasDerivAt (fun y => varOutput a f c y/deriv (output a (f c)) y)
    (d.v.diffRow (d.v.corrected W (φ f c)) 0) E
  turn_dir : -f c h * deriv (fun s => turnAt a (f s) E) c =
    d.v.U d.v.h * (W (E,d.v.out d.v.h) - W (E,d.v.out 0))
  turn_energy : -f c h * deriv (turnAt a (f c)) E = d.v.U d.v.h

namespace Run
variable {v : Voyage a (f c) E H} (w : Run a f (c,E) v)

theorem variation {h : ℝ} (hs : Smooth a f c v.h) (d : Data a (f c) E h) (hh : v.h = h)
    (hy : d.v.Y = w.freeze.y) (hv : d.v.V = w.freeze.V) (ho : d.v.out = v.out) (hr : d.v.ret = v.ret) :
    Nonempty (ForceVariation a f c E h) := by
  have he := d.height.trans hh.symm
  have reg (x) (hx : x ∈ Icc 0 d.v.h) (t : ℝ) (ht : t = d.v.out x ∨ t = d.v.ret x) :
      w.Regular ((c,E),t) ∧ 0 < column d.v.Y d.v.V d.v.a d.v.b (E,t) := by
    have h₁ : x ∈ Icc 0 v.h := he ▸ hx
    rcases ht with rfl|rfl
    · have h₂ := d.v.yo _ hx
      rw [hy] at h₂
      exact ⟨w.regular hs h₁ (ho.symm ▸ v.out_in h₁) h₂,(d.v.labels hx).1⟩
    have h₂ := d.v.yr _ hx
    rw [hy] at h₂
    exact ⟨w.regular hs h₁ (hr.symm ▸ v.ret_in h₁) h₂,(d.v.labels hx).2⟩
  have col (q : Plane) (hq : w.Regular ((c,q.1),q.2)) :
      column d.v.Y d.v.V d.v.a d.v.b q = w.K q := by
    rw [hy,hv,d.drag,d.force]
    exact column_eq hq
  have near (x) (hx : x ∈ Icc 0 d.v.h) (t : ℝ) (ht : t = d.v.out x ∨ t = d.v.ret x) :
      ∀ᶠ q in 𝓝 (E,t), w.Regular ((c,q.1),q.2) ∧ w.K q ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := reg x hx t ht
    rw [col (E,t) h₁] at h₂
    have hp : ContinuousAt (fun q : Plane => ((c,q.1),q.2)) (E,t) := by fun_prop
    have hK : ContinuousAt w.K (E,t) := (h₁.det_smooth (0,1)).continuousAt.comp_of_eq hp rfl
    exact (hp.eventually h₁.near).and (hK.eventually_ne h₂.ne')
  have hm : d.v.Motion w.W (φ f c) := by
    refine ⟨fun x hx => (φ_smooth (hs _ (he ▸ hx)).2).continuousAt,?_,?_⟩
    · intro x hx t ht
      obtain ⟨h₁,h₂⟩ := (near x hx t ht).self_of_nhds
      exact smooth_W h₁ h₂
    intro x hx t ht
    filter_upwards [near x hx t ht] with q hq
    rw [Traversal.coeff,col _ hq.1,hy]
    exact W_rate hq.1 hq.2
  obtain ⟨u⟩ := w.events
  let T := fun y => u.R (c,y)
  have ht : ContDiffAt ℝ ω T E := u.hr.comp E (contDiffAt_const.prodMk contDiffAt_id)
  have h₀ := left_mem_Icc.mpr d.v.pos.le
  have h₁ := right_mem_Icc.mpr d.v.pos.le
  have hl : d.v.out 0 = 0 := by rw [ho,v.out_eq (left_mem_Icc.mpr v.height.le),v.A₀]
  have ht₁ : d.v.ret 0 = T E := by
    rw [hr,v.ret_eq (left_mem_Icc.mpr v.height.le),v.B₀]
    exact u.finish.symm
  have hp : d.v.out d.v.h = v.c := by rw [ho,he,v.out_eq (right_mem_Icc.mpr v.height.le),v.A₁]
  have hR : d.v.R 0 = w.K (E,T E) := by
    rw [Traversal.R,col _ (reg 0 h₀ _ (Or.inr rfl)).1,ht₁]
  have hU : d.v.U d.v.h = w.K (E,v.c) := by
    rw [Traversal.U,col _ (reg _ h₁ _ (Or.inl rfl)).1,hp]
  have hL := near_start (w := w) hs
  have hB := near_done u hs
  have hstart : ∀ᶠ y in 𝓝 E, w.W (y,0)=0 := by
    filter_upwards [hL] with y h
    rw [W,h.2.1,zero_div]
  have hquot : (fun y => varOutput a f c y/deriv (output a (f c)) y) =ᶠ[𝓝 E]
      fun y => w.W (y,T y)-w.W (y,0) := by
    filter_upwards [hB,hstart] with y h h'
    rw [h',sub_zero,W,show T y = u.R (c,y) from rfl,h.2.1,h.2.2]
  have hsect (t : ℝ → ℝ) (ht : ContDiffAt ℝ ω t E) (hi : t E = d.v.out 0 ∨ t E = d.v.ret 0)
      (hz : ∀ᶠ y in 𝓝 E, w.freeze.y (y,t y) = 0) :
      HasDerivAt (fun y => w.W (y,t y)) (d.v.corrected w.W (φ f c) (E,t E)) E := by
    have hY : ContDiffAt ℝ ω d.v.Y (E,t E) := by
      rcases hi with hi|hi
      · rw [hi]; exact (d.v.ko _ h₀).position
      rw [hi]; exact (d.v.kr _ h₀).position
    rw [←hy] at hz
    exact section_deriv ht hY (hm.smooth _ h₀ _ hi) hz (hm.rate _ h₀ _ hi).self_of_nhds
  have hslope := hR.trans hB.self_of_nhds.2.2
  have hH : ContDiffAt ℝ ω (heightMap a f) (c,E) := u.smoothH.congr_of_eventuallyEq (u.height_agrees w hs)
  refine ⟨⟨d,w.W,hm,hslope,?_,?_,?_,?_⟩⟩
  · have hval : varOutput a f c E/d.v.R 0 = d.v.diffRow w.W 0 := by
      rw [Traversal.diffRow,hslope,hl,ht₁]
      exact hquot.self_of_nhds
    exact ((div_eq_iff (d.v.labels h₀).2.ne').mp hval).trans (mul_comm _ _)
  · have hlo := hsect (fun _ => 0) contDiffAt_const (Or.inl hl.symm) (hL.mono fun _ h => h.1)
    have hhi := hsect T ht (Or.inr ht₁.symm) (hB.mono fun _ h => h.1)
    rw [Traversal.diffRow,hl,ht₁]
    exact (hhi.sub hlo).congr_of_eventuallyEq hquot
  · have hD : deriv (fun s => turnAt a (f s) E) c = fderiv ℝ (heightMap a f) (c,E) (1,0) :=
      (derivative_D hH).deriv
    have hn := (hU ▸ (d.v.labels h₁).1).ne'
    rw [hp,hl,hstart.self_of_nhds,sub_zero,hU,W,mul_div_cancel₀ _ hn,hD]
    exact hh ▸ at_turn u hs (1,0)
  have hD : deriv (turnAt a (f c)) E = fderiv ℝ (heightMap a f) (c,E) (0,1) :=
    (derivative_DX hH).deriv
  rw [hU,hD]
  exact hh ▸ at_turn u hs (0,1)

end Run

namespace Swing
variable (z : Swing a (f c) E H) (hs : Smooth a f c z.h) (hd : ∀ x ∈ Ioc 0 z.h, 0 < a x)
include z hs

theorem var_smooth : ContDiffAt ℝ ω (varOutput a f c) E := by
  have hi : ContDiffAt ℝ ω (fun y => (c,y)) E := contDiffAt_const.prodMk contDiffAt_id
  have h := (z.smooth (p := (c,E)) hs).1
  apply ((smooth_D h).comp E hi).congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.eventually (h.eventually (by simp))] with y hy
  exact (derivative_D hy).deriv

include hd

theorem force_variation : Nonempty (ForceVariation a f c E z.h) := by
  have ha : ∀ x ∈ Icc 0 z.h, ContDiffAt ℝ ω a x := fun x hx => (hs _ hx).1
  have hb : ∀ x ∈ Icc 0 z.h, ContDiffAt ℝ ω (f c) x := fun x hx =>
    (hs _ hx).2.comp x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨v,hv⟩ := z.voyage
  change v.h = z.h at hv
  have h : Smooth a f c v.h := hv.symm ▸ hs
  obtain ⟨w⟩ := Voyage.run (p := (c,E)) (b := f) v h
  obtain ⟨d,hy,hu,ho,hr⟩ := z.measured_run ha hb hd hv w.freeze
  exact w.variation h d hv hy hu ho hr

theorem variation_pos (hf : ∀ x ∈ Ioo 0 z.h, 0 < φ f c x) : 0 < varOutput a f c E := by
  obtain ⟨u⟩ := z.force_variation hs hd
  rw [u.value]
  exact mul_pos (u.d.v.labels (left_mem_Icc.mpr u.d.v.pos.le)).2
    (u.motion.positive (by rw [u.d.height];exact hf))

theorem mixed_pos (h₀ : varOutput a f c E = 0)
    (hφ : StrictMonoOn (fun x => φ f c x/a x) (Ioo 0 z.h))
    (hu : ∀ d : Data a (f c) E z.h, d.curve.Upward) :
    0 < deriv (varOutput a f c) E := by
  obtain ⟨u⟩ := z.force_variation hs hd
  have hslope := (u.d.v.labels (left_mem_Icc.mpr u.d.v.pos.le)).2
  have hz : u.d.v.diffRow u.W 0 = 0 :=
    (mul_eq_zero.mp (u.value.symm.trans h₀)).resolve_left hslope.ne'
  have hpos := u.motion.covariance hz (by rw [u.d.drag,u.d.height]; exact hφ)
    (u.d.v.increasing u.d.curve (hu _) rfl rfl)
  rw [u.slope] at hslope
  have hm : ContDiffAt ℝ ω (Shooting.output a (f c)) E :=
    (z.smooth (p := (c,E)) hs).1.comp E (contDiffAt_const.prodMk contDiffAt_id)
  have hi : ContDiffAt ℝ ω (deriv (Shooting.output a (f c))) E := hm.derivWithin le_top
  have hd := u.rate.unique (((z.var_smooth hs).differentiableAt (by simp)).hasDerivAt.div
    (hi.differentiableAt (by simp)).hasDerivAt hslope.ne')
  rw [hd,h₀,zero_mul,sub_zero] at hpos
  exact pos_of_mul_pos_left (by simpa using (lt_div_iff₀ (sq_pos_of_pos hslope)).mp hpos) hslope.le

end Swing

namespace ForceVariation
variable {h : ℝ} (u : ForceVariation a f c E h)

theorem integral :
    varOutput a f c E = u.d.v.R 0 * ∫ x in 0..u.d.v.h, (1/u.d.v.R x-1/u.d.v.U x)*φ f c x := by
  rw [u.value,u.motion.integral.1];rfl

theorem turn :
    -f c h * deriv (fun s => turnAt a (f s) E) c = -u.d.v.U u.d.v.h * ∫ x in 0..u.d.v.h, φ f c x/u.d.v.U x := by
  rw [u.turn_dir,u.motion.integral.2,mul_neg,neg_mul]

end ForceVariation

end FourCycles.Shooting
end
