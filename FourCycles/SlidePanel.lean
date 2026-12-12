module

public import FourCycles.SlideGerm
public import FourCycles.ShotSample

@[expose] public section

/-! # Normalizing the exterior by duration, along a closed strip -/
namespace FourCycles.Slide
open Set Filter
open scoped Topology ContDiff
noncomputable section

structure Face (v : Path) (h : ℝ) : Prop where
  motion : ∀ x ∈ Ioo 0 h, Motion v x
  pos : ∀ x ∈ Ioo 0 h, 0 < v.t x
  clock : ∀ x ∈ Ioo 0 h, 0 < v.u x
  advance : ∀ x ∈ Ioo 0 h, 0 < A (v.t x) (v.z x)
  short : ∀ r > 0, ∃ x ∈ Ioo 0 h, v.t x < r
  long : ∀ r > 0, ∃ x ∈ Ioo 0 h, r < v.t x

def select (v : Path) (h : ℝ) := Function.invFunOn v.t (Ioo 0 h)
def target (v : Path) (h : ℝ) := Slide.clock v (select v h)

namespace Face
variable {v : Path} {h x t : ℝ} (k : Face v h)
include k

theorem inc : StrictMonoOn v.t (Ioo 0 h) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (k.motion x hx).time.continuousAt.continuousWithinAt)
  intro x hx
  have hu := interior_subset hx
  rw [(k.motion x hu).time.deriv]
  exact mul_pos (k.motion x hu).pos (k.clock x hu)

theorem onto : SurjOn v.t (Ioo 0 h) (Ioi 0) := by
  intro r hr
  obtain ⟨a,ha,ha'⟩ := k.short r hr
  obtain ⟨b,hb,hb'⟩ := k.long r hr
  have hab : a < b := (k.inc.lt_iff_lt ha hb).mp (ha'.trans hb')
  have hi : Icc a b ⊆ Ioo 0 h := fun _ hc => ⟨ha.1.trans_le hc.1,hc.2.trans_lt hb.2⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab.le
    (fun x hx => (k.motion x (hi hx)).time.continuousAt.continuousWithinAt) ⟨ha'.le,hb'.le⟩
  exact ⟨x,hi hx,he⟩

theorem right (ht : 0 < t) : v.t (select v h t)=t := k.onto.rightInvOn_invFunOn ht
theorem in_range (ht : 0 < t) : select v h t ∈ Ioo 0 h := k.onto.mapsTo_invFunOn ht
theorem left (hx : x ∈ Ioo 0 h) : select v h (v.t x)=x := k.inc.injOn.leftInvOn_invFunOn hx

theorem equal (hx : x ∈ Ioo 0 h) : (target v h).z (v.t x)=v.z x := congrArg v.z (k.left hx)

theorem unit (ht : 0 < t) (hi : ContinuousAt (select v h) t) : Unit (target v h) t := by
  have hx := k.in_range ht
  have ha := k.advance _ hx
  rw [k.right ht] at ha
  exact (k.motion _ hx).unit (k.clock _ hx) ha hi
    ((eventually_gt_nhds ht).mono fun _ hx => k.right hx)

end Face

structure Panel (v : ℝ → Path) (I : Set ℝ) (h : ℝ) : Prop where
  ok : ∀ s ∈ I, Face (v s) h
  duration : ∀ s ∈ I, ∀ x ∈ Ioo 0 h, germ I (fun p => (v p.1).t p.2) (s,x)
  ratio : ∀ s ∈ I, ∀ x ∈ Ioo 0 h, germ I (fun p => (v p.1).z p.2) (s,x)

namespace Panel
variable {v : ℝ → Path} {I : Set ℝ} {s h t : ℝ} (f : Panel v I h)
include f

theorem index (hs : s ∈ I) (ht : 0 < t) :
    germ I (fun p => select (v p.1) h p.2) (s,t) := by
  have k := f.ok s hs
  let x := select (v s) h t
  have hx : x ∈ Ioo 0 h := k.in_range ht
  have he : (v s).t x=t := k.right ht
  obtain ⟨g,hg,heq⟩ := f.duration s hs x hx
  have hu : g (s,x)=t := (heq.self_of_nhds hs).symm.trans he
  let d := fun p : Plane × ℝ => g (p.1.1,p.2)-p.1.2
  have hm : ContDiffAt ℝ ω d ((s,t),x) := by
    have hq : ContDiffAt ℝ ω (fun p : Plane × ℝ => (p.1.1,p.2)) ((s,t),x) := by fun_prop
    exact (hg.contDiffAt.comp ((s,t),x) hq).sub contDiffAt_fst.snd
  have hd := (k.motion x hx).time.congr_of_eventuallyEq (local_slice heq hs).symm
  have hp := mul_pos (k.motion x hx).pos (k.clock x hx)
  have hi : d ((s,t),x)=0 := sub_eq_zero.mpr hu
  obtain ⟨a,ha,hsm,hf,_⟩ := Quarter.Parabolic.implicit_cut (by simp) hm hi (hd.sub_const t) hp.ne'
  have ha' : ∀ᶠ p in 𝓝 (s,t), a p ∈ Ioo 0 h :=
    hsm.continuousAt.eventually_mem (by rw [ha]; exact isOpen_Ioo.mem_nhds hx)
  have hc : Tendsto (fun p : Plane => (p.1,a p)) (𝓝 (s,t)) (𝓝 (s,x)) := by
    rw [←ha]
    exact (continuousAt_fst.prodMk hsm.continuousAt).tendsto
  refine ⟨a,hsm.analyticAt,?_⟩
  filter_upwards [ha',hf,hc.eventually heq] with p h₁ h₂ h₃ hs'
  have hv : (v p.1).t (a p) = p.2 := (h₃ hs').trans (sub_eq_zero.mp h₂)
  exact (congrArg (select (v p.1) h) hv.symm).trans ((f.ok p.1 hs').left h₁)

theorem profile (hs : s ∈ I) (ht : 0 < t) :
    germ I (fun p => (target (v p.1) h).z p.2) (s,t) :=
  (f.ratio s hs _ ((f.ok s hs).in_range ht)).comp (f.index hs ht) hs

theorem unit (hs : s ∈ I) (ht : 0 < t) : Unit (target (v s) h) t :=
  (f.ok s hs).unit ht ((f.index hs ht).slice hs).continuousAt

end Panel
end
end FourCycles.Slide
