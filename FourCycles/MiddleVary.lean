module

public import FourCycles.MiddleTrial

@[expose] public section

/-! # A positive mixed variation opens the multiplier gap -/
namespace FourCycles.Shooting.Wing
open Set Filter Flight.Implicit
open scoped Topology ContDiff
noncomputable section

variable (w : Wing) (q : Slide.Graph) {t x B : ℝ}

def track (ν : ℝ → ℝ) (u : Plane) := w.M ((u.1,ν u.1),u.2)
def variation (ν : ℝ → ℝ) (B E : ℝ) := deriv (fun u => w.track ν (u,E)) B
def ordered : Prop :=
  ∀ {B E H : ℝ}, B ∈ Ioc 0 1 → ∀ ν : ℝ → ℝ, ContDiffAt ℝ ω ν B → w.meets B E H (ν B) →
    w.variation ν B E = 0 → 0 < deriv (w.variation ν B) E

theorem opens (hr : w.increasing) (ho : w.ordered) (ht : t ∈ Ico 0 1)
    (h : w.paired q t x) (hq : q.Regular x) : deriv (fun a => w.gap q a x) t < 0 := by
  let B := 1-t
  have hB : B ∈ Ioc 0 1 := ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  let ν := fun u : ℝ => w.fit q (1-u,x)
  have he (u : ℝ) : ν (1-u)=w.fit q (u,x) := by simp [ν]
  have hi := w.trial q h hr hq
  have hn : ContDiffAt ℝ ω ν B := by
    have hv : ContDiffAt ℝ ω (w.fit q) (1-B,x) := by simpa only [B,sub_sub_cancel] using hi.fit
    exact hv.comp B (f := fun u : ℝ => (1-u,x)) (by fun_prop)
  have hm : w.meets B (q.E x) (q.N x) (ν B) := by rw [show ν B=w.fit q (t,x) from he t];exact h
  let z := (B,q.E x)
  let k := w.track ν
  have hs : ContDiffAt ℝ ω k z := by
    have hm' : ContDiffAt ℝ ω w.M ((B,ν B),q.E x) := by rw [show ν B=w.fit q (t,x) from he t];exact w.pair_smooth q h
    exact hm'.comp z ((contDiffAt_fst.prodMk (hn.comp z (f := Prod.fst) contDiffAt_fst)).prodMk contDiffAt_snd)
  have hv : (fun u => k (u,q.E x)) =ᶠ[𝓝 B] fun _ => q.N x := by
    have hu : Tendsto (fun u : ℝ => (1-u,x)) (𝓝 B) (𝓝 (t,x)) := by
      have ha : ContinuousAt (fun u : ℝ => (1-u,x)) B := by fun_prop
      simpa [B] using ha.tendsto
    filter_upwards [hu.eventually hi.matchEq] with u hu
    change w.M ((1-(1-u),ν u),q.E x)-q.N x=0 at hu
    simpa only [sub_sub_cancel,sub_eq_zero] using! hu
  have hz : w.variation ν B (q.E x)=0 := by
    change deriv (fun u => k (u,q.E x)) B=0
    rw [hv.deriv_eq];simp
  have hj := ho hB ν hn hm hz
  have h₁ : w.variation ν B =ᶠ[𝓝 (q.E x)] fun E => Response.D k (B,E) := by
    have hc : ContinuousAt (fun E => (B,E)) (q.E x) := by fun_prop
    filter_upwards [hc.tendsto.eventually (hs.eventually (by simp))] with E hE
    exact (Response.derivative_D hE).deriv
  rw [h₁.deriv_eq,(Response.derivative_DX (Response.smooth_D hs)).deriv,Response.commute hs] at hj
  have h₂ : (fun a => w.gap q a x) =ᶠ[𝓝 t]
      fun a => Response.DX k (1-a,q.E x)*deriv q.E x - deriv q.N x := by
    have hv : ContinuousAt (fun a : ℝ => ((a,x),w.fit q (a,x))) t := by
      have hh : ContinuousAt (fun a : ℝ => (a,x)) t := by fun_prop
      exact hh.prodMk (hi.fit.continuousAt.comp (f := fun a : ℝ => (a,x)) hh)
    have hu : ContinuousAt (fun a : ℝ => (1-a,q.E x)) t := by fun_prop
    filter_upwards [hv.tendsto.eventually (hi.reg.eventually (by simp)),
      hu.tendsto.eventually (hs.eventually (by simp))] with a ha hb
    have hf := ((Response.derivative_DX hb).comp x hq.E.differentiableAt.hasDerivAt).sub
      hq.N.differentiableAt.hasDerivAt
    have he' : (fun E => k (1-a,E)) ∘ q.E - q.N =
        (fun y => w.displacement q ((a,y),w.fit q (a,x))) := by
      ext y
      change w.M ((1-a,ν (1-a)),q.E y)-q.N y=_
      rw [he]
      rfl
    exact (direction ha).unique (hf.congr_of_eventuallyEq (EventuallyEq.of_eq he'.symm))
  have hd := ((Response.derivative_D (Response.smooth_DX hs)).comp t
    ((hasDerivAt_id' t).const_sub 1)).mul_const (deriv q.E x)
  have hp := ((hd.sub_const (deriv q.N x)).congr_of_eventuallyEq h₂).deriv
  rw [hp]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hj (by norm_num)) hq.e

end
end FourCycles.Shooting.Wing
