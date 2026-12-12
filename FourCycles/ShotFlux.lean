module

public import FourCycles.ShotTube
public import FourCycles.ShotSign

@[expose] public section

/-! # Variation of the energy at a section with turning position -/
namespace FourCycles.Slide
open Filter Set Return
open scoped Topology ContDiff
noncomputable section

variable {F : Field} {m a : ℝ} {w : ℝ → Plane}

def outlet (F : Field) (w : ℝ → Plane) (m a : ℝ) := terminal F (w a) m

theorem Shot.local_data (q : Shot F (w a) m) (hw : AnalyticAt ℝ w a)
    (hr : ∀ᶠ x in 𝓝 a, (F.eval (w x)).2=0)
    (hs : 0 < (m-(w a).2)*acc F (w a)) :
    AnalyticAt ℝ (outlet F w m) a ∧ ∀ᶠ x in 𝓝 a, Nonempty (Shot F (w x) m) :=
  q.tube (c := fun _ => Flow.coefficients F) (m := fun _ => m) analyticAt_const hw analyticAt_const hr hs

def line (m x : ℝ) : Plane := (x,m)

theorem line_flux (F : Field) (m x : ℝ) : flux F (line m) x=(F.eval (x,m)).2 := by
  have hd : HasDerivAt (line m) (1,0) x := (hasDerivAt_id' x).prodMk (hasDerivAt_const x m)
  unfold flux
  rw [hd.deriv]
  simp [wedge,line]

theorem Shot.flux (q : Shot F (w a) m) (hw : AnalyticAt ℝ w a)
    (ht : AnalyticAt ℝ (outlet F w m) a) (he : ∀ᶠ x in 𝓝 a, Nonempty (Shot F (w x) m)) :
    deriv (fun u => (outlet F w m u).2.1) a*(F.eval (q.z q.d)).2 =
      Real.exp (∫ t in 0..q.d, F.trace (q.z t))*Return.flux F w a := by
  have hode : ∀ t ∈ uIcc 0 q.d, HasDerivAt q.z (F.eval (q.z t)) t := by
    rw [uIcc_of_le q.pos.le]; exact q.ode
  obtain ⟨v⟩ := exists_window q.start hode
    ((hw.contDiffAt (n := 1)).eventually (by simp))
  let τ := fun x => (outlet F w m x).1
  let M := fun x => (outlet F w m x).2.1
  have ht' : τ a=q.d := congrArg Prod.fst q.terminal
  have hM : M a=(q.z q.d).1 := congrArg (fun p : ℝ × Plane => p.2.1) q.terminal
  have hh : ∀ᶠ x in 𝓝 a, v.flow (x,τ x)=line m (M x) := by
    have hc : ContinuousAt τ a := ht.continuousAt.fst
    filter_upwards [he,v.near,hc.eventually_mem (show Ioo v.lo v.hi ∈ 𝓝 (τ a) by rw [ht']; exact isOpen_Ioo.mem_nhds v.stop)]
      with x hx hV ht
    obtain ⟨r⟩ := hx
    have eq : τ x=r.d := congrArg Prod.fst r.terminal
    rw [eq] at ht ⊢
    have sub := ordConnected_Ioo.uIcc_subset v.zero ht
    rw [uIcc_of_le r.pos.le] at sub
    have h₁ := Field.segment_unique (f := fun u => v.flow (x,u))
      (fun u hu => (hV.2 _ (sub hu)).2) r.ode (hV.1.trans r.start.symm)
    have eq' : M x=(r.z r.d).1 := congrArg (fun p : ℝ × Plane => p.2.1) r.terminal
    exact (h₁ ⟨r.pos.le,le_rfl⟩).trans (Prod.ext eq'.symm r.endrow)
  let g : Transit F w (line m) a (M a) q.d 1 :=
    ⟨v,τ,M,ht',rfl,ht.contDiffAt.fst,ht.contDiffAt.snd.fst,hh⟩
  have hg := (g.near_flux le_rfl hw.contDiffAt (by unfold line; fun_prop)).self_of_nhds
  have di : g.divergence a=∫ t in 0..q.d, F.trace (q.z t) := by
    unfold Transit.divergence
    rw [g.duration]
    apply intervalIntegral.integral_congr
    intro t ht
    have he := Field.segment_unique (f := fun u => v.flow (a,u))
      (fun u hu => (v.near.self_of_nhds.2 _ (ordConnected_Ioo.uIcc_subset
        v.zero v.stop (by rwa [uIcc_of_le q.pos.le]))).2)
      q.ode (v.near.self_of_nhds.1.trans q.start.symm)
    exact congrArg F.trace (he (by rwa [uIcc_of_le q.pos.le] at ht))
  rw [di,line_flux] at hg
  have eq : (g.M a,m)=q.z q.d := Prod.ext hM q.endrow.symm
  rw [eq] at hg
  exact hg

end
end FourCycles.Slide
