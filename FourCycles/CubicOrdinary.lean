module

public import FourCycles.CubicTurn

@[expose] public section

/-!
# Ordinary cubic comparison for analytic excursions

Theorems 4.8 and 4.16 use the same comparison in this regime.
The former compares matching kinetic returns. For deformation
and rescaling the durations, asymmetries and first responses
may instead be matched directly.
-/

noncomputable section
namespace FourCycles.Response

open Set Filter Flight
open scoped Topology ContDiff

namespace Branches
variable {f g : Family} {a b : ℝ → ℝ} {q : Plane}

theorem smooth_jets (hf : ContDiffAt ℝ ω f q) (hd : D f q ≠ 0) :
    ContDiffAt ℝ ω (A f) q ∧ ContDiffAt ℝ ω (S f) q := by
  have h₁ := smooth_D hf
  have h₂ := smooth_D h₁
  have h₃ := smooth_D h₂
  have hA : ContDiffAt ℝ ω (A f) q := h₂.div h₁ hd
  exact ⟨hA,(h₃.div h₁ hd).sub (contDiffAt_const.mul (hA.pow 2))⟩

theorem smooth_responses (h : Branches f g a b q) :
    ContDiffAt ℝ ω (remaining f g) q ∧ ContDiffAt ℝ ω (ratio f g) q ∧
    ContDiffAt ℝ ω (one f g) q ∧ ContDiffAt ℝ ω (two f g) q := by
  have hf := h.left.smooth
  have hg := h.right.smooth
  have hd := smooth_D hf
  have he := smooth_D hg
  have ht : ContDiffAt ℝ ω (remaining f g) q := (hd.div he h.dg.ne').log (div_pos h.df h.dg).ne'
  have hs : ContDiffAt ℝ ω (scale f g) q :=
    ((ht.div_const 2).exp.mul (contDiffAt_const.mul (hf.sub hg))).div hd h.df.ne'
  have hp : ContDiffAt ℝ ω (speed f) q :=
    (contDiffAt_const.mul hf).sqrt (mul_pos two_pos h.left.pos).ne'
  have hn : ContDiffAt ℝ ω (speed g) q :=
    (contDiffAt_const.mul hg).sqrt (mul_pos two_pos h.right.pos).ne'
  obtain ⟨ha,hb⟩ := smooth_jets hf h.df.ne'
  obtain ⟨hc,hu⟩ := smooth_jets hg h.dg.ne'
  exact ⟨ht,(hp.sub hn).div (hp.add hn) (add_pos h.left.positive h.right.positive).ne',
    (ha.sub hc).mul hs,(hb.sub hu).mul (hs.pow 2)⟩

end Branches

namespace Traversal

variable {M τ : ℝ → ℝ} {E t r : ℝ} (v : Traversal M τ E)

theorem analytic_height (ht : t ∈ Ioo 0 (τ E)) : ContDiffAt ℝ ω v.X t := by
  let x := v.X t
  have hx := v.X_interior ht
  have hs := (v.branches (Ioo_subset_Ico_self hx)).smooth_responses.1
  have hc : ContDiffAt ℝ ω (fun x => remaining v.f v.g (E,x)) x :=
    hs.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have he : v.t =ᶠ[𝓝 x] fun x => remaining v.f v.g (E,x) :=
    (show ∀ᶠ x in 𝓝 x, x ∈ Ioo 0 v.h from isOpen_Ioo.mem_nhds hx).mono
      (fun _ hy => v.t_eq (Ioo_subset_Ico_self hy))
  have hd := (hc.congr_of_eventuallyEq he).analyticAt
  let F := hd.hasStrictDerivAt
  have hn : deriv v.t x ≠ 0 := by rw [(v.clock hx).deriv]; exact (v.rate_neg hx).ne
  let g := F.localInverse v.t _ x hn
  have hv : v.t x = t := v.TX (Ioo_subset_Icc_self ht)
  have hsm : ContDiffAt ℝ ω g t := hv ▸ (hd.analyticAt_localInverse hn).contDiffAt
  apply hsm.congr_of_eventuallyEq
  have hu : ∀ᶠ y in 𝓝 x, g (v.t y) = y := F.eventually_left_inverse hn
  filter_upwards [(v.X_deriv ht).continuousAt.eventually hu,isOpen_Ioo.mem_nhds ht] with s he hs
  rw [v.TX (Ioo_subset_Icc_self hs)] at he
  exact he.symm

theorem analytic_time (ht : t ∈ Ioo 0 (τ E)) :
    AnalyticAt ℝ v.z t ∧ AnalyticAt ℝ v.T t ∧ AnalyticAt ℝ v.G t := by
  obtain ⟨_,hz,hT,hG⟩ := (v.branches (v.X_regular (Ioo_subset_Ioc_self ht))).smooth_responses
  have hx : ContDiffAt ℝ ω (fun s => (E,v.X s)) t := contDiffAt_const.prodMk (v.analytic_height ht)
  exact ⟨(hz.comp t hx).analyticAt,(hT.comp t hx).analyticAt,(hG.comp t hx).analyticAt⟩

theorem second_continuous : ContinuousOn v.G (Ioc 0 (τ E)) := by
  intro t ht
  have hx := (v.X_cont.mono Ioc_subset_Icc_self) t ht
  have hc : ContinuousWithinAt (fun s => (E,v.X s)) (Ioc 0 (τ E)) t :=
    continuousWithinAt_const.prodMk hx
  exact (v.branches (v.X_regular ht)).smooth_responses.2.2.2.continuousAt.comp_continuousWithinAt_of_eq hc rfl

namespace Continuation
variable {v} (c : v.Continuation)

def excursion := v.arcOfExpansion (v.expansion c.q)

def observed (f : v.Folding) (hr : r = τ E) : Order.Profile r where
  toWave := c.q.asWave f hr
  T := v.T
  Tcont := (c.varying.take hr.le).Tcont
  Td := (c.varying.take hr.le).Td
  Tlim := c.T_lim
  zexp := (c.varying.take hr.le).zexp

theorem measured : Cubic.Cap.Measured c.excursion where
  az := fun _ ht => (v.analytic_time ht).1
  aT := fun _ ht => (v.analytic_time ht).2.1
  cT := v.T_cont
  cG := v.second_continuous
  first := fun _ ht => (v.response ht).1
  upper := fun _ ht => (v.z_bounds ht).2

theorem aligned (f : v.Folding) (hr : r = τ E) :
    Cubic.Ordinary.Aligned c.excursion (c.observed f hr) :=
  ⟨c.measured,hr.symm,rfl,rfl⟩

end Continuation
end Traversal
end FourCycles.Response

namespace FourCycles.Cubic.Ordinary

open Set Response.Order

variable {M N : ℝ → ℝ} {E F r γ K d : ℝ} {a : Arc M E} {b : Arc N F} {p q : Profile r}

/-- Independent of equality of the launch energies. -/
structure Actual (a : Arc M E) (p : Profile r) : Prop extends Aligned a p where
  turn : ∃ ζ, Short.Turn a.z a.T a.G ζ

theorem actual {τ : ℝ → ℝ} {v : Response.Traversal M τ E} (c : v.Continuation)
    (f : v.Folding) (hr : r = τ E) : Actual c.excursion (c.observed f hr) :=
  ⟨c.aligned f hr,_,v.short_turn c⟩

theorem of_data {c : Perko.Chart} {s : Response.Side c} {τ : ℝ → ℝ} {l : ℝ}
    (v : s.Data M τ E l) (f : v.v.Folding) (hr : r = τ E) :
    Actual v.arc (Profile.data v f hr) :=
  actual (v.v.continuation v.stop v.peak v.simple).some f hr

theorem matched (ha : Actual a p) (hb : Actual b q)
    (e : Exterior p.toWave γ) (u : Interior q.toWave γ K d)
    (hz : q.z r = p.z r) (hT : q.T r = p.T r) : b.G r < a.G r := by
  obtain ⟨_,h₁⟩ := ha.turn
  obtain ⟨_,h₂⟩ := hb.turn
  exact matched_of_start ha.toAligned hb.toAligned e u hz hT
    (h₁.initial (ha.toAligned.outer e).1) (h₂.initial (hb.toAligned.inner u e hz.le hT))

/-- The interior minus exterior third derivative is strictly positive. -/
theorem contact {b : Arc N E} (ha : Actual a p) (hb : Actual b q)
    (e : Exterior p.toWave γ) (u : Interior q.toWave γ K d)
    (hp : ContDiffAt ℝ 3 M E) (hq : ContDiffAt ℝ 3 N E)
    (h₀ : (N-M) E = 0) (h₁ : deriv (N-M) E = 0) (h₂ : iteratedDeriv 2 (N-M) E = 0) :
    0 < iteratedDeriv 3 (N-M) E := by
  obtain ⟨_,hz,ht,hd⟩ := section_match b a hq hp h₀ h₁ h₂
  rw [ha.clock,hb.clock,ha.ratio,hb.ratio] at hz
  rw [ha.clock,hb.clock,ha.response,hb.response] at ht
  rw [hd,ha.clock,hb.clock]
  exact mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (Response.Q_pos a.n_pos a.p_gt)))
    (sub_pos.mpr (matched ha hb e u hz ht))

end FourCycles.Cubic.Ordinary
