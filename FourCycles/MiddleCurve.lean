module

public import FourCycles.MiddleTerminal
public import FourCycles.MiddleVariation
public import FourCycles.LinearSample
public import FourCycles.MirrorGap

@[expose] public section

/-!
# Strict curvature at a stationary multiplier match

Both forces are read from measured trajectories. At zero
strength the left input is constant, and strictness comes
from the right section pole.
-/
namespace FourCycles.Saddle.Middle.Gate
open Set Filter Slide
open scoped Topology
noncomputable section
variable {p : Params} (h : Gate p) {t x : ℝ} {m : Plane}

def LeftTest (p : Params) : Prop :=
  ∀ B ∈ Ioc (0:ℝ) 1, ∀ x, 0 < x → ContDiffAt ℝ 2 (wingSlope p B) x ∧
    p.γ < wingSlope p B x ∧ deriv (wingSlope p B) x < 0 ∧
    iteratedDeriv 2 (Cubic.Reflected.power ∘ wingSlope p B) x < 0

def restoring (p : Params) (r : ℝ) : Prop :=
  ∀ t ∈ Icc 0 r, (Measure.upper p).e*(chart p).back.R ((Measure.upper p).y t) < 0

def RightTest (p : Params) : Prop :=
  ∀ {x : ℝ} (v : Active (Measure.upper p) x), restoring p x →
    ∃ (f : v.datum.v.Folding) (K d : ℝ),
      Cubic.Reflected.Right (v.sample f rfl).wave.toWave p.γ K d ∧
      (∀ u ∈ Ioo 0 (min K (f.H x)), f.S u < p.γ) ∧
      Tendsto f.W (𝓝[>] 0) atTop ∧ Tendsto f.S (𝓝[>] 0) atBot

include h in
theorem start : (Measure.upper p).a 0=0 ∧ (Measure.upper p).b 0<0 ∧
    (Measure.upper p).e*(chart p).back.R ((Measure.upper p).y 0)<0 := by
  let s := Measure.upper p
  have hy : s.y 0=p.A := by simp [s,Response.Side.y,Response.upperSide]
  have hr : p.R p.A < 0 := neg_pos.mp ((div_pos_iff_of_pos_right
    (add_pos zero_lt_one h.reg.1)).mp h.α)
  have hf : s.e*(chart p).back.R (s.y 0)<0 := by
    rw [hy,Perko.Chart.back_force,chart_R];exact mul_neg_of_pos_of_neg zero_lt_one hr
  have hb : s.b 0<0 := by
    rw [Response.Side.b,mul_right_comm]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf (sq_pos_of_ne_zero (s.weight_ne _)))
      (hy.symm ▸ h.reg.1)
  refine ⟨?_,hb,hf⟩
  change s.a 0=0
  rw [Response.Side.a,hy,Perko.Chart.back_damping,chart_damping p h.reg.1 h.reg.2.2.2]
  simp [Params.h]

include h in
theorem signs (u : Matches (Measure.upper p) (Measure.lower p) (m.2-p.A) p.A) :
    restoring p u.R := by
  have hy : m.2-p.A ≤ 0 := by
    by_contra! hn
    exact h.start.2.2.not_ge (u.before 0 ⟨le_rfl,hn⟩).le
  intro t ht
  rcases ht.1.eq_or_lt with rfl|hh
  · exact h.start.2.2
  exact u.restore t ⟨hy.trans_lt hh,ht.2⟩

theorem order (hl : LeftTest p) : h.wing.ordered :=
  h.wing.ordered_proof (fun B _ _ _ hB hu d => h.upward d hu (h.reflected d hu (hl B hB) rfl))

set_option maxHeartbeats 800000 in
theorem curvature (hl : LeftTest p) (hr : RightTest p)
    (u : Matches (Measure.upper p) (Measure.lower p) (m.2-p.A) p.A) (hs : h.wing.started u) :
    h.wing.bends u := by
  intro t ht x hx E f h₀ h₁ h₂
  let v := u.active x hx
  let q := graph (Measure.upper p)
  have hy := h.wing.throughout u h.wing.increasing_proof hs ht hx
  obtain ⟨l,hL,⟨d⟩⟩ := h.wing.data hy
  obtain ⟨g,K,j,hg,_,hW,hS⟩ := hr v (fun y hy => h.signs u y ⟨hy.1,hy.2.trans hx.2⟩)
  let a := d.arc
  let b := v.datum.arc
  obtain ⟨hτ,hz,hT,hf⟩ := Cubic.section_match a b
    ((h.wing.fixed_sm _ hy).of_le le_top) (v.index.analytic v.regular).1.contDiffAt h₀ h₁ h₂
  let r := q.duration x
  have hrt : r=Shooting.clock h.wing.a (h.wing.F (1-t,h.wing.fit q (t,x))) E :=
    v.index.τ_eq.symm.trans hτ.symm
  let L := d.profile (h.fold d hL) hrt
  let R := (v.sample g rfl).wave
  have ha : Cubic.Reflected.Actual a L := d.actual _ hrt
  have hb : Cubic.Reflected.Actual b R := Cubic.Reflected.of_data v.datum g v.index.τ_eq.symm
  rw [ha.clock,hb.clock,ha.ratio,hb.ratio] at hz
  rw [ha.clock,hb.clock,ha.response,hb.response] at hT
  have hcmp : a.G r < b.G r := by
    rcases ht.2.eq_or_lt with hv|hv
    · have hv' : 1-t=0 := sub_eq_zero.mpr hv.symm
      have hd : Cubic.Reflected.lowEnd R p.γ := Or.inr ⟨hW,hS⟩
      exact Cubic.Reflected.affine_matched (d.plain _ hrt) hb (h.affine d hL hv' hrt)
        hg (hd.deficit v.pos_time) hz hT
    exact Cubic.Reflected.matched ha hb
      (h.reflected d hL (hl _ ⟨sub_pos.mpr hv,sub_le_self _ ht.1⟩) hrt) hg hz hT
  change iteratedDeriv 3 f E = _ at hf
  rw [hf,ha.clock,hb.clock]
  exact mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (Response.Q_pos b.n_pos b.p_gt)))
    (sub_pos.mpr hcmp)

include h in
theorem excludes (hl : LeftTest p) (hr : RightTest p) : ¬ p.field.upperFour := by
  rintro ⟨m,hm,_,hv⟩
  obtain ⟨u,hu⟩ := h.wing.starts h.reg hm hv rfl rfl rfl
  obtain ⟨c,hc⟩ := mirror_clock_exists h.toRange.gamma h.quarter
  have hp := h.pattern u h.wing.increasing_proof (h.order hl) (h.curvature hl hr u hu) hu hc
  let v := u.active u.R ⟨u.lt.le,le_rfl⟩
  obtain ⟨g,K,j,hg,hK,hW,hS⟩ := hr v (h.signs u)
  exact hc.no_gap v g hg hK h.start.1 h.start.2.1 hW hS (h.signs u)
    (u.active u.L ⟨le_rfl,u.lt.le⟩).pos hp

end
end FourCycles.Saddle.Middle.Gate
