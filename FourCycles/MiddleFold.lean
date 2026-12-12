module

public import FourCycles.MidWing
public import FourCycles.MiddlePersist
public import FourCycles.MirrorLine

@[expose] public section

/-! # Folding the deformed mechanical swing in the physical left height -/
namespace FourCycles.Shooting.Data
open Set
noncomputable section
variable {a b : ℝ → ℝ} {E l r : ℝ} (d : Data a b E l)

def journey := (d.v.continuation d.stop d.peak d.simple).some
def arc := d.journey.excursion
def profile (f : d.v.Folding) (ht : r=clock a b E) := d.journey.observed f ht

theorem actual (f : d.v.Folding) (ht : r=clock a b E) :
    Cubic.Reflected.Actual d.arc (d.profile f ht) := Cubic.Reflected.actual d.journey f ht

theorem plain (f : d.v.Folding) (ht : r=clock a b E) :
    Cubic.Ordinary.Actual d.arc (d.profile f ht) := Cubic.Ordinary.actual d.journey f ht

end
end FourCycles.Shooting.Data

namespace FourCycles.Saddle.Middle.Gate
open Set Shooting
noncomputable section
variable {p : Params} (h : Gate p) {B s E l r : ℝ}

include h in
theorem quarter : p.γ < 1/4 := by
  have hq := h.toRange.q
  unfold Params.γ Params.t
  rw [inv_pow,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  linarith

abbrev Data (B s E l : ℝ) := Shooting.Data h.wing.a (h.wing.F (B,s)) E l

def wingForce (p : Params) (B s x : ℝ) := (1-B)*p.γ*x+B*W p (left p x)+s
def wingSlope (p : Params) (B x : ℝ) := (1-B)*p.γ+B*slope p (left p x)

def fold (d : h.Data B s E l) (hl : l<h.wing.L) : d.v.Folding where
  H := h.wing.G
  W := wingForce p B s
  S := wingSlope p B
  origin := h.wing.origin
  height x hx := by
    rw [d.drag]
    exact h.wing.slope x ⟨hx.1,hx.2.trans_lt (d.height.trans_lt hl)⟩
  folded x hx := by
    have hu : x ∈ Ioo 0 p.A := ⟨hx.1,hx.2.trans (d.height.trans_lt hl)⟩
    have hy : (Measure.lower p).y x ∈ Ioo 0 p.A := by
      rw [low_y]; exact ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩
    rw [Response.Traversal.force,d.drag,d.force,h.wing.fold hu]
    have ha := (h.wing.pos _ hu).ne'
    rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ ha]
    unfold Wing.W Wing.J wingForce
    change p.γ*height p ((Measure.lower p).y x)+B*
      (-(Measure.lower p).b x/(Measure.lower p).a x-p.γ*height p ((Measure.lower p).y x))+s =
      (1-B)*p.γ*height p ((Measure.lower p).y x)+B*W p (left p (height p ((Measure.lower p).y x)))+s
    rw [h.toRange.pull hu,left_inv p h.reg hy.1 hy.2.le]
    ring
  slope u hu := by
    obtain ⟨hy,hy',_,hd⟩ := h.toRange.all_left hu.1
    have ht := (W_deriv_all p h.reg h.toRange.index hy hy'.ne).comp u hd
    rw [mul_assoc,mul_inv_cancel₀ (heightD_ne p hy hy'.ne),mul_one] at ht
    simpa only [mul_one] using! ((((hasDerivAt_id' u).const_mul ((1-B)*p.γ)).add
      (ht.const_mul B)).add_const s)

theorem affine (d : h.Data B s E l) (hl : l<h.wing.L) (hz : B=0)
    (ht : r=clock h.wing.a (h.wing.F (B,s)) E) :
    Cubic.Reflected.Line (d.profile (h.fold d hl) ht) p.γ := by
  let u := d.profile (h.fold d hl) ht
  refine ⟨h.toRange.gamma,h.quarter,?_⟩
  intro x hx
  change u.input x=p.γ
  rw [u.value x hx]
  change wingSlope p B (u.U x)=p.γ
  simp [wingSlope,hz]

theorem reflected (d : h.Data B s E l) (hl : l<h.wing.L)
    (hp : ∀ x, 0 < x → ContDiffAt ℝ 2 (wingSlope p B) x ∧
      p.γ < wingSlope p B x ∧ deriv (wingSlope p B) x < 0 ∧
      iteratedDeriv 2 (Cubic.Reflected.power ∘ wingSlope p B) x < 0)
    (ht : r=clock h.wing.a (h.wing.F (B,s)) E) :
    Cubic.Reflected.Left (d.profile (h.fold d hl) ht).toWave p.γ :=
  ⟨h.toRange.gamma.le,h.quarter,fun x hx => (hp x hx.1).2.1,fun x hx => (hp x hx.1).1,
    fun x hx => (hp x hx.1).2.2.1,fun x hx => (hp x hx.1).2.2.2⟩

theorem upward (d : h.Data B s E l) (hl : l<h.wing.L)
    (hp : Cubic.Reflected.Left (d.profile (h.fold d hl) rfl).toWave p.γ) :
    d.curve.Upward := by
  exact d.curve.upward_of_mono hp.mono.monotoneOn

end
end FourCycles.Saddle.Middle.Gate
