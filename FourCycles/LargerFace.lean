module

public import FourCycles.LargerSaddle
public import FourCycles.SlideGap
public import FourCycles.SlideRescale

@[expose] public section

/-! # The exterior flight between the upper pole and the saddle -/
namespace FourCycles.DoubleParams.TopSaddle
open Set Filter Slide Response Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section
variable {p : DoubleParams} {J m x t : ℝ}

abbrev side (p : DoubleParams) (m : ℝ) := Response.upperSide p.chart m

theorem ordinate (p : DoubleParams) (m x : ℝ) : (side p m).y x=m+x := by
  simp [side,Response.upperSide,Response.Side.y]

theorem shift (p : DoubleParams) (m x : ℝ) : move (side p m) x=side p (m+x) := by
  unfold move
  rw [ordinate];rfl

variable (h : TopSaddle p J) (hm : m ∈ Ico p.K J)
include h hm

theorem positive : 0 < m := (zero_lt_one.trans h.reg.1).trans_le hm.1

omit hm in
theorem drag (hx : 0 < m+x) :
    (side p m).a x=Real.exp (-p.chart.q*Real.log (m+x))*p.A (m+x)/(m+x)^2 := by
  rw [Side.a,ordinate,p.damping_eq h.reg hx.ne']
  simp only [Side.weight,side,upperSide,one_mul]
  field_simp

theorem damping (hx : 0 < x) : 0 < (side p m).a x := by
  have hy := add_pos (h.positive hm) hx
  rw [h.drag hy]
  exact div_pos (mul_pos (Real.exp_pos _) (A_top h.reg (hm.1.trans_lt (lt_add_of_pos_right _ hx))))
    (sq_pos_of_pos hy)

theorem start_signs : 0 ≤ (side p m).a 0 ∧ (side p m).b 0 < 0 := by
  have hp := h.positive hm
  have hr := h.lower m hm
  constructor
  · rw [h.drag (m := m) (x := 0) (by linarith),add_zero]
    have hv : 0 ≤ p.A m := mul_nonneg (sub_pos.mpr (h.reg.1.trans_le hm.1)).le (sub_nonneg.mpr hm.1)
    positivity
  rw [Side.b,ordinate,add_zero]
  apply div_neg_of_neg_of_pos _ hp
  exact mul_neg_of_pos_of_neg (mul_pos zero_lt_one (sq_pos_of_ne_zero ((side p m).weight_ne m))) hr

theorem active (hx : x ∈ Ioo 0 (J-m)) : Active (side p m) x := by
  have hg (t : ℝ) (ht : t ∈ Icc 0 x) : (side p m).e*p.chart.R ((side p m).y t)<0 := by
    rw [ordinate,show (side p m).e=1 from rfl,one_mul]
    exact h.lower _ ⟨by linarith only [ht.1,hm.1],by linarith only [ht.2,hx.2]⟩
  have hr : Returning (side p m) x :=
    ⟨hx.1,h.positive hm,by rw [ordinate]; exact add_pos (h.positive hm) hx.1,hg x ⟨hx.1.le,le_rfl⟩⟩
  exact ⟨hr,rfl,hr.passage hg,fun _ ht => h.damping hm ht.1⟩

theorem folded (hx : x ∈ Ioo 0 (J-m)) (ht : t=(graph (side p m)).duration x) :
    let v := h.active hm hx
    ∃ f : v.datum.v.Folding, Exterior (v.sample f ht).wave.toWave (min 0 p.γ) := by
  let v := h.active hm hx
  exact PoleCoordinate.upper_wave h.reg h.index h.gap hm.1 v.datum (ht.trans v.index.τ_eq.symm)

theorem face : Face (graph (side p m)).path (J-m) := by
  have hv (x : ℝ) (hx : x ∈ Ioo 0 (J-m)) :
      let v := (graph (side p m)).path
      Motion v x ∧ 0 < v.u x ∧ 0 < Slide.A (v.t x) (v.z x) := by
    obtain ⟨f,hf⟩ := h.folded hm hx rfl
    let w := (h.active hm hx).sample f rfl
    exact ⟨w.motion.self_of_nhds,w.forward (fun t ht => (hf.input ht).trans_le hf.cap)⟩
  have hp := sub_pos.mpr hm.2
  have he : (side p m).y (J-m)=J := by rw [ordinate];ring
  have hy := he.symm ▸ h.pos
  have hb : (side p m).b (J-m)=0 := by
    rw [Side.b,he,show p.chart.R J=0 from h.root,mul_zero,zero_div]
  obtain ⟨d,C,hh⟩ := slow_end hp (((side p m).smooth_a hy).differentiableAt (by simp))
    (((side p m).smooth_b hy).differentiableAt (by simp)) (h.damping hm hp) hb
  have hs : (side p m).e*p.chart.R (side p m).m<0 := by
    change 1*p.R m < 0
    rw [one_mul];exact h.lower m hm
  exact ⟨fun x hx => (hv x hx).1,fun x hx => (h.active hm hx).pos_time,
    fun x hx => (hv x hx).2.1,fun x hx => (hv x hx).2.2,
    short_side hp hs (fun _ hx => h.active hm hx),
    fun t _ => hh.long (fun x hx => h.active hm hx) t⟩

end
end FourCycles.DoubleParams.TopSaddle
