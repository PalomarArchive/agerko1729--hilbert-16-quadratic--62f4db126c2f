module

public import FourCycles.MidClock
public import FourCycles.MidSimplex
public import FourCycles.MidElements

@[expose] public section

/-! # The power test of §8.2 on the entire deformed interior wing -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle
variable {x y : ℝ} {p : Params}

theorem Model.left (v : Model) (hx : 0 < x) (hi : x < v.i) : Strong (v.L x) v.F x := by
  have h₁ := (v.HStrong hx hi).add ((v.sqStrong hx hi).weighted v.gap)
  have h₂ := h₁.add ((v.BStrong hx hi).weighted v.op)
  have h₃ : Strong (v.L x) v.A x := h₂.add ((v.JC hx hi).weighted v.pos)
  exact h₃.congr ((eventually_lt_nhds hi).mono fun _ ht => v.expand ht)

theorem rate_neg (hy : 0 < y) (ha : y < p.A) : rate p y < 0 := by
  rw [←rate_eq hy ha.ne]
  exact mul_neg_of_pos_of_neg (by positivity) (inv_lt_zero.mpr (heightD_left p hy ha))

theorem rate_pos (hy : 0 < y) (ha : p.A < y) : 0 < rate p y := by
  rw [←rate_eq hy ha.ne']
  exact mul_pos (by positivity) (inv_pos.mpr (heightD_right p hy ha))

theorem Gate.left_power (h : Gate p) (B : ℝ) (hB : B ∈ Ioc 0 1) (x : ℝ) (hx : 0 < x) :
    let k := fun u => (1-B)*p.γ+B*slope p (left p u)
    ContDiffAt ℝ 2 k x ∧ p.γ < k x ∧ deriv k x < 0 ∧
      iteratedDeriv 2 (Cubic.Reflected.power ∘ k) x < 0 := by
  intro k
  let b := B*Gate.scale p
  have hb : 0 < b := mul_pos hB.1 h.sp
  let j := z (left p x)
  have v := h.toRange.read_left hx
  have ha := (h.toRange.all_left hx).2.1
  have a := rate_neg v.pos ha
  have w : Strong (h.model.L j) h.model.F j := h.model.left (z_mem v.pos).1 (z_order v.pos ha)
  have he : k =ᶠ[𝓝 x] fun t => p.γ+b*h.model.F (z (left p t)) := by
    filter_upwards [v.near] with t ht
    unfold k b
    rw [h.s_eq ht.1 ht.2]
    ring
  obtain ⟨hs,hd,hu⟩ := v.jet h he w.smooth
  have hv : p.γ < k x := he.eq_of_nhds.symm ▸ lt_add_of_pos_right _ (mul_pos hb w.pos)
  refine ⟨hs,hv,hd.symm ▸ mul_neg_of_pos_of_neg (mul_pos hb w.rise) a,?_⟩
  have hk := h.toRange.gamma.trans hv
  rw [Cubic.Reflected.power_second hs hk]
  apply mul_neg_of_pos_of_neg (by have := sub_pos.mpr hk;positivity)
  have hrate := sq_pos_of_neg a
  have h₁ := mul_lt_mul_of_pos_left w.power (mul_pos (sq_pos_of_pos hb) hrate)
  have h₂ := mul_lt_mul_of_pos_left h.toRange.gamma (mul_pos (mul_pos hb hrate) w.curve)
  rw [he.eq_of_nhds,hd,hu]
  unfold j at h₁ h₂
  linarith only [h₁,h₂]

end FourCycles.Saddle.Middle
