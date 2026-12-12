module

public import FourCycles.PerkoOpposite

@[expose] public section

/-! # Simplicity of a damping zero on an occupied scalar chart -/

namespace FourCycles.Perko.Chart
open Set Filter
open scoped Topology
noncomputable section
variable {c : Chart}

theorem upper_disc {a : Plane} (ha : a ∈ c.field.marks) (hy : 0 < a.2) (hB : c.B ≠ 0) :
    0 < c.d^2+4*c.B*(1+2*c.q)*c.g := by
  obtain ⟨Γ,hΓ,_,hs⟩ := ha
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,hr⟩ := hΓ.1
  let L : Loop c.field := ⟨z,hz,hn,T,hT,hper⟩
  have hu : ∀ t, 0 < y L t := by
    rcases half_plane L with h | h
    · exact h
    obtain ⟨s,he⟩ := (frame.surrounds_level (L := L) (hr.symm ▸ hs)).2
    simp only [height] at he
    exact ((hy.trans he).not_gt (h s)).elim
  by_contra! hd
  have heq (t : ℝ) : (2*c.B*y L t+c.d)^2 - (c.d^2+4*c.B*(1+2*c.q)*c.g) =
      c.B*c.damping (y L t)*(4*y L t) := by
    unfold damping
    have := (hu t).ne'
    field_simp; ring
  have hsg (t : ℝ) : 0 ≤ c.B*c.damping (y L t) :=
    nonneg_of_mul_nonneg_left ((sub_nonneg.mpr (hd.trans (sq_nonneg _))).trans_eq (heq t))
      (mul_pos (by norm_num) (hu t))
  obtain ⟨E,pe,de⟩ := periodic_energy L
  let G := fun t => c.B*E t
  have hg (t : ℝ) : HasDerivAt G (c.B*c.damping (y L t)*(scaled L t)^2) t := by
    rw [mul_assoc]
    exact (de t).const_mul c.B
  have hm : Monotone G := monotone_of_deriv_nonneg
    (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv.symm ▸ mul_nonneg (hsg t) (sq_nonneg _))
  have ht (t : ℝ) (h : v L t ≠ 0) : 2*c.B*y L t+c.d = 0 := by
    have hloc : IsLocalMax G t := by
      filter_upwards [eventually_lt_nhds (show t < t+L.T by change t<t+T; linarith)] with x hx
      exact (hm hx.le).trans_eq (congrArg (c.B * ·) (pe t))
    have hzero := (hg t).deriv.symm.trans hloc.deriv_eq_zero
    have hv : scaled L t ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) h
    have hh := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ hv)
    have he := heq t
    rw [hh,zero_mul] at he
    nlinarith only [he,hd]
  have hv (t : ℝ) : deriv (y L) t = 0 := by
    by_cases hn : v L t = 0
    · rw [(y_velocity L t).deriv,hn,mul_zero]
    have hc := (v_velocity L t).continuousAt.eventually_ne hn
    have he : (y L) =ᶠ[𝓝 t] (fun _ => y L t) := by
      filter_upwards [hc] with x hx
      apply mul_left_cancel₀ hB
      linarith only [ht t hn,ht x hx]
    rw [he.deriv_eq,deriv_const]
  apply frame.nonconstant L (y L 0)
  intro t
  rw [height]
  exact is_const_of_deriv_eq_zero (fun t => (y_velocity L t).differentiableAt) hv t 0

end
end FourCycles.Perko.Chart
