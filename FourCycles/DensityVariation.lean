module

public import FourCycles.DensityResponse

@[expose] public section

/-! # Strict increase of the logarithmic weight variation -/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.Response
open Order Flight
variable {f g : Family} {a b : ℝ → ℝ} {q : Plane}

def elasticity (f g : Family) (q : Plane) :=
  (D g q*A f q-D f q*A g q)/(D f q-D g q)

theorem Branches.elasticity_rate (h : Branches f g a b q) (hD : D g q < D f q) :
    HasDerivAt (fun x => elasticity f g (q.1,x))
      (a q.2*D f q*D g q/(D f q-D g q)^2*
        ((A f q-A g q)*(1/speed f q+1/speed g q)+(D f q-D g q)*(1/speed f q^3+1/speed g q^3))) q.2 := by
  have hu := h.left.label
  have hv := h.right.label
  have hn := (sub_pos.mpr hD).ne'
  refine (((hv.mul (h.left.logarithmic h.df.ne')).sub (hu.mul (h.right.logarithmic h.dg.ne'))).div
    (hu.sub hv) hn).congr_deriv ?_
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Prod.mk.eta]
  ring

private theorem ratio_eq {p n : ℝ} (hp : 0 < p) (hn : 0 < n) :
    4*Varying.row (z p n)*(1/p+1/n) = (p^2-n^2)*(1/p^3+1/n^3) := by
  have he : 1-(z p n)^2 = 4*p*n/(p+n)^2 := by unfold z;field_simp;ring
  unfold Varying.row
  rw [he]
  unfold z
  field_simp
  ring

private theorem exp_eq {t u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.exp t = u/v) : Varying.g t = Real.exp (t/2)/u*(u-v) := by
  have he : Real.exp (t/2)^2 = u/v := by rw [pow_two,←Real.exp_add,add_halves,h]
  unfold Varying.g
  rw [neg_div,Real.exp_neg]
  field_simp
  linarith only [(eq_div_iff hv.ne').mp he]

theorem Branches.elasticity_pos (h : Branches f g a b q) (hD : D g q < D f q) (ha : 0 < a q.2)
    (hT : -Varying.addend (remaining f g q) (ratio f g q) < one f g q) :
    0 < deriv (fun x => elasticity f g (q.1,x)) q.2 := by
  have hp := h.left.positive
  have hn := h.right.positive
  have hu := h.df
  have hv := h.dg
  have hs : 0 < scale f g q := by unfold scale;have := h.order;positivity
  have he : Varying.addend (remaining f g q) (ratio f g q)*(1/speed f q+1/speed g q) =
      scale f g q*(D f q-D g q)*(1/speed f q^3+1/speed g q^3) := by
    unfold Varying.addend ratio scale
    rw [exp_eq hu hv h.exponential,h.delta]
    linear_combination (Real.exp (remaining f g q/2)/D f q*(D f q-D g q))*ratio_eq hp hn
  rw [(h.elasticity_rate hD).deriv]
  refine mul_pos (by positivity) (pos_of_mul_pos_right ?_ hs.le)
  unfold one at hT
  linarith only [he,mul_lt_mul_of_pos_right hT (show 0 < 1/speed f q+1/speed g q by positivity)]

namespace Traversal
variable {M τ : ℝ → ℝ} {E x : ℝ} (v : Traversal M τ E)

theorem gap_pos (hx : x ∈ Ico 0 v.h) : v.R x < v.U x := by
  have ht := v.decreasing (Ico_subset_Icc_self hx) (right_mem_Icc.mpr v.pos.le) hx.2
  rw [v.stop] at ht
  have hr := v.labels (Ico_subset_Icc_self hx)
  exact (one_lt_div hr.2).mp ((Real.log_pos_iff (div_pos hr.1 hr.2).le).mp ht)

theorem increasing (u : Varying (τ E)) (hu : u.Upward) (hz : u.z = v.z) (hT : u.T = v.T) :
    StrictMonoOn (fun x => elasticity v.f v.g (E,x)) (Ioo 0 v.h) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 v.h) : D v.g (E,x) < D v.f (E,x) := by
    have h := Ioo_subset_Ico_self hx
    rw [(v.left h).2,(v.right h).2]
    exact v.gap_pos h
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => ((v.branches (Ioo_subset_Ico_self hx)).elasticity_rate (hd x hx)).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro x hx
  have h : v.t x ∈ Ioo 0 (τ E) := by
    have hm := Ioo_subset_Icc_self hx
    exact ⟨v.stop.symm.trans_lt (v.decreasing hm (right_mem_Icc.mpr v.pos.le) hx.2),
      (v.decreasing (left_mem_Icc.mpr v.pos.le) hm hx.1).trans_eq v.start⟩
  have he := hu.duration_bound u h
  rw [hz,hT,Traversal.z,Traversal.T,v.XT (Ioo_subset_Icc_self hx),v.t_eq (Ioo_subset_Ico_self hx)] at he
  exact (v.branches (Ioo_subset_Ico_self hx)).elasticity_pos (hd x hx)
    (v.damping x (Ioo_subset_Ioc_self hx)) he

end Traversal
end FourCycles.Response
end
