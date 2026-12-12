module

public import FourCycles.BelowPrimitive

@[expose] public section

/-!
# Strict ordering of the two physical variation integrals (§6.3)

The return-leg inequality requires only common landing energy.
At a match the launch-leg contribution gives the second inequality.
-/
namespace FourCycles.DoubleParams.Below
open Set Shooting
noncomputable section
variable {p : DoubleParams} {t : Transition p} {x l E h W Z : ℝ}
namespace Readout
variable (q : Readout t l E h)

theorem positive (hx : x ∈ Ioo 0 (eHeight p q.d.v.h)) :
    0 < q.ret (q.e.inv.x x) ∧ 0 < q.both (q.e.inv.x x) := by
  have he := q.e.inv.interior hx
  have hh := q.w.ep ⟨he.1,he.2.le.trans (q.d.height.le.trans q.hh)⟩
  have hi := t.increase q.w.s q.hj q.hc ⟨q.w.g.lp.trans_le hh.1,hh.2⟩ ⟨t.Yp,le_rfl⟩
  have hp : 0 < pe (t := t) (q.e.inv.x x) := sub_pos.mpr hi
  have ht := (q.d.v.labels (left_mem_Icc.mpr q.d.v.pos.le)).2
  have hq := (q.d.v.labels (Ioo_subset_Icc_self he)).2
  exact ⟨mul_pos (div_pos ht hq) hp,mul_pos (mul_pos ht (q.d.v.kernel_pos (Ioo_subset_Ico_self he))) hp⟩

theorem changes (hx : x ∈ Ioo 0 (min (eHeight p q.d.v.h) (iHeight p (t.Y-1)))) :
    0<pi (t := t) (q.i.inv.x x) ∧ pi (t := t) (q.i.inv.x x)<pe (t := t) (q.e.inv.x x) := by
  obtain ⟨he,hi⟩ := q.rows hx
  have hh := t.increase q.w.s q.hj q.hc ⟨(floor_pos p q.w.s.hq).trans he.1,he.2⟩ (Ioo_subset_Ioc_self hi)
  have ht := t.increasing q.w.s (Ioo_subset_Icc_self hi) ⟨t.Yp.le,le_rfl⟩ hi.2
  exact ⟨sub_pos.mpr ht,sub_lt_sub_left hh _⟩

variable {j : Front (right p).a (t.jf l) (t.Y-1) W}
  {n : Front (-(right p).a) (t.jf l) (t.Y-1) Z}
  (v : Front.Data (g := t.jf) j) (he : output (left p).a (t.ef l) E=j.u 0)
include v he

theorem turn :
    deriv (fun s => start (right p).a (t.jf s) (t.Y-1) W) l <
      q.d.v.R 0 * ∫ x in 0..q.d.v.h, φ t.ef l x / q.d.v.R x := by
  apply (q.inside v).less q.return_primitive q.i.high (q.crosses v he) _ (fun _ hx => (q.positive hx).1)
  intro x hx
  have hm := q.minimum v he hx
  obtain ⟨h₁,h₂⟩ := q.changes hm
  have hh := q.weightN v he hm
  have hu := q.e.inv.interior (Ioo_subset_Ioo_right (min_le_left _ _) hm)
  have ht := div_pos (q.d.v.labels (left_mem_Icc.mpr q.d.v.pos.le)).2 (q.d.v.labels (Ioo_subset_Icc_self hu)).2
  exact (mul_lt_mul_of_pos_right hh h₁).trans (mul_lt_mul_of_pos_left h₂ ht)

theorem kernel (o : Front.Data (g := t.jf) n) (hf : E=n.u 0) :
    deriv (fun s => start (right p).a (t.jf s) (t.Y-1) W) l -
      q.d.v.R 0 * deriv (fun s => start (-(right p).a) (t.jf s) (t.Y-1) Z) l <
      q.d.v.R 0 * ∫ x in 0..q.d.v.h, (1/q.d.v.R x-1/q.d.v.U x)*φ t.ef l x := by
  apply ((q.inside v).sub (q.inside o) (q.d.v.R 0)).less q.kernel_primitive
    q.i.high (q.crosses v he) _ (fun _ hx => (q.positive hx).2)
  intro x hx
  have hm := q.minimum v he hx
  obtain ⟨h₁,h₂⟩ := q.changes hm
  have h₃ := q.weightN v he hm
  have h₄ := q.weightP o hf hm
  have hu := q.e.inv.interior (Ioo_subset_Ioo_right (min_le_left _ _) hm)
  have ht := (q.d.v.labels (left_mem_Icc.mpr q.d.v.pos.le)).2
  have hp := mul_pos ht (q.d.v.kernel_pos (Ioo_subset_Ico_self hu))
  have hn : v.label 0/v.label (q.i.inv.x x)-q.d.v.R 0*(o.label 0/o.label (q.i.inv.x x)) <
      q.d.v.R 0*q.d.v.kernel (q.e.inv.x x) := by
    have h₅ := mul_lt_mul_of_pos_left h₄ ht
    unfold Response.Traversal.kernel
    simp only [div_eq_mul_inv] at h₃ h₅ ⊢
    linarith only [h₃,h₅]
  have hh := (mul_lt_mul_of_pos_right hn h₁).trans (mul_lt_mul_of_pos_left h₂ hp)
  simpa only [Function.comp_apply,before,both,sub_mul,mul_assoc] using hh

end Readout

namespace Basin
variable (w : Basin p) (t : Transition p) (hj : J p<0) (hc : 3/2<δ p) (hl : l≤1)
    (d : Shooting.Data (left p).a (t.ef l) E h) (hh : h≤w.A)
    {j : Front (right p).a (t.jf l) (t.Y-1) W} (i : Front.Data (g := t.jf) j)
    (he : output (left p).a (t.ef l) E=j.u 0)
include w hj hc hl hh i he

theorem turn_comparison :
    deriv (fun v => start (right p).a (t.jf v) (t.Y-1) W) l <
      d.v.R 0 * ∫ x in 0..d.v.h, φ t.ef l x / d.v.R x :=
  (Readout.mk w hj hc hl d hh).turn i he

theorem kernel_comparison {n : Front (-(right p).a) (t.jf l) (t.Y-1) Z}
    (o : Front.Data (g := t.jf) n) (hf : E=n.u 0) :
    deriv (fun v => start (right p).a (t.jf v) (t.Y-1) W) l -
      d.v.R 0 * deriv (fun v => start (-(right p).a) (t.jf v) (t.Y-1) Z) l <
      d.v.R 0 * ∫ x in 0..d.v.h, (1/d.v.R x-1/d.v.U x)*φ t.ef l x :=
  (Readout.mk w hj hc hl d hh).kernel i he o hf

end Basin
end
end FourCycles.DoubleParams.Below
