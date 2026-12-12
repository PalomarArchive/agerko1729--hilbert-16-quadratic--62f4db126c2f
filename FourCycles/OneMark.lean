module

public import FourCycles.OneWaves
public import FourCycles.LimitEquilibrium

@[expose] public section

/-! # The force zero of a repelling mark (§7.2) -/

namespace FourCycles.Source
open Saddle Set
noncomputable section
variable {p : Params} {b : Positive.Profile} {m : Plane}

theorem mark_slope (hp : p.saddleRange) (hq : -1 < p.q)
    (h : p.field.eval m=0) (hx : 0 < m.2) (ha : m.2 ≠ p.A) :
    Saddle.slope p m.2 = p.field.det m/(p.field.trace m)^2 := by
  let x := m.2
  have hne : x ≠ 0 := hx.ne'
  have ha' : x-p.A ≠ 0 := sub_ne_zero.mpr ha
  have ht : 1+x ≠ 0 := by have : 0 < x := hx; positivity
  have hs : S p x ≠ 0 := (S_pos p hx).ne'
  have hm : m=(p.xNull x,x) := Params.nullcline_of_mark hx h
  have hr : p.R x=0 := by
    rw [hm,p.field_nullcline hne] at h
    exact congrArg Prod.fst h
  have hf := ((S_deriv p (show 0 < x from hx)).neg.mul (Confinement.slope_deriv p hne)).div
    (((hasDerivAt_id x).sub_const p.A).mul ((hasDerivAt_id x).const_add 1)) (mul_ne_zero ha' ht)
  have he := (One.W_regular hp hq (show 0 < x from hx) ha).unique hf
  simp only [Pi.mul_apply,Pi.neg_apply,id_eq,hr,mul_zero,zero_mul,zero_add,sub_zero,heightD] at he
  rw [hm,Confinement.det_eq p hne,p.trace_nullcline hne hp.2.2.2]
  change Saddle.slope p x= -x*Confinement.slope p x/(p.h x)^2
  unfold Params.h
  field_simp at he ⊢
  linarith only [he]

theorem mark_zero (hp : p.saddleRange) (h : p.field.eval m=0) (ha : p.A < m.2) :
    rightForce p (height p m.2)=0 := by
  have hx := hp.1.trans ha
  have hr : p.R m.2=0 := by
    rw [Params.nullcline_of_mark hx h,p.field_nullcline hx.ne'] at h
    exact congrArg Prod.fst h
  rw [rightForce,Function.comp_apply,right_inv p hp ha.le,W,hr,mul_zero,zero_div]

theorem mark_profile (hp : p.saddleRange) (h : Positive.Represents p b)
    (v : Right.Interval p) (hm : m ∈ p.field.good) (ha : p.A < m.2) :
    let B := height p m.2
    0 < B ∧ B < v.low ∧ rightForce p B=0 ∧ 1/4 < deriv (rightForce p) B ∧
      (∀ x ∈ Ioo 0 B, rightForce p x < 0) ∧ (∀ x, B < x → 0 < rightForce p x) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hx := hp.1.trans ha
  let B := height p m.2
  have hB : 0 < B := height_pos p hp hx ha.ne'
  have hz : rightForce p B=0 := mark_zero hp hm.1 ha
  have hlt : B<v.low := lt_of_not_ge (fun hle => (v.positive _ hle).ne' hz)
  have hi : StrictMonoOn (rightForce p) (Ioc 0 v.low) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun _ ht => (right_reading hp h ht.1).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    exact fun x ht => (gamma_small hq hk).1.trans_le (v.floor x (Ioo_subset_Ioc_self ht))
  have ht : 0 < p.field.trace m := by
    rw [Params.mark_trace hp hx hm.1,Params.h]
    positivity
  refine ⟨hB,hlt,hz,?_,?_,?_⟩
  · rw [(right_reading hp h hB).deriv,right_inv p hp ha.le,
      mark_slope hp (by linarith) hm.1 hx ha.ne',lt_div_iff₀ (sq_pos_of_pos ht)]
    linarith only [hm.2]
  · intro x hu
    exact (hi ⟨hu.1,hu.2.le.trans hlt.le⟩ ⟨hB,hlt.le⟩ hu.2).trans_eq hz
  intro x hu
  rcases le_or_gt v.low x with hw|hw
  · exact v.positive x hw
  exact hz.symm.trans_lt (hi ⟨hB,hlt.le⟩ ⟨hB.trans hu,hw.le⟩ hu)

end
end FourCycles.Source
