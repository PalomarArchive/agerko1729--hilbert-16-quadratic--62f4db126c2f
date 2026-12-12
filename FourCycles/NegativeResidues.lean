module

public import FourCycles.NegativeRoots
public import FourCycles.DoubleProfiles

@[expose] public section

/-! # Restoring signs in the oblique frame (Lemma 10.4) -/

namespace FourCycles.Oblique.NegativeFrame
open Set
noncomputable section
variable {p : Params} (u : NegativeFrame p) (w : u.v.BothRoots)

theorem onto (ht : 0 < 1+2*p.q) (z : ℝ) : ∃ y, u.Y y = z := by
  refine ⟨(z-u.Y 0)/u.rate,?_⟩
  have he := ordinate_sub p u.r ht.ne' u.det.ne ((z-u.Y 0)/u.rate) 0
  change u.Y _ - u.Y 0 = u.rate * _ at he
  rw [sub_zero,mul_div_cancel₀ _ (u.rate_neg ht).ne] at he
  linarith only [he]

theorem anti (ht : 0 < 1+2*p.q) : StrictAnti u.Y := by
  intro x y h
  apply sub_neg.mp
  rw [Y,ordinate_sub p u.r ht.ne' u.det.ne]
  exact mul_neg_of_neg_of_pos (u.rate_neg ht) (sub_pos.mpr h)

theorem restoring (ht : 0 < 1+2*p.q) {y : ℝ} (hy : u.Y y = w.r ∨ u.Y y = w.s) :
    w.params.R (u.Y y/w.r) = -c p u.r*p.t*(y-p.A)*(1+y)/(u.v.B*w.r)^2 := by
  let z := zeroTraceLine p y
  have he : dampingNumerator p u.r z = 0 := by
    rw [show z = _ from rfl,u.factor w]
    rcases hy with h | h <;> simp [h]
  have hv := velocity_at_zero p u.r ht.ne' (ne_of_lt u.Qlow) y he
  let m := w.matrix.apply (chart p u.r z)
  have hm : m.2 = u.Y y/w.r := by
    dsimp [m,Perko.Chart.BothRoots.matrix,Perko.Mat.apply,Y,ordinate,z]; ring
  have hne : m.2 ≠ 0 := by
    rw [hm]
    rcases hy with h | h <;> rw [h]
    · exact div_ne_zero w.hr.ne' w.hr.ne'
    exact div_ne_zero (w.hr.trans w.hrs).ne' w.hr.ne'
  have h : w.params.field.eval m = (-c p u.r*p.t*(y-p.A)*(1+y)/(u.v.B*w.r)^2,0) := by
    have hh := w.velocity (chart p u.r z)
    have hu : u.v.field.eval (chart p u.r z) = lin p u.r (p.field.eval z) :=
      raw_velocity _ _ u.root u.det.ne z
    rw [hu,hv] at hh
    refine hh.trans ?_
    dsimp only [Perko.Chart.BothRoots.matrix,Perko.Mat.apply]
    apply Prod.ext
    · dsimp; ring
    simp
  have hy' : m.1 = -w.params.chart.g/m.2 := by
    apply (eq_div_iff hne).mpr
    have he' := congrArg Prod.snd h
    dsimp [DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval] at he'
    linarith only [he']
  rw [← hm,DoubleParams.R,Perko.Chart.R,← hy']
  exact congrArg Prod.fst h

theorem residues (hp : Saddle.NegativeSink p) (hf : p.four) :
    0 < w.params.U ∧ 0 < w.params.V := by
  have ht : 0 < 1+2*p.q := by linarith [hp.short_index hf]
  obtain ⟨l,hl⟩ := u.onto ht w.r
  obtain ⟨v,hv⟩ := u.onto ht w.s
  obtain ⟨h₁,h₂,h₃⟩ := u.place w hp hf
  have hr := u.restoring w ht (.inl hl)
  have hs := u.restoring w ht (.inr hv)
  rw [hl,div_self w.hr.ne'] at hr
  rw [hv] at hs
  rw [← hl] at h₁
  rw [← hv] at h₂ h₃
  have hh := u.anti ht
  have hl' : 0 < l-p.A := sub_pos.mpr (hh.lt_iff_gt.mp h₁)
  have hv' : v-p.A < 0 := sub_neg.mpr (hh.lt_iff_gt.mp h₂)
  have hvv : 0 < 1+v := by linarith [hh.lt_iff_gt.mp h₃]
  have hll : 0 < 1+l := by linarith [hp.regular.1]
  have hscale := mul_pos (neg_pos.mpr u.det) (show 0 < p.t from inv_pos.mpr ht)
  have hb : 0 < u.v.B := u.Bpos
  have hden := sq_pos_of_pos (mul_pos hb w.hr)
  have hk : 0 < w.params.K-1 := sub_pos.mpr ((one_lt_div w.hr).mpr w.hrs)
  constructor
  · unfold DoubleParams.U; rw [hr]
    exact div_pos (div_pos (mul_pos (mul_pos hscale hl') hll) hden) hk
  change 0 < -w.params.R (w.s/w.r)/(w.params.K-1)
  rw [hs]
  exact div_pos (neg_pos.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hscale hv') hvv) hden)) hk

end
end FourCycles.Oblique.NegativeFrame
