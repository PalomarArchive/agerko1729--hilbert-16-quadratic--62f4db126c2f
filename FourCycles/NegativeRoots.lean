module

public import FourCycles.NegativeOuter

@[expose] public section

/-! # Two positive damping roots in the oblique negative-index frame -/

namespace FourCycles.Oblique.NegativeFrame
open Set
noncomputable section
variable {p : Params} (u : NegativeFrame p)

def v := raw p u.r
def Y := ordinate p u.r

theorem above (hf : p.four) : u.v.aboveSink := by
  obtain ⟨a,hy,ha,hn⟩ := hf
  let e := rawChange p u.r u.root u.det.ne
  have he : e.map a = chart p u.r a := raw_apply p u.r u.root u.det.ne a
  have h₄ : 4 ≤ (p.field.hyperbolicNest a).encard := hn.trans (encard_mono (fun _ h => h.1))
  refine ⟨e.map a,?_,?_,h₄.trans (e.hyperbolic_le a
    ((matrix p u.r).linear.contDiff.add contDiff_const))⟩
  · rw [he]; exact ordinate_mark_pos p u.r u.root u.det.ne ha.1 hy
  rw [he,v,raw_trace _ _ u.det.ne]; exact ha.2

theorem signs (h : 0 < p.A) (hn : 1+2*p.q ≠ 0) (ha : 0 < p.α) (hb : 0 < p.β) :
    dampingNumerator p u.r (zeroTraceLine p p.A) < 0 ∧
      0 < dampingNumerator p u.r (zeroTraceLine p (-1)) := by
  have h₀ : 0 < 1+p.A := by linarith
  have hR : p.R p.A < 0 := neg_pos.mp ((div_pos_iff_of_pos_right h₀).mp ha)
  have hS : 0 < p.R (-1) := (div_pos_iff_of_pos_right h₀).mp hb
  have hh : 0 < (1+2*Q p u.r)*σ p u.r := by simp [σ,u.det]; linarith [u.Qlow]
  rw [old_zeros _ _ h hn (.inr rfl),old_zeros _ _ h hn (.inl rfl)]
  exact ⟨mul_neg_of_pos_of_neg hh hR,mul_pos hh hS⟩

theorem both (hp : Saddle.NegativeSink p) (hf : p.four) : Nonempty u.v.BothRoots := by
  have ha := u.above hf
  have hb : 0 < u.v.B := u.Bpos
  have hq : u.v.q < -(1/2) := u.Qlow
  have hg := Perko.Chart.negative_same ha hb hq u.score
  have hv := (u.signs hp.regular.1 hp.regular.2.2.2 hp.sink (hp.four_bounds hf).2.1).1
  rw [damping_eq p u.r u.root u.det.ne] at hv
  change u.v.B*(u.Y p.A)^2+u.v.d*u.Y p.A-(1+2*u.v.q)*u.v.g < 0 at hv
  have hd : 0 < u.v.d^2+4*u.v.B*(1+2*u.v.q)*u.v.g := by
    linarith only [mul_neg_of_pos_of_neg hb hv,sq_nonneg (2*u.v.B*u.Y p.A+u.v.d)]
  have hc := mul_neg_of_neg_of_pos (show 1+2*u.v.q < 0 by linarith) hg
  obtain ⟨a,hy,ht,hn⟩ := ha
  rcases Perko.Chart.classify_roots (Perko.Chart.strong_mark hn) hy hb.ne' hc.ne hd.ne'
    with ⟨⟨w⟩⟩ | h
  · rw [w.prod] at hc
    exact ((mul_pos (mul_pos hb w.hs) w.hr).not_ge hc.le).elim
  exact h

variable (w : u.v.BothRoots)

theorem factor (y : ℝ) :
    dampingNumerator p u.r (zeroTraceLine p y) = u.v.B*(u.Y y-w.r)*(u.Y y-w.s) := by
  rw [damping_eq p u.r u.root u.det.ne]
  change u.v.B*(u.Y y)^2+u.v.d*u.Y y-(1+2*u.v.q)*u.v.g = _
  rw [w.sum,w.prod]; ring

def rate := p.t*|c p u.r| *(1+2*Q p u.r)
theorem rate_neg (ht : 0 < 1+2*p.q) : u.rate < 0 := by
  apply mul_neg_of_pos_of_neg (mul_pos (inv_pos.mpr ht) (abs_pos.mpr u.det.ne))
  linarith [u.Qlow]

theorem place (hp : Saddle.NegativeSink p) (hf : p.four) :
    w.r < u.Y p.A ∧ u.Y p.A < w.s ∧ w.s < u.Y (-1) := by
  obtain ⟨ha,hb⟩ := u.signs hp.regular.1 hp.regular.2.2.2 hp.sink (hp.four_bounds hf).2.1
  rw [u.factor w] at ha hb
  have hB : 0 < u.v.B := u.Bpos
  rw [mul_assoc] at ha
  rcases mul_neg_iff.mp (neg_of_mul_neg_right ha hB.le) with ⟨hl,hr⟩ | ⟨hl,hr⟩
  swap
  · linarith [w.hrs]
  have he : u.Y p.A < u.Y (-1) := by
    apply sub_neg.mp
    rw [Y,ordinate_sub p u.r hp.regular.2.2.2 u.det.ne]
    exact mul_neg_of_neg_of_pos (u.rate_neg (by linarith [hp.short_index hf])) (by linarith [hp.regular.1])
  exact ⟨by linarith,by linarith,sub_pos.mp (pos_of_mul_pos_right hb
    (mul_pos hB (by linarith)).le)⟩

end
end FourCycles.Oblique.NegativeFrame
