module

public import FourCycles.StableFirst
public import FourCycles.StableTailRange

@[expose] public section

/-! # Locating an adverse maximum on a displaced line -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
variable {p : Params} {ν x y t c : ℝ}

def D2 (p : Params) (t : ℝ) := deriv (Saddle.slope p) t / heightD p t
def kr (p : Params) (t : ℝ) := p.k*(-F p t)*D2 p t/(p.γ-Saddle.slope p t)

namespace Peak
variable (h : Peak p ν x y) (w : Mix p)
include h w

theorem excess_F : ν*(-F p y) < -F p x := by
  have hh := h.height
  rw [height_eq p (by linarith [w.q] : p.q ≠ -1)] at hh
  linarith only [hh,mul_pos (sub_pos.mpr h.nu.2) (neg_pos.mpr w.initial)]

theorem signs (ha : 2 ≤ p.A) :
    0 < D2 p y ∧ 0 < D2 p x ∧ x < 2 ∧ Saddle.slope p x < p.γ := by
  have hd : 0 < D2 p y := div_pos
    (large_rise w.toConditions w.high (ha.trans h.right.le) h.right.ne' ha)
    (heightD_right p (w.A.trans h.right) h.right)
  have hdx := heightD_left p h.left.1 h.left.2
  have hx : 0 < D2 p x := pos_of_mul_pos_right (hd.trans_le h.curvature) h.nu.1.le
  have hh : deriv (Saddle.slope p) x < 0 :=
    (div_pos_iff.mp hx).resolve_left (fun h => hdx.not_gt h.2) |>.1
  exact ⟨hd,hx,lt_of_not_ge (fun he => hh.not_gt (large_rise w.toConditions w.high he h.left.2.ne ha)),
    lt_of_not_ge (fun he => hh.not_gt (left_rise w.toConditions h.left he))⟩

theorem kr_pos (ha : 2 ≤ p.A) : 0 < kr p y := by
  obtain ⟨hd,_,_,he⟩ := h.signs w ha
  exact div_pos (mul_pos (mul_pos w.k (neg_pos.mpr (w.negative (w.A.trans h.right) h.right.ne'))) hd)
    (sub_pos.mpr (h.eqn.symm.trans_lt he))

theorem rates (ha : 2 ≤ p.A) :
    1 < (-F p x)/(ν*(-F p y)) ∧ (-F p x)/(ν*(-F p y)) ≤ kr p x/kr p y := by
  have hν := h.nu.1
  have hx := neg_pos.mpr (w.negative h.left.1 h.left.2.ne)
  have hy := neg_pos.mpr (w.negative (w.A.trans h.right) h.right.ne')
  have hh := h.signs w ha
  have hden := sub_pos.mpr hh.2.2.2
  have hk := w.k
  refine ⟨(one_lt_div (mul_pos hν hy)).mpr (h.excess_F w),?_⟩
  rw [div_le_div_iff₀ (mul_pos hν hy) (h.kr_pos w ha)]
  unfold kr
  rw [←h.eqn]
  have he : D2 p y ≤ ν*D2 p x := h.curvature
  have hz := mul_le_mul_of_nonneg_left he
    (show 0 ≤ p.k*(-F p x)*(-F p y)/(p.γ-Saddle.slope p x) by positivity)
  convert! hz using 1 <;> ring

end Peak

namespace Mix
variable (w : Mix p)
include w

theorem bound_kr (ht : 0 < t) (hn : t ≠ p.A) (hs : Saddle.slope p t < p.γ)
    (h : Cert.Columns (index p) p.A t ((index p+2)*c) 0) :
    0 < (kr p t-c)*(t-p.A) := by
  let m := index p
  have hm : 0 < m := w.idx
  let Q := Cert.test m p.A t ((m+2)*c) 0 (Saddle.slope p t-p.γ) (deriv (Saddle.slope p) t)
  have hz : 0 < Q := by simpa only [mul_zero] using w.test ht hn h
  have hf := sub_pos.mpr hs
  have hv : 0 < Q/((m+2)*(1+t)*(p.γ-Saddle.slope p t)) := by positivity
  convert! hv using 1
  unfold kr D2
  rw [mul_assoc,w.signed_rate (c := (m+2)*c) (b := 0) ht hn,w.frac_index.2]
  simp only [mul_zero,sub_zero]
  change (m/(m+1)*((m+1)/(m*(m+2))*
    (Q/((t-p.A)*(1+t)) - (m+2)*c*(Saddle.slope p t-p.γ)))/(p.γ-Saddle.slope p t)-c)*(t-p.A) = _
  field_simp;ring

end Mix

structure TailRates (m a x y L R : ℝ) : Prop where
  idx : m ∈ Ioo (9/5) (15/7)
  radius : max 2 m < a
  inner : x ∈ Ioo 0 2
  outer : a < y
  left : 2/5 ≤ x → L < max 2 m/2
  uniform : L < max 2 m/2 + 7/100
  shape : L < max 2 m/2 + (a-max 2 m)/(8*a)
  lower : 1+15*(a-max 2 m)/(4*y) < R
  order : R < L

theorem Peak.tail (h : Peak p ν x y) (w : Mix p) (ha : 2 < p.A)
    (hm : index p ∈ Ioo (9/5) (15/7)) :
    TailRates (index p) p.A x y (kr p x) (kr p y) := by
  have hA := max_lt ha w.station
  have hsig := h.signs w ha.le
  have ht := h.rates w ha.le
  have hp := (one_lt_div (h.kr_pos w ha.le)).mp (ht.1.trans_le ht.2)
  have hu (k : Cert.Tail.Wing) (hi : x ∈ Cert.Tail.region k p.A) :
      kr p x < Cert.Tail.rate k (index p) p.A x :=
    sub_neg.mp (neg_of_mul_pos_left (w.bound_kr h.left.1 h.left.2.ne hsig.2.2.2
      (Cert.Tail.columns k hm hA hi)) (sub_nonpos.mpr h.left.2.le))
  have hv : 1+15*(p.A-max 2 (index p))/(4*y) < kr p y :=
    sub_pos.mp (pos_of_mul_pos_left (w.bound_kr (w.A.trans h.right) h.right.ne'
      (h.eqn.symm.trans_lt hsig.2.2.2) (Cert.Tail.columns .outer hm hA h.right))
      (sub_nonneg.mpr h.right.le))
  have he : 2/5 ≤ x → kr p x < max 2 (index p)/2 := fun hh => hu .near ⟨hh,hsig.2.2.1⟩
  refine ⟨hm,hA,⟨h.left.1,hsig.2.2.1⟩,h.right,he,?_,?_,hv,hp⟩
  · rcases le_or_gt (2/5) x with h' | h'
    · linarith [he h']
    exact hu .uniform ⟨h.left.1,h'⟩
  rcases le_or_gt (2/5) x with h' | h'
  · exact (he h').trans (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hA) (by linarith)))
  exact hu .shape ⟨h.left.1,h'⟩

end
end FourCycles.One.Stable
