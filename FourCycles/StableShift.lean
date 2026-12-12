module

public import FourCycles.StableInitial
public import FourCycles.StableDistance

@[expose] public section

/-! # Logarithmic rate comparison and the shift test (§9) -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
variable {p : Params} {x y t ν : ℝ}
namespace Mix
variable (w : Mix p)
include w

/-- Dividing the excess slope by the fractional weight gives a
strictly increasing function on each open wing. -/
theorem log_rate (ht : 0 < t) (he : t ≠ p.A) :
    (Saddle.slope p t-p.γ)*((2-t)/(t*(1+t))) < deriv (Saddle.slope p) t := by
  let m := index p
  let a := p.A
  let v := (2-t)/(t*(1+t))
  let z := t^2/(1+t)^3
  have ha : 0 < a := w.A
  have hm : 0 < m := w.idx
  have hg : 0 < a-m := sub_pos.mpr w.station
  have hn : t-a ≠ 0 := sub_ne_zero.mpr he
  have hz : 0 < z := by unfold z;positivity
  have hf : Cert.f m a t*v < Cert.df m a t := by
    rw [←sub_pos,show Cert.df m a t-Cert.f m a t*v = z by
      unfold Cert.df Cert.f v z;field_simp;ring]
    exact hz
  have hh : Cert.g m a t*v < Cert.dg m a t := by
    rw [←sub_pos,show Cert.dg m a t-Cert.g m a t*v = z*(a-m)/(t-a)^2 by
      unfold Cert.dg Cert.g Cert.K v z;field_simp;ring]
    positivity
  have hi : Cert.h m a t*v < Cert.dh m a t := by
    rw [←sub_pos,show Cert.dh m a t-Cert.h m a t*v =
      z*a*(1+t)*(a+3*m*a+2*m*a^2+(2+3*a+m*a)*t)/(t-a)^4 by
      unfold Cert.dh Cert.h Cert.L v z;field_simp;ring]
    positivity
  rw [w.rate ht he,w.value ht he]
  unfold m a v at hf hh hi
  linarith only [mul_lt_mul_of_pos_left hf w.first,mul_lt_mul_of_pos_left hh w.second,
    mul_lt_mul_of_pos_left (add_lt_add hh hi) w.third]

theorem log_kr (ht : 0 < t) (he : t ≠ p.A) (hs : Saddle.slope p t < p.γ) :
    0 < (kr p t-index p*Cert.Large.ratio (index p) p.A t)*heightD p t := by
  have hv := sub_pos.mpr hs
  have hd := heightD_ne p ht he
  have hf := neg_pos.mpr (w.negative ht he)
  have hm := w.idx
  have ha := w.A
  have hk := w.k
  have hh := mul_pos (div_pos (mul_pos hk hf) hv) (sub_pos.mpr (w.log_rate ht he))
  have hterm : index p*Cert.Large.ratio (index p) p.A t =
      p.k*(-F p t/heightD p t)*((t-2)/(t*(1+t))) := by
    rw [w.weight ht he,w.frac_index.2]
    unfold Cert.Large.ratio Cert.Large.bn Cert.Large.bd
    field_simp
  rw [hterm,kr,D2]
  convert! hh using 1
  field_simp;ring

end Mix
namespace Peak
variable (h : Peak p ν x y) (w : Mix p) (hm : 2 ≤ index p)
include h w hm
open Cert.Large

theorem log_bounds :
    kr p x < index p*Cert.Large.ratio (index p) p.A x ∧ index p*Cert.Large.ratio (index p) p.A y < kr p y := by
  have hs := (h.signs w (hm.trans w.station.le)).2.2.2
  have hy := w.A.trans h.right
  exact ⟨sub_neg.mp (neg_of_mul_pos_left (w.log_kr h.left.1 h.left.2.ne hs)
      (heightD_left p h.left.1 h.left.2).le),
    sub_pos.mp (pos_of_mul_pos_left (w.log_kr hy h.right.ne' (h.eqn.symm.trans_lt hs))
      (heightD_right p hy h.right).le)⟩

theorem past : 1+2*index p < y := by
  by_contra! hy
  have ha := hm.trans w.station.le
  have hx := (h.signs w ha).2.2.1
  have hh := h.rates w ha
  have horder := (one_lt_div (h.kr_pos w ha)).mp (hh.1.trans_le hh.2)
  obtain ⟨hl,hr⟩ := h.log_bounds w hm
  exact ((mul_lt_mul_of_pos_left (initial hm w.station ⟨h.left.1,hx⟩ ⟨h.right,hy⟩) w.idx).trans
    (hr.trans (horder.trans hl))).false

omit hm
def shiftCoeff (m : ℝ) := (m+1)^4*(m-2)/(2*m-1)^2

theorem large_shift (hi : 15/7 ≤ index p) :
    (kr p x/kr p y-1)*TailRates.factor (index p) p.A y < shiftCoeff (index p) := by
  let m := index p
  let a := p.A
  have hm : 2 ≤ m := by change 15/7 ≤ m at hi;linarith
  have ha := hm.trans w.station.le
  have hx := (h.signs w ha).2.2.1
  have hy := h.past w hm
  have hh := h.log_bounds w hm
  have hmx : 0 < m := w.idx
  have hay : a < y := h.right
  have ha' : 0 < a := w.A
  have hy' : 0 < y := w.A.trans h.right
  have hw : 0 < y-2 := sub_pos.mpr (ha.trans_lt h.right)
  have hv : 0 < 2*m-1 := by linarith
  have hN : 0 < Cert.num m a y := w.upper_num h.right
  have hB : 0 < bn m a y := mul_pos hw hN
  have hD := bd_pos hmx ha' hay
  have hb : 0 < Cert.Large.ratio m a y := div_pos hB hD
  have hs := shift_bound hi w.station h.right hy
  have he := hh.1.trans (mul_lt_mul_of_pos_left (uniform hm w.station ⟨h.left.1,hx⟩) hmx)
  have hc : kr p x/kr p y < (57/100)/Cert.Large.ratio m a y := by
    rw [div_lt_div_iff₀ (h.kr_pos w ha) hb]
    have hd : m*Cert.Large.ratio m a y < kr p y := hh.2
    change kr p x < m*(57/100) at he
    linarith only [mul_lt_mul_of_pos_right he hb,hd]
  have hu : 0 < TailRates.factor m a y := by unfold TailRates.factor;positivity
  have hg : (57/100/Cert.Large.ratio m a y-1)*TailRates.factor m a y < shiftCoeff m := by
    have hd : 0 < sc m a y := hs
    rw [←sub_pos,show shiftCoeff m-(57/100/Cert.Large.ratio m a y-1)*TailRates.factor m a y =
      sc m a y / (100*(2*m-1)^2*(y-2)*y^3) by
        unfold shiftCoeff TailRates.factor sc Cert.Large.ratio bn
        have hh' := pow_pos hv 2
        generalize (2*m-1)^2 = z at hh' ⊢
        field_simp]
    positivity
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hc 1) hu).trans hg

theorem alternatives (hi : 9/5 < index p) (ha : 2 < p.A) :
    (TailRates (index p) p.A x y (kr p x) (kr p y) ∧
      TailRates.Wide (index p) p.A x y (kr p x) (kr p y)) ∨
    (2 < index p ∧ 1+2*index p < y ∧
      (kr p x/kr p y-1)*TailRates.factor (index p) p.A y < shiftCoeff (index p)) := by
  rcases lt_or_ge (index p) (15/7) with hh | hh
  · have hs := h.tail w ha ⟨hi,hh⟩
    rcases hs.split (fun hv => h.past w hv.le) with he | ⟨hm,he⟩
    · exact .inl ⟨hs,he⟩
    right
    refine ⟨hm,h.past w hm.le,he.trans_le ?_⟩
    let m := index p
    change 9*(m-2) ≤ shiftCoeff m
    have h₁ : 0 < m-2 := sub_pos.mpr hm
    have h₂ : 0 < 2*m-1 := by linarith
    rw [shiftCoeff,le_div_iff₀ (by positivity)]
    have h₃ : 3*(2*m-1) ≤ (m+1)^2 := by nlinarith only [sq_nonneg (m-2)]
    have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(2*m-1)) h₃ 2
    linarith only [mul_le_mul_of_nonneg_left h₄ h₁.le]
  have hm : 2 < index p := by linarith
  exact .inr ⟨hm,h.past w hm.le,h.large_shift w hh⟩

end Peak

end
end FourCycles.One.Stable
