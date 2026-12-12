module

public import FourCycles.SourceNear

@[expose] public section

/-!
# Line comparison up to the critical ratio (§§10.4 and 11.4)

Up to that ratio the cubic correction on the left has positive
derivative even if the uncorrected cubic has passed its maximum.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)
include s

theorem cubic_increases (hb : p.p < s.w.b) (hlim : p.p ≤ p.pStar)
    {x : ℝ} (hx : x ∈ Ioo 0 p.p) : 0 < WeakPower.D s.w x := by
  have hh := sub_pos.mpr (hx.2.trans hb)
  have ht := sub_pos.mpr hx.2
  have hu := sub_pos.mpr (s.w.one.trans s.c)
  have hv := sub_pos.mpr hb
  have hw := sub_pos.mpr ((hx.2.trans s.one).trans s.c)
  have hp : 0 < x := hx.1
  have hpoly : 0 < (2*s.w.c-3*x)*(p.p-x)*(s.w.b-x)+(s.w.b-p.p)*x*(s.w.c-x) := by
    rcases le_or_gt (3*x) (2*s.w.c) with he|he
    · have := sub_nonneg.mpr he
      positivity
    have h₁ : 3*(p.p-x)-2*(s.w.b-p.p) ≤ 2*s.w.c-3*x := by
      unfold Params.pStar at hlim
      unfold Shape.c
      linarith only [hlim]
    have h₂ : 0 < x-2*(p.p-x) := by linarith only [s.one,s.c,he]
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos ht hh).le,
      mul_pos (mul_pos hv hp) hu,mul_pos (mul_pos hv h₂) hh,mul_pos (sq_pos_of_pos ht) hh]
  have he : WeakPower.D s.w x =
      ((2*s.w.c-3*x)*(p.p-x)*(s.w.b-x)+(s.w.b-p.p)*x*(s.w.c-x)) /
        (x*(s.w.c-x)*(p.p-x)*(s.w.b-x)) := by
    have := sub_ne_zero.mpr hx.2.ne
    have := sub_ne_zero.mpr (hx.2.trans hb).ne
    unfold WeakPower.D WeakPower.g WeakPower.r
    field_simp
    ring
  rw [he]
  exact div_pos hpoly (by positivity)

theorem c_increases (ha : p.α < 0) (hb : p.p < s.w.b) (hlim : p.p ≤ p.pStar)
    (hq : p.q ≤ p.p) {x : ℝ} (hx : x ∈ Ioo 0 p.A) : 0 < C2 p x := by
  have hl := z_order hx.1 hx.2
  have hh : s.logZ x < 0 := div_neg_of_pos_of_neg
    (s.cubic_increases hb hlim ⟨(z_mem hx.1).1,hl⟩) (B_left hx)
  exact (mul_pos_of_neg_of_neg (sub_neg.mpr (s.left_cap hb.le hx)) hh).trans
    (s.c_left ha hq hx (hl.trans hb))

theorem line_case (ha : p.α < 0) (hb : p.p ≤ s.w.b) (hp : eta p ≤ p.p)
    (far : ∀ x y, x ∈ Ioo 0 p.A → p.A < y → 0 < W p y → p.k*p.A+p.q*y ≤ 0 →
      slope p y = slope p x → 0 ≤ C2 p x) : WaveTest p := by
  intro l n m r hr _ a
  have hq : p.q ≤ p.p := by unfold eta at hp;linarith [s.h.hi]
  apply a.order_line hr s.h.reg (fun _ h => (s.left_cap hb h).le)
    (fun _ h h' hs => s.slope_fall ha hq h h' hs)
  intro x y ν hx hy hw hν hheight hs
  rcases lt_or_ge 0 (p.k*p.A+p.q*y) with ht|ht
  · have hd : 0 < Source.D p (z y) := by
      rw [s.pole_num (s.h.reg.1.trans hy)]
      have := s.h.reg.1
      have := this.trans hy
      positivity
    exact s.near_order ha hb hp hx hy hν hheight hd hs
  have hn : p.q < 0 := neg_of_mul_neg_left (by linarith only [ht,mul_pos s.h.hk s.h.reg.1])
    (s.h.reg.1.trans hy).le
  exact (mul_neg_of_pos_of_neg hν.1
    (s.far_negative hy hn ht hw.le (hs.trans_lt (s.left_cap hb hx)).le)).trans_le (far _ _ hx hy hw ht hs)

end FourCycles.Saddle.CommonSource

namespace FourCycles.Saddle.LowIndex
variable {p : Params} (hi : LowIndex p)
include hi

theorem line_bounded (ha : p.α < 0) (hlim : p.p ≤ p.pStar) (hp : eta p ≤ p.p) : WaveTest p := by
  intro l n m r hr hm a
  obtain ⟨s⟩ := hi.source ha.le hm
  have hb := s.peak_above hm (.inl hlim)
  have hq : p.q ≤ p.p := by unfold eta at hp;linarith [hi.hi]
  exact s.line_case ha hb.le hp (fun _ _ hx _ _ _ _ => (s.c_increases ha hb hlim hq hx).le) hr hm a

theorem negative_bounded (ha : p.α < 0) (hq : p.q < 0) (hlim : p.p ≤ p.pStar) : WaveTest p := by
  rcases le_or_gt p.A 1 with h|h
  · exact hi.negative_small hq h ha
  apply hi.line_bounded ha hlim
  rw [eta,Params.p,le_div_iff₀ (by linarith)]
  linarith only [h,mul_neg_of_neg_of_pos hq (show 0 < 1+p.A by linarith)]

end FourCycles.Saddle.LowIndex
