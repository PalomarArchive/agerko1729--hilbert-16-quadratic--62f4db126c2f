module

public import FourCycles.SourceProxy

@[expose] public section

/-! # Secant comparison for the auxiliary powers (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.SourceProxy
variable {p : Params} (g : SourceProxy p)
include g

theorem secant {x y : ℝ} (hx : 0 < x) (hl : x < g.a) (hy : p.A < y) :
    g.F x-g.F g.a ≤ g.D x*height p x ∧ g.D y*height p y ≤ g.F y-g.F g.a := by
  let f := fun t v : ℝ => g.F v-t*height p v
  have hc {v t : ℝ} (hv : 0 < v) : ContinuousAt (f t) v :=
    ((g.deriv hv).sub ((height_derivative p g.h.reg hv).const_mul t)).continuousAt
  have hd {v t : ℝ} (hv : 0 < v) (he : v ≠ p.A) :
      HasDerivAt (f t) ((g.D v-t)*heightD p v) v := by
    rw [sub_mul,←g.factor hv he]
    exact (g.deriv hv).sub ((height_derivative p g.h.reg hv).const_mul t)
  have h₁ : MonotoneOn (f (g.D x)) (Icc x g.a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun _ h => (hc (hx.trans_le h.1)).continuousWithinAt)
    · rw [interior_Icc]
      exact fun _ h => (hd (hx.trans h.1) (h.2.trans_le g.bound).ne).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro v h
    rw [(hd (hx.trans h.1) (h.2.trans_le g.bound).ne).deriv]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (g.D_anti hx h.1.le (.inl h.2)))
      (heightD_left p (hx.trans h.1) (h.2.trans_le g.bound)).le
  have h₂ : MonotoneOn (f (g.D y)) (Icc p.A y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun _ h => (hc (g.h.reg.1.trans_le h.1)).continuousWithinAt)
    · rw [interior_Icc]
      exact fun _ h => (hd (g.h.reg.1.trans h.1) h.1.ne').differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro v h
    rw [(hd (g.h.reg.1.trans h.1) h.1.ne').deriv]
    exact mul_nonneg (sub_nonneg.mpr (g.D_anti (g.h.reg.1.trans h.1) h.2.le (.inr (.inl h.1))))
      (heightD_right p (g.h.reg.1.trans h.1) h.1).le
  have hA : height p p.A = 0 := by simp [height]
  have ha : 0 ≤ height p g.a := by
    rcases eq_or_ne g.a p.A with h | h
    · rw [h,hA]
    exact (height_pos p g.h.reg g.pos h).le
  have hx' := h₁ (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl.le
  have hy' := h₂ (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy.le
  unfold f at hx' hy'
  rw [hA] at hy'
  exact ⟨by linarith only [hx',mul_nonneg (g.D_pos (.inl hl)).le ha],
    by linarith only [hy',g.minimum]⟩

theorem compare {x y ν : ℝ} (hx : 0 < x) (hl : x < g.a) (hy : p.A < y) (hν : ν ∈ Ioo 0 1)
    (hh : ν*height p x < height p y) (hF : g.F y ≤ g.F x ∨ g.a = p.A) :
    ν*(g.T y/heightD p y) < g.T x/heightD p x := by
  have h₁ := g.D_pos (.inl hl)
  have h₂ := g.D_pos (.inr hy)
  have hp : 0 < height p x := height_pos p g.h.reg hx (hl.trans_le g.bound).ne
  have he : ν*g.D y*g.F x < g.D x*g.F y := by
    rcases le_or_gt (g.F y) (g.F x) with h | h
    · obtain ⟨ha,hb⟩ := g.secant hx hl hy
      apply (mul_lt_mul_iff_left₀ hp).mp
      linarith only [mul_lt_mul_of_pos_right hh (mul_pos h₂ (g.Fpos x)),
        mul_le_mul_of_nonneg_right hb (g.Fpos x).le,mul_le_mul_of_nonneg_right ha (g.Fpos y).le,
        mul_le_mul_of_nonneg_right h (g.Fpos g.a).le]
    have h' := g.D_anti hx ((hl.trans_le g.bound).trans hy).le
      (.inr (.inr ⟨hF.resolve_left h.not_ge,hl.trans_le g.bound,hy⟩))
    linarith only [mul_lt_mul_of_pos_right hν.2 (mul_pos h₂ (g.Fpos x)),
      mul_le_mul_of_nonneg_right h' (g.Fpos x).le,mul_lt_mul_of_pos_left h h₁]
  have eq {v : ℝ} (hv : 0 < v) (hn : v ≠ p.A) : g.T v/heightD p v = g.D v/(eta p*g.F v) := by
    have := g.eta_pos
    have := g.Fpos v
    have := heightD_ne p hv hn
    field_simp
    linarith only [g.factor hv hn]
  rw [eq hx (hl.trans_le g.bound).ne,eq (g.h.reg.1.trans hy) hy.ne',←mul_div_assoc,
    div_lt_div_iff₀ (mul_pos g.eta_pos (g.Fpos y)) (mul_pos g.eta_pos (g.Fpos x))]
  linarith only [mul_lt_mul_of_pos_right he g.eta_pos]

end FourCycles.Saddle.SourceProxy
