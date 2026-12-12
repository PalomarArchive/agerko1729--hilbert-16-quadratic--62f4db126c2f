module

public import FourCycles.MidPeak

@[expose] public section

/-! # The increasing weight at the larger secant root -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Pair.Split
variable {p : Params} {s : Pair p} (w : Split s)

def rise (x : ℝ) := x^2*(x-w.b)

theorem rise_lt {x y : ℝ} (hx : 0 < x) (hb : w.b < x) (he : x < y) : w.rise x < w.rise y := by
  unfold rise
  exact mul_lt_mul (pow_lt_pow_left₀ he hx.le (by decide))
    (sub_le_sub_right he.le w.b) (sub_pos.mpr hb) (sq_nonneg _)

/-- A slope between the endpoint slopes would put both halves
of the weighted secant strictly below its comparison line. -/
theorem rising (hl : w.b < s.lo) : w.speed s.lo < w.speed s.hi := by
  have hu : w.c < s.hi := w.edge.resolve_left hl.not_gt
  have hp := (z_mem s.pos).1
  have hk := s.zl.trans s.zr
  let H := w.rise
  let K := w.speed s.lo
  have hH : 0 < H s.lo := mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hl)
  have hinc : H s.lo < H s.hi := w.rise_lt hp hl hk
  have ha : K*(s.lo-p.p) = H s.lo*(s.lo-w.c) := div_mul_cancel₀ _ (sub_neg.mpr s.zl).ne
  by_contra! hn
  have hb : H s.hi*(s.hi-w.c) ≤ K*(s.hi-p.p) := (div_le_iff₀ (sub_pos.mpr s.zr)).mp hn
  have hic : p.p < w.c := by
    by_contra! h
    have he : K ≤ H s.lo := by
      apply (mul_le_mul_right_of_neg (sub_neg.mpr s.zl)).mp
      rw [ha]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left h s.lo) hH.le
    have he' : H s.hi ≤ K := (mul_le_mul_iff_left₀ (sub_pos.mpr s.zr)).mp
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left h s.hi) (hH.trans hinc).le).trans hb)
    exact hinc.not_ge (he'.trans he)
  have he : H s.lo < K := by
    apply (mul_lt_mul_right_of_neg (sub_neg.mpr s.zl)).mp
    rw [ha]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hic _) hH
  have htest (x : ℝ) (hx : x ∈ Ioo s.lo s.hi) : H x*(x-w.c) < K*(x-p.p) := by
    rcases le_or_gt x w.c with h|h
    · calc
        _ ≤ H s.lo*(x-w.c) := mul_le_mul_of_nonpos_right (w.rise_lt hp hl hx.1).le (sub_nonpos.mpr h)
        _ < _ := by linarith only [ha,mul_lt_mul_of_pos_right he (sub_pos.mpr hx.1)]
    calc
      _ < H s.hi*(x-w.c) := mul_lt_mul_of_pos_right (w.rise_lt (hp.trans hx.1) (hl.trans hx.1) hx.2) (sub_pos.mpr h)
      _ ≤ _ := by
        rcases le_total K (H s.hi) with h'|h'
        · linarith only [hb,mul_le_mul_of_nonneg_right h' (sub_pos.mpr hx.2).le]
        exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hic.le _) (hH.trans hinc).le).trans
          (mul_le_mul_of_nonneg_right h' (sub_pos.mpr (hic.trans h)).le)
  have hA := add_pos zero_lt_one s.reg.1
  let f (y : ℝ) := (1+p.A)*s.U y-K*height p y
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt f ((1+p.A)*s.UD y-K*heightD p y) y :=
    ((s.Ud hy).const_mul _).sub ((height_derivative p s.reg hy).const_mul _)
  have hdec : StrictAntiOn f (Icc s.l s.r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y hy => (hd y (s.pos.trans_le hy.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    have hy' := s.pos.trans hy.1
    obtain ⟨h₁,h₂⟩ := w.velocities hy'
    rw [(hd _ hy').deriv,h₁,h₂]
    have ht := htest _ ⟨z_order s.pos hy.1,z_order hy' hy.2⟩
    unfold H rise at ht
    linarith only [mul_lt_mul_of_pos_right ht (mul_pos hA (weight_pos (p := p) hy'))]
  have hh := hdec (left_mem_Icc.mpr s.lt.le) (right_mem_Icc.mpr s.lt.le) s.lt
  unfold f at hh
  rw [s.equal,s.eqn] at hh
  exact lt_irrefl _ hh

end FourCycles.Saddle.Middle.Pair.Split
