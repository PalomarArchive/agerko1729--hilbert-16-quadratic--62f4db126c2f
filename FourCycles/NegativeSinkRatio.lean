module

public import FourCycles.NegativeTransfer
public import FourCycles.UpperContact

@[expose] public section

/-!
# Exterior force divided by height (§10)

We differentiate the partial fractions instead of factoring the restoring
quartic. On the positive part of the force, −D grows more slowly than
the power S, and height grows more quickly than S.
-/

namespace FourCycles.DoubleParams
open Set
noncomputable section
variable {p : DoubleParams} {y : ℝ}

theorem height_rate (hp : p.regular) (hy : p.K < y) :
    p.k*(p.F y-p.F p.K) < y*p.Fd y := by
  let f := fun s => p.A s*p.S s/s^2-p.k*(p.F s-p.F p.K)
  have hd (s : ℝ) (hs : p.K ≤ s) :
      HasDerivAt f (p.S s*((1+p.K)*s-2*p.K)/s^3) s := by
    have ht : 0 < s := by linarith [hp.1]
    have hu := hasDerivAt_id s
    have ha := (hu.sub_const 1).mul (hu.sub_const p.K)
    have he := ((ha.mul (p.S_deriv ht)).div (hu.pow 2) (pow_ne_zero 2 ht.ne')).sub
      (((p.F_deriv hp ht).sub_const (p.F p.K)).const_mul p.k)
    apply he.congr_deriv
    dsimp [Fd,A]; field_simp; ring
  have hm : StrictMonoOn f (Ici p.K) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro s (hs : p.K < s)
    rw [(hd s hs.le).deriv]
    have ht : 0 < s := by linarith [hp.1]
    have ha : 0 < (1+p.K)*s-2*p.K := by nlinarith [hp.1]
    unfold S; positivity
  have hi := hm (show p.K ∈ Ici p.K by simp) hy.le hy
  rw [show f p.K = 0 by simp [f,A]] at hi
  have hz : 0 < y := by linarith [hp.1]
  rw [show y*p.Fd y = p.A y*p.S y/y^2 by unfold Fd; field_simp]
  exact sub_pos.mp hi

def RatioTest (p : DoubleParams) : Prop :=
  p.q < 0 ∧ 0 < p.C ∧ 0 ≤ p.U ∧ 0 ≤ p.V

theorem ratio_of_negative (h : p.largeNegative) : p.RatioTest :=
  ⟨by linarith [h.2.1],h.2.2.1,h.2.2.2.2.1.le,h.2.2.2.2.2.le⟩

theorem force_rate_of_ratio (hp : p.regular) (h : p.RatioTest) (hy : p.K < y)
    (hN : p.N y < 0) : y*p.Fd y*p.slope y < -p.k*p.D y := by
  have hz : 0 < y := by linarith [hp.1]
  have hv : 0 < y-1 := by linarith [hp.1]
  have hw := sub_pos.mpr hy
  have hd := hp.2.2.2.2
  have hq := h.1
  have hk : 0 < p.K := by linarith [hp.1]
  obtain ⟨hC,hU,hV⟩ := h.2
  have he : p.A y*p.slope y+(p.k-1)*y^2*p.N y =
      -y^2*(p.C+(-p.q)*p.K/((1+2*p.q)^2*y^2)+p.U/(y-1)^2+p.K*p.V/(y-p.K)^2) := by
    rw [p.N_eq hp hz.ne' (by linarith) hy.ne']
    unfold slope A γ B b L k
    field_simp; ring
  have hn : 0 < -p.q := neg_pos.mpr hq
  have hm : p.A y*p.slope y+p.k*y^2*p.N y < 0 := by
    have hr : p.A y*p.slope y+(p.k-1)*y^2*p.N y < 0 := by
      rw [he]; exact mul_neg_of_neg_of_pos (by linarith [sq_pos_of_pos hz]) (by positivity)
    linarith only [hr,mul_neg_of_pos_of_neg (sq_pos_of_pos hz) hN]
  have hs : 0 < p.S y := Real.rpow_pos_of_pos hz _
  unfold Fd D
  field_simp
  linarith only [hm]

theorem force_height_of_ratio (hp : p.regular) (h : p.RatioTest) (hy : p.K < y)
    (hF : p.F p.K < p.F y) (hR : p.R y < 0) :
    0 < -p.D y ∧ p.slope y*(p.F y-p.F p.K) < -p.D y := by
  have hA := p.A_high hp.1 hy
  have hz : 0 < y := by linarith [hp.1]
  have hN : p.N y < 0 := div_neg_of_neg_of_pos hR hA
  have hd : 0 < -p.D y := neg_pos.mpr (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hz _) hN)
  refine ⟨hd,?_⟩
  rcases le_or_gt (p.slope y) 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hF.le)).trans_lt hd
  have h₁ := mul_lt_mul_of_pos_right (height_rate hp hy) hs
  have h₂ := (force_rate_of_ratio hp h hy hN)
  have hk : 0 < p.k := by unfold k; linarith [h.1]
  apply (mul_lt_mul_iff_right₀ hk).mp
  linarith only [h₁,h₂]

theorem force_rate (hp : p.regular) (h : p.largeNegative) (hy : p.K < y)
    (hN : p.N y < 0) : y*p.Fd y*p.slope y < -p.k*p.D y :=
  force_rate_of_ratio hp (ratio_of_negative h) hy hN

theorem force_height (hp : p.regular) (h : p.largeNegative) (hy : p.K < y)
    (hF : p.F p.K < p.F y) (hR : p.R y < 0) :
    0 < -p.D y ∧ p.slope y*(p.F y-p.F p.K) < -p.D y :=
  force_height_of_ratio hp (ratio_of_negative h) hy hF hR

end
end FourCycles.DoubleParams
