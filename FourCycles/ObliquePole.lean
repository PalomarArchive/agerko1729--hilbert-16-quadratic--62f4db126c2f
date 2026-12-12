module

public import FourCycles.ObliqueBounds

@[expose] public section

/-!
# Coefficient bounds for both upper directions (Lemma 12.4)

For the pole estimate it suffices to use the strict bound on
β f(p) already in the admissibility inequalities. The extra
term in the ensuing square completion is absorbed by the
strict inequality J > 5ρ of the manuscript.
-/

noncomputable section
namespace FourCycles.Oblique.Upper

variable {cut : ℝ} (u : Upper cut)

theorem strict_bound :
    (u.S-u.b₀)*u.x*(1+u.x) < u.H*(u.x+u.y)^2 := by
  have hA := u.ha.1
  have hA' : 0 < 1+u.p.A := by linarith
  have hq := u.q_pos
  have hk := (Paired.ranges_wide u.p u.wide).1
  have hβ := u.ha.2.1.2.2.2.trans u.ha.2.2.2.1
  have hh := u.ha.2.2.2.2.2
  unfold Params.f at hh
  have he : (1-u.p.p)*(1+u.p.A) = 1 := by unfold Params.p; field_simp; ring
  have hS : u.S-u.b₀ = u.p.t*u.P*(u.p.k-u.p.p) := by
    unfold S b₀ Params.k Params.p
    field_simp
    ring
  rw [div_lt_div_iff₀ hk hβ] at hh
  have hj : (u.p.k-u.p.p)*u.p.β < u.p.k*u.p.θ*(1+u.p.A) := by
    calc
      _ = (1-u.p.p)*(u.p.k-u.p.p)*u.p.β*(1+u.p.A) := by
        linear_combination -(u.p.k-u.p.p)*u.p.β*he
      _ < _ := by linarith only [mul_lt_mul_of_pos_right hh hA']
  have hN : u.P*(u.p.k*u.p.θ) = (u.a+u.p.q)*u.N := by rw [u.theta]; unfold N; ring
  have hj' : u.P*(u.p.k-u.p.p)*((1+u.p.A)*u.p.β) <
      u.P*(u.p.k*u.p.θ)*(1+u.p.A)^2 := by
    linarith only [mul_lt_mul_of_pos_left hj (mul_pos u.P_pos hA')]
  rw [u.alpha_beta.2,hN,←u.x_add_y] at hj'
  rw [hS,H]
  apply lt_of_mul_lt_mul_left _ (mul_pos u.N_pos (sq_pos_of_pos u.span_pos)).le
  linarith only [mul_lt_mul_of_pos_left hj' u.t_pos]

theorem square_bound {x y c d H J : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy' : y < 1) (hH : 0 < H) (hd : 0 < d) (hJ : 5*d < J) (hc : c < d)
    (hb : c*x*(1+x) < H*(x+y)^2) :
    0 < H*(x-y)^2 + J*y*(1+x-y) - c*(x+y)*(1+x-y) := by
  let D := 1+x-y
  have hD : 0 < D := by unfold D; linarith
  have hxy : 0 < x+y := add_pos hx hy
  change 0 < H*(x-y)^2 + J*y*D - c*(x+y)*D
  by_cases hu : H*x ≤ d*D
  · have he : c*(x+y)*D < H*(x+y)^2+d*y*D := by
      unfold D
      linarith only [hb,mul_lt_mul_of_pos_right hc (mul_pos hy (sub_pos.mpr hy')),
        mul_pos (mul_pos hd hx) hy]
    linarith only [he,mul_lt_mul_of_pos_right hJ (mul_pos hy hD),mul_le_mul_of_nonneg_right hu hy.le]
  · have hu' := sub_pos.mpr (lt_of_not_ge hu)
    have hJ' : 0 < J-3*d := by linarith
    apply pos_of_mul_pos_right _ hH.le
    linarith only [sq_nonneg (H*x-d*D-H*y),mul_pos (mul_pos hd hD) hu',
      mul_pos (mul_pos hJ' hH) (mul_pos hy hD),
      mul_lt_mul_of_pos_right hc (mul_pos hH (mul_pos hxy hD))]

theorem pole_bound : (u.a-u.b)*(1+u.x-u.y) < u.H := by
  let d := u.P/5-u.b₀
  let J := u.P*u.p.t*(1-2*u.p.q)
  have ht := u.p.t_mul u.q_den.ne'
  have he : u.H - (u.a-u.b)*(1+u.x-u.y) = u.H*(u.x-u.y)^2 +
      J*u.y*(1+u.x-u.y)-(u.S-u.b₀)*(u.x+u.y)*(1+u.x-u.y) := by
    rw [u.b_eq]
    have hh : J = u.H + u.p.t*u.w - u.b₀ := by
      unfold J H b₀ w Oblique.w P
      ring
    rw [hh]
    linear_combination (1-u.x)*(1+u.x-u.y)*u.identities.1
  by_cases hd : 0 < d
  swap
  · have hr : u.S-u.b₀ < 0 := (sub_lt_sub_right u.S_lt u.b₀).trans_le (le_of_not_gt hd)
    have hq : 0 < 1-2*u.p.q := by linarith [u.wide.2.1.2.1]
    have hJ : 0 < J := mul_pos (mul_pos u.P_pos u.t_pos) hq
    have hD : 0 < 1+u.x-u.y := by linarith [u.x_pos,u.y_lt_one]
    linarith only [he,mul_nonneg u.H_pos.le (sq_nonneg (u.x-u.y)),
      mul_pos (mul_pos hJ u.y_pos) hD,mul_neg_of_neg_of_pos hr (mul_pos (add_pos u.x_pos u.y_pos) hD)]
  have hJ : 5*d < J := by
    unfold J d b₀
    have hh := congrArg (fun t => u.P*t) ht
    linarith only [hh,mul_pos (mul_pos u.P_pos u.t_pos) u.q_pos]
  have hb := square_bound u.x_pos u.y_pos u.y_lt_one u.H_pos hd hJ
    (sub_lt_sub_right u.S_lt u.b₀) u.strict_bound
  exact sub_pos.mp (he.symm ▸ hb)

variable (u : Upper)

/-- The quantitative bounds on the reflected root ratio. -/
theorem reflected_bounds (hg : Paired.gap u.p) (hr : u.r = minus u.p)
    (hC : crit u.p < u.p.C) (ht : 1-2*u.p.q ≤ aMinus u.p*u.p.q) :
    u.P/8 < u.b ∧ u.b < u.a := by
  have he : aMinus u.p = u.a := by simp [a,aMinus,hr]
  obtain ⟨hq,ha,ha'⟩ := reflected_range u.p u.ha.2.1 hC ht
  rw [he] at ha ha'
  have hw : u.w < 0 := by
    rw [w,a,w_eq u.p u.hc,hr]
    exact div_neg_of_neg_of_pos (by norm_num) (cMinus_pos _ u.ha.2.1)
  have hq' := u.ha.2.1.2.1
  have hP : 1 < u.P := by unfold P; linarith
  have hW : -2*u.p.q < u.w := by
    unfold w Oblique.w
    linarith only [mul_pos (show 0 < 1-2*u.p.q by linarith) (sub_pos.mpr ha)]
  have hpd := u.ha.2.2.2.2.1
  unfold Params.pStar Params.k at hpd
  have hd' : Paired.d u.p < 21/20 := by unfold Paired.d Params.k; linarith
  have hD : Paired.D u.p < 5/24 := by
    unfold Paired.D
    have hd := (show Odd 3 by decide).strictMono_pow hd'
    linarith only [hd]
  have hp' : u.P*Paired.D u.p*3 < u.a+u.p.q := by
    have hh := mul_lt_mul_of_pos_left hD u.P_pos
    unfold P at hh ⊢
    linarith only [hh,hq,ha']
  have hx := u.x_pos
  have hy := u.y_pos
  have hA := u.ha.1
  have hprod := mul_pos u.P_pos (Paired.D_bounds u.p u.ha).1
  have h₂ : 3*(u.x+u.y)^2 < u.x*(1+u.x) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hprod hA).le
    linarith only [u.gap_bound hg,mul_pos hprod (mul_pos hy (sub_pos.mpr u.y_lt_one)),
      mul_lt_mul_of_pos_right hp' (mul_pos (sq_pos_of_pos (add_pos hx hy)) hA)]
  have hx' : u.x < 1/2 := by
    by_contra! hh
    nlinarith only [h₂, mul_pos hx hy, sq_nonneg u.y, mul_nonneg hx.le (sub_nonneg.mpr hh)]
  have hy' : u.y < 1/10 := by
    by_contra! hh
    nlinarith only [h₂,sq_nonneg (u.x-1/10),
      mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*u.x+u.y+1/10 by linarith)]
  have htp := u.t_pos
  have hte := u.p.t_mul u.q_den.ne'
  have ht₁ : 1/6 < u.p.t*u.p.q := by linarith only [hte,mul_lt_mul_of_pos_left hq htp]
  have ht₂ : u.p.t*u.p.q < 1/4 := by linarith only [hte,mul_lt_mul_of_pos_left hq' htp,htp]
  have hw' : -(u.p.q*u.P)/5 < u.w*(u.y-u.x) := by
    linarith only [mul_neg_of_neg_of_pos hw hx,mul_lt_mul_of_pos_right hW hy,
      mul_lt_mul_of_pos_left hy' u.q_pos, mul_lt_mul_of_pos_left hP u.q_pos]
  constructor
  · have hh := u.b_lower (u.y_lt hg)
    unfold b₀ at hh
    linarith only [hh,mul_lt_mul_of_pos_left hw' htp,mul_lt_mul_of_pos_right ht₁ u.P_pos,hP]
  have hS : 0 < u.S := div_pos (mul_pos u.P_pos htp) (by linarith)
  have hb := mul_lt_mul_of_pos_right ht₂ u.P_pos
  have hba : u.b₀ < u.a/2 := by unfold b₀ P at *; linarith only [hb]
  linarith only [u.b_eq,hba,mul_pos hS (add_pos hx hy),
    mul_neg_of_neg_of_pos hw (mul_pos htp hy), mul_lt_mul_of_pos_left hx' (zero_lt_one.trans ha)]

theorem b_pos_of_used (hg : Paired.gap u.p) (hu : used u.p u.r) (hC : crit u.p < u.p.C) :
    0 < u.b := by
  rcases hu with hr | ⟨hr,_,hh⟩
  · have h := u.b₀_lt_b hr hC hg
    have he : Oblique.b₀ u.p = u.b₀ := by simp [b₀, Oblique.b₀, P, Oblique.P, a, Oblique.a, hr]
    rw [he] at h
    exact (mul_pos (mul_pos u.t_pos u.q_pos) u.P_pos).trans h
  exact (div_pos u.P_pos (by norm_num)).trans (u.reflected_bounds hg hr hC hh).1

end FourCycles.Oblique.Upper
