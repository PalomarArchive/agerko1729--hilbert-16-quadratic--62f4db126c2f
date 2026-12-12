module

public import FourCycles.StableNodeMean

@[expose] public section

/-! # The two slope tests on the part of a node chart above the wall -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable.Node
open Saddle
variable {p : Params} {x y : ℝ}

def simple (p : Params) (x : ℝ) := (x+a p)/(x-p.A)
def triple (p : Params) (x : ℝ) := (x-a p*p.A)*(1+x)^2/(x-p.A)^3
def block (p : Params) (x : ℝ) :=
  p.θ*a p*(x+η p)+extra p*simple p x+(-p.α)*triple p x

theorem slope_eq (w : Domain p) (hx : 0 < x) (hn : x ≠ p.A) :
    slope p x = p.γ+p.q*zeta x*block p x := by
  rw [CommonSource.slope_eq _ hx hn]
  unfold CommonSource.U CommonSource.G CommonSource.r CommonSource.b zeta block simple triple extra
  have hk : p.k = -p.q*a p := by linarith only [w.aq]
  have hq := w.q
  have ha := w.apos
  have hA := w.A
  rw [hk]
  unfold η
  field_simp
  ring

def quad (p : Params) (x : ℝ) := x^2+a p*(1-p.A)*x+p.A*(1-2*a p)

theorem quad_pos (w : Domain p) (hx : p.A*η p ≤ x) : 0 < quad p x := by
  have ha := w.apos
  have hA := w.A
  have hg := w.alt
  have hy : 0 < p.A*η p := mul_pos hA w.eta.1
  by_cases h : a p*(p.A-1) ≤ 2*p.A*η p
  · have h₀ : quad p (p.A*η p) = p.A^2*(p.A+1)*(1-a p)^3/(p.A+a p)^2 := by
      unfold quad η
      field_simp
      ring
    have hp : 0 < quad p (p.A*η p) := by rw [h₀];positivity
    have hu : 0 ≤ x + p.A*η p - a p*(p.A-1) := by linarith only [hx,h]
    unfold quad at hp ⊢
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hx) hu]
  have h₁ : 0 < p.A-1 := pos_of_mul_pos_right (by linarith only [h,hy]) ha.le
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) (add_pos hA ha)
  have hv := congrArg (2*p.A*·) w.eta_eq
  have h₂ : a p*p.A < 2*(1-2*a p) := by
    apply lt_of_mul_lt_mul_left _ hA.le
    linarith only [ht,hv,sq_pos_of_pos ha,mul_pos (mul_pos hA ha) (sub_pos.mpr hg)]
  have h₃ : 0 < 1-2*a p := by linarith only [mul_pos ha hA,h₂]
  have h₄ : (a p*(p.A-1))^2 < 4*p.A*(1-2*a p) := by
    have hlt : a p*(p.A-1) < a p*p.A := by linarith
    have hs := mul_lt_mul_of_pos_right (hlt.trans h₂) (mul_pos ha h₁)
    have hd := mul_lt_mul_of_pos_right hg hA
    linarith only [hs,mul_lt_mul_of_pos_right (hlt.trans hd) h₃,mul_pos hA h₃]
  unfold quad
  linarith only [h₄,sq_nonneg (2*x-a p*(p.A-1))]

theorem low (w : Domain p) (he : -p.α < p.A*extra p) (hx : p.A*η p < x)
    (hy : x < p.A) : slope p x < p.γ := by
  have h₁ := w.eta.1
  have ha := w.apos
  have hA := w.A
  have hq := w.q
  have hθ := w.theta
  have he' := neg_pos.mpr w.source
  have hd := pos_of_mul_pos_right (he'.trans he) hA.le
  have hu := (mul_pos hA h₁).trans hx
  rw [slope_eq w hu hy.ne]
  apply add_lt_of_neg_right
  refine mul_neg_of_pos_of_neg (by unfold zeta;positivity) ?_
  have hfac : simple p x + p.A*triple p x =
      x*(1+p.A)*quad p x/(x-p.A)^3 := by
    unfold simple triple quad
    have := hy.ne
    field_simp
    ring
  have hneg : (x-p.A)^3 < 0 := (by norm_num : Odd 3).pow_neg (sub_neg.mpr hy)
  have hv : simple p x + p.A*triple p x < 0 := by
    rw [hfac]
    exact div_neg_of_pos_of_neg (mul_pos (by positivity) (quad_pos w hx.le)) hneg
  have hs : simple p x < 0 := div_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hy)
  have hk := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hθ ha) (add_pos hu h₁)
  unfold block
  rcases le_total (triple p x) 0 with hv' | hv'
  · linarith only [hk,mul_neg_of_pos_of_neg hd hs,mul_nonpos_of_nonneg_of_nonpos he'.le hv']
  linarith only [hk,mul_neg_of_pos_of_neg hd hv,mul_le_mul_of_nonneg_right he.le hv']

def rate (p : Params) (x : ℝ) :=
  (1+x)*(p.A*(a p*(2*p.A+3)-1)-(2+(3-a p)*p.A)*x)/(x-p.A)^4

private theorem triple_deriv (h : x ≠ p.A) : HasDerivAt (triple p) (rate p x) x := by
  have hi := hasDerivAt_id' x
  have hn := sub_ne_zero.mpr h
  refine (((hi.sub_const (a p*p.A)).mul ((hi.const_add 1).pow 2)).div
    ((hi.sub_const p.A).pow 3) (pow_ne_zero _ hn)).congr_deriv ?_
  dsimp [rate]
  field_simp
  ring

private theorem simple_deriv (h : x ≠ p.A) :
    HasDerivAt (simple p) (-(p.A+a p)/(x-p.A)^2) x := by
  have hi := hasDerivAt_id' x
  refine ((hi.add_const (a p)).div (hi.sub_const p.A) (sub_ne_zero.mpr h)).congr_deriv ?_
  ring

theorem both_fall (w : Domain p) (h : p.A*ξ p < x) (hxy : x < y) (hside : y < p.A ∨ p.A < x) :
    simple p y < simple p x ∧ triple p y < triple p x := by
  have hn (u : ℝ) (hu : u ∈ Icc x y) : u ≠ p.A :=
    hside.elim (fun he => (hu.2.trans_lt he).ne) (fun he => (he.trans_le hu.1).ne')
  have anti {f d : ℝ → ℝ} (hd : ∀ u ∈ Icc x y, HasDerivAt f (d u) u)
      (hs : ∀ u ∈ Icc x y, d u < 0) : f y < f x := by
    have hc : StrictAntiOn f (Icc x y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      exact fun u hu => (hd u (interior_subset hu)).deriv.trans_lt (hs u (interior_subset hu))
    exact hc (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  constructor
  · apply anti (fun u hu => simple_deriv (hn u hu))
    exact fun u hu => div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos w.A w.apos))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hn u hu)))
  apply anti (fun u hu => triple_deriv (hn u hu))
  intro u hu
  have hv := h.trans_le hu.1
  have hp := (mul_pos w.A w.xi.1).trans hv
  have hh : p.A*(a p*(2*p.A+3)-1) < (2+(3-a p)*p.A)*u := by
    unfold ξ at hv
    rw [←mul_div_assoc,div_lt_iff₀ w.xi_den,mul_comm u] at hv
    exact hv
  have h' := sub_ne_zero.mpr (hn u hu)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hh)) (by positivity)

end FourCycles.One.Stable.Node
end
