module

public import FourCycles.HighSink
public import FourCycles.NodeTest

@[expose] public section

/-!
# Positive oblique index (§§10.5 and 12.2)

Here the ordinate increases along the original divergence line.
We keep the smaller positive zero at one, so the root ratio b
is the j of §12.2. The physical normalization reverses time.
-/

noncomputable section
open Set
namespace FourCycles.Oblique

structure Lower where
  p : Params
  r : ℝ
  v : ℝ
  l : ℝ
  ha : chartRange p (1/2)
  hr : p.k*r^2-r = p.C
  hc : 0 < c p r
  hQ : 3/2 < Q p r
  hB : 0 < mixed p r
  hv : -1 < v
  hvA : v < p.A
  hl : p.A < l
  fac : ∀ z : Plane, dampingNumerator p r z = mixed p r *
    ((chart p r z).2 - ordinate p r v) * ((chart p r z).2 - ordinate p r l)

theorem lower_of_data_wide {p : Params} (h : chartRange p (1/2)) {r : ℝ}
    (hr : p.k*r^2-r = p.C) (hc : 0 < c p r) (hQ : 3/2 < Q p r) (hB : 0 < mixed p r) :
    ∃ u : Lower, u.p = p ∧ u.r = r := by
  have hσ : σ p r = 1 := ite_eq_right hc.not_gt
  have hq : 0 < (1+2*Q p r)*σ p r*mixed p r := by rw [hσ]; positivity
  obtain ⟨v,l,hv,hv',hl,hf⟩ := damping_roots_of_signs p r h.1 h.2.1.1 h.2.2.1
    (h.2.1.2.2.2.trans h.2.2.2.1) hr hc.ne' hq
  exact ⟨⟨p,r,v,l,h,hr,hc,hQ,hB,hv,hv',hl,hf⟩,rfl,rfl⟩

theorem lower_of_data {p : Params} (h : chartRange p (1/2)) {r : ℝ}
    (hr : p.k*r^2-r = p.C) (hc : 0 < c p r) (hQ : 2 < Q p r) (hB : 0 < mixed p r) :
    ∃ u : Lower, u.p = p ∧ u.r = r :=
  lower_of_data_wide h hr hc (by linarith) hB

theorem high_lower_exists {p : Params} (hp : p.indefinite) (ha : chartRange p (1/2))
    (hC : p.C < crit p) : ∃ u : Lower, u.p = p ∧ u.r = plus p := by
  obtain ⟨hr,hr'⟩ := large_root hp
  have hc := (large_root_sign hp ha.2.1.2.1).2 hC
  have hσ : σ p (plus p) = 1 := ite_eq_right hc.not_gt
  have hmq : 1 < p.q*Q p (plus p) := by
    rw [Q,←mul_div_assoc,one_lt_div hc]
    unfold Params.k at hr'
    unfold c
    linarith only [hr']
  have hQ : 2 < Q p (plus p) := by
    apply lt_of_mul_lt_mul_left _ hp.2.2.1.le
    linarith only [hmq,ha.2.1.2.1]
  have hB : 0 < mixed p (plus p) := by
    unfold mixed
    rw [hσ]
    linarith only [hmq,ha.2.1.2.1]
  exact lower_of_data ha hr hc hQ hB

theorem lower_exists {p : Params} (ha : p.admissible) (hC : p.C < crit p) :
    ∃ u : Lower, u.p = p ∧ u.r = plus p := by
  have hc := (cPlus_sign _ ha.2.1).1.mpr hC
  have ht := lower_exponent _ ha.2.1 hC
  have hq : 2 < Q p (plus p) := by unfold lowerH at ht; linarith
  have hh := plus_criterion _ ha.2.1
  have hσ : σ p (plus p) = 1 := ite_eq_right hc.not_gt
  have hB : 0 < mixed p (plus p) := by
    unfold mixed Q
    rw [hσ,one_mul,←mul_div_assoc]
    linarith only [(lt_div_iff₀ hc).mpr hh]
  exact lower_of_data (chartRange.wide (cut := 1/3) ha (by norm_num))
    (roots _ ha.2.1).2.2.1 hc hq hB

namespace Lower
variable (u : Lower)

def a := Q u.p u.r
def w := 1+(1-2*u.p.q)*u.a
def P := 2*u.a+1
def B := 2*u.p.q*u.a-1-u.p.q
def span := u.l-u.v
def x := (1+u.v)/u.span
def y := (u.p.A-u.v)/u.span
def small := ordinate u.p u.r u.v
def big := ordinate u.p u.r u.l
def b := u.small/(u.big-u.small)
def b₀ := u.p.t*u.p.q*u.P-1
def H := u.p.t*(u.a-u.p.q)
def S := u.P*u.p.t/(1+u.p.A)
def N := u.p.t^2*u.P*u.B*c u.p u.r^2

theorem a_gt : 3/2 < u.a := u.hQ
theorem P_pos : 0 < u.P := by unfold P; linarith [u.a_gt]
theorem q_pos : 0 < u.p.q := u.ha.2.1.1
theorem q_den : 0 < 1+2*u.p.q := by linarith [u.q_pos]
theorem t_pos : 0 < u.p.t := inv_pos.mpr u.q_den
theorem sigma_eq : σ u.p u.r = 1 := ite_eq_right u.hc.not_gt
theorem mixed_eq : mixed u.p u.r = u.B := by unfold mixed; rw [u.sigma_eq,one_mul]; rfl
theorem B_pos : 0 < u.B := u.mixed_eq ▸ u.hB
theorem N_pos : 0 < u.N := mul_pos (mul_pos (mul_pos (sq_pos_of_pos u.t_pos) u.P_pos)
  u.B_pos) (sq_pos_of_pos u.hc)
theorem span_pos : 0 < u.span := sub_pos.mpr (u.hvA.trans u.hl)
theorem x_pos : 0 < u.x := div_pos (by linarith [u.hv]) u.span_pos
theorem y_pos : 0 < u.y := div_pos (sub_pos.mpr u.hvA) u.span_pos
theorem y_lt_one : u.y < 1 := (div_lt_one u.span_pos).mpr (by unfold span; linarith [u.hl])

theorem H_pos : 0 < u.H := mul_pos u.t_pos (by linarith [u.a_gt,u.ha.2.1.2.1])
theorem w_c : u.w*c u.p u.r = 1 := by
  have hc := u.hc
  unfold w a Q
  field_simp
  unfold c
  ring

theorem w_pos : 0 < u.w := pos_of_mul_pos_left (u.w_c.symm ▸ zero_lt_one) u.hc.le

theorem diff (v l : ℝ) :
    ordinate u.p u.r v - ordinate u.p u.r l = u.p.t*c u.p u.r*u.P*(v-l) := by
  rw [ordinate_sub u.p u.r u.q_den.ne' u.hc.ne',abs_of_pos u.hc]
  unfold P a
  ring

theorem diff_pos : 0 < u.big-u.small := by
  rw [big,small,u.diff]
  exact mul_pos (mul_pos (mul_pos u.t_pos u.hc) u.P_pos) u.span_pos

theorem x_add_y : (u.x + u.y) * u.span = 1 + u.p.A := by
  have := u.span_pos
  unfold x y
  field_simp
  ring


theorem identities : u.H+u.b₀ = u.a-1 ∧ u.a+u.p.t*u.w = u.P*u.p.t ∧
    1+2*u.b₀ = u.a-u.p.t*u.w ∧ u.p.t*u.B = u.b₀ := by
  have ht := u.p.t_mul u.q_den.ne'
  unfold H b₀ B w P
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination u.a*ht
  · linear_combination -u.a*ht
  · linear_combination (u.a+1)*ht
  · linear_combination -ht

theorem S_lt : u.S < u.P / 5 := by
  have hq := u.q_den
  have hA : 0 < 1 + u.p.A := by linarith [u.ha.1]
  have hp := u.ha.2.2.2.2.1
  unfold Params.pStar Params.k Params.p at hp
  rw [lt_div_iff₀ hA] at hp
  have he : 5 < (1 + u.p.A) * (1 + 2 * u.p.q) := by linarith only [hp]
  unfold S Params.t
  rw [← div_eq_mul_inv, div_div, mul_comm (1 + 2 * u.p.q)]
  exact div_lt_div_of_pos_left u.P_pos (by norm_num) he


theorem eval_old {z : ℝ} (hz : z = -1 ∨ z = u.p.A) :
    u.p.R z = u.N*(u.v-z)*(u.l-z) := by
  have h := u.fac (zeroTraceLine u.p z)
  rw [old_zeros _ _ u.ha.1 u.q_den.ne' hz,u.mixed_eq,u.sigma_eq] at h
  change _ = u.B * (ordinate u.p u.r z - ordinate u.p u.r u.v) *
    (ordinate u.p u.r z - ordinate u.p u.r u.l) at h
  rw [u.diff z u.v,u.diff z u.l,show 1+2*Q u.p u.r=u.P by unfold P a; ring] at h
  apply mul_left_cancel₀ u.P_pos.ne'
  unfold N
  linear_combination h

theorem alpha_beta :
    (1 + u.p.A) * u.p.α = u.N * u.span ^ 2 * u.y * (1 - u.y) ∧
    (1 + u.p.A) * u.p.β = u.N * u.span ^ 2 * u.x * (1 + u.x) := by
  have := u.span_pos
  have := u.ha.1
  rw [Params.α, Params.β, u.eval_old (.inl rfl), u.eval_old (.inr rfl)]
  unfold x y
  constructor <;> field_simp <;> unfold span <;> ring

theorem theta : u.p.k * u.p.θ = (u.a - u.p.q) * u.p.t ^ 2 * u.B * c u.p u.r ^ 2 := by
  have hk : 0 < u.p.k := by unfold Params.k; linarith [u.ha.2.1.2.1]
  have hq := u.q_den
  have hc := u.hc
  unfold Params.θ Params.t B a Q
  rw [← u.hr]
  field_simp [hq.ne', mul_comm u.p.q 2]
  unfold c Params.k
  ring

private theorem root_sum :
    mixed u.p u.r * (ordinate u.p u.r u.l + ordinate u.p u.r u.v) + offset u.p u.r = 0 := by
  have he (y : ℝ) := u.fac (unchart u.p u.r (0, y))
  simp only [damping_eq u.p u.r u.hr u.hc.ne', chart_unchart u.p u.r u.hc.ne'] at he
  linear_combination he 1 - he 0


private theorem ordinate_eq (z : ℝ) :
    ordinate u.p u.r z = u.P*u.p.t*c u.p u.r*z + u.p.t*(1-u.p.A)+f u.p u.r := by
  have he := u.diff z 0
  unfold ordinate chart zeroTraceLine at he ⊢
  rw [u.sigma_eq] at he ⊢
  linear_combination he

private theorem shift : u.p.t*(1-u.p.A)+f u.p u.r =
    -u.P*u.p.t^2*(1-u.p.A)+u.p.t*u.B*u.P*u.p.t*c u.p u.r*(u.l+u.v) := by
  have ht := u.p.t_mul u.q_den.ne'
  have he := u.root_sum
  rw [u.ordinate_eq,u.ordinate_eq,offset,u.mixed_eq,u.sigma_eq,
    show 1+2*Q u.p u.r = u.P by unfold P a; ring] at he
  have h₁ : u.P*u.p.q-u.B=1+2*u.p.q := by unfold P B; ring
  have h₂ : 1-u.P+u.p.t*(u.B+u.P*u.p.q) = -u.P*u.p.t := by
    unfold P B
    linear_combination 2*u.a*ht
  linear_combination -u.p.t*he - (u.p.t*(1-u.p.A)+f u.p u.r)*ht -
    u.p.t*(u.p.t*(1-u.p.A)+f u.p u.r)*h₁ + u.p.t*(1-u.p.A)*h₂

theorem b_eq : u.b = u.b₀+(u.a-u.S)*u.x+(u.p.t*u.w-u.S)*u.y := by
  have he : u.b*u.span = u.b₀*u.l+(1+u.b₀)*u.v-u.p.t*u.w*(1-u.p.A) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero u.t_pos.ne' u.hc.ne') u.P_pos.ne')
    have hf : u.b*(u.big-u.small)=u.small := div_mul_cancel₀ _ u.diff_pos.ne'
    rw [big,small,u.diff,u.ordinate_eq] at hf
    unfold span
    linear_combination hf + u.shift +
      u.p.t*u.P*c u.p u.r*(u.l+u.v)*u.identities.2.2.2 +
      u.P*u.p.t^2*(1-u.p.A)*u.w_c
  have hA : 0 < 1 + u.p.A := by linarith [u.ha.1]
  have hS : u.S * (1 + u.p.A) = u.P * u.p.t := div_mul_cancel₀ _ hA.ne'
  have hx : u.x * u.span = 1 + u.v := div_mul_cancel₀ _ u.span_pos.ne'
  have hy : u.y * u.span = u.p.A - u.v := div_mul_cancel₀ _ u.span_pos.ne'
  apply mul_right_cancel₀ u.span_pos.ne'
  unfold span at he hx hy ⊢
  linear_combination he + hS - (u.a - u.S) * hx - (u.p.t * u.w - u.S) * hy -
    u.identities.2.1 + u.v * u.identities.2.2.1

/-- Uniform estimate used in the positive chart. -/
theorem b_lower (hy : u.y < u.p.A * u.x) : u.b₀ + u.p.t * u.w * (u.y - u.x) < u.b := by
  have hA : 0 < 1 + u.p.A := by linarith [u.ha.1]
  have hS : 0 < u.S := div_pos (mul_pos u.P_pos u.t_pos) hA
  have he : u.S * (1 + u.p.A) = u.a + u.p.t * u.w := by
    rw [u.identities.2.1]
    exact div_mul_cancel₀ _ hA.ne'
  have hf : u.b - (u.b₀ + u.p.t * u.w * (u.y - u.x)) = u.S * (u.p.A * u.x - u.y) := by
    rw [u.b_eq]
    linear_combination -u.x * he
  rw [← sub_pos, hf]
  exact mul_pos hS (sub_pos.mpr hy)

theorem b_gt (hw : 0 < u.w) (hy : u.y < u.p.A * u.x) : u.b₀ < u.b := by
  by_cases h : u.x ≤ u.y
  · have := mul_nonneg (mul_pos u.t_pos hw).le (sub_nonneg.mpr h)
    linarith only [this, u.b_lower hy]
  have hS : u.S < u.a := by
    have := u.S_lt
    unfold P at this
    linarith [u.a_gt]
  have hS' : 2 * u.S < u.a + u.p.t * u.w := by
    rw [u.identities.2.1, S, ← mul_div_assoc, div_lt_iff₀ (by linarith [u.ha.1])]
    have hh := mul_lt_mul_of_pos_left (show 2 < 1 + u.p.A by linarith [u.ha.A_gt])
      (mul_pos u.P_pos u.t_pos)
    linarith only [hh]
  rw [u.b_eq]
  linarith only [mul_pos (sub_pos.mpr hS) (sub_pos.mpr (lt_of_not_ge h)),
    mul_pos (sub_pos.mpr hS') u.y_pos]


theorem gap_bound (hg : Paired.gap u.p) :
    (u.a - u.p.q) * (u.x + u.y) ^ 2 * u.p.A <
      u.P * Paired.D u.p * (u.p.A * u.x * (1 + u.x) - u.y * (1 - u.y)) := by
  obtain ⟨l, r, hl, hlp, hpr, hr, h⟩ := hg
  let f := Paired.mean u.p u.p.f l r
  let g := Paired.mean u.p (Paired.gm u.p) l r
  obtain ⟨hg₀, hfg, hf⟩ := Paired.mean_bounds_wide u.p u.ha hl hlp hpr hr
  have hk := (Paired.ranges_wide u.p u.ha).1
  have hA := u.ha.1
  have hA' : 0 < 1 + u.p.A := by linarith
  have ht := u.ha.2.1.2.2.2
  have hα := u.ha.2.2.1
  have hβ := ht.trans u.ha.2.2.2.1
  have h0 : 0 < f := by
    apply pos_of_mul_pos_right _ hβ.le
    exact (add_pos ht (mul_pos (div_pos hα hA) hg₀)).trans_le h
  have h1 : u.p.A * u.p.θ < (u.p.A * u.p.β - u.p.α) * f := by
    change u.p.θ + u.p.α / u.p.A * g ≤ u.p.β * f at h
    field_simp at h
    change f < g at hfg
    linarith only [h, mul_lt_mul_of_pos_left hfg hα]
  have h2 := pos_of_mul_pos_left ((mul_pos hA ht).trans h1) h0.le
  have h3 : (1 + u.p.A) * u.p.k * f < Paired.D u.p := by
    change u.p.k * f < (1 - u.p.p) * Paired.D u.p at hf
    unfold Params.p at hf
    field_simp at hf
    linarith only [hf]
  have h4 : u.p.k * u.p.θ * (1 + u.p.A) * u.p.A <
      (u.p.A * u.p.β - u.p.α) * Paired.D u.p := by
    linarith only [mul_lt_mul_of_pos_left h1 (mul_pos hA' hk), mul_lt_mul_of_pos_left h3 h2]
  have he : u.P * (u.p.k * u.p.θ) = (u.a - u.p.q) * u.N := by
    rw [u.theta]
    unfold N
    ring
  obtain ⟨heα, heβ⟩ := u.alpha_beta
  have h5 : (u.P * (u.p.k * u.p.θ)) * (1 + u.p.A) ^ 2 * u.p.A <
      u.P * Paired.D u.p * (u.p.A * ((1 + u.p.A) * u.p.β) - (1 + u.p.A) * u.p.α) := by
    linarith only [mul_lt_mul_of_pos_left h4 (mul_pos u.P_pos hA')]
  rw [he, heα, heβ, ← u.x_add_y] at h5
  apply lt_of_mul_lt_mul_left _ (mul_pos u.N_pos (sq_pos_of_pos u.span_pos)).le
  linarith only [h5]


theorem y_lt (hg : Paired.gap u.p) : u.y < u.p.A * u.x := by
  have ha := u.a_gt
  have hq := u.q_pos
  have hA := u.ha.1
  have hxy := add_pos u.x_pos u.y_pos
  have hd := Paired.D_bounds_wide u.p u.ha
  have hP := u.P_pos
  have hc : u.P * Paired.D u.p < u.a - u.p.q := by
    have hstar := u.ha.2.2.2.2.1
    unfold Params.pStar at hstar
    have hk := (Paired.ranges_wide u.p u.ha).2.1
    by_cases hsmall : u.a ≤ 2
    · have hi := u.B_pos
      unfold B at hi
      have hq' : 1/3 < u.p.q := by
        linarith only [hi,mul_le_mul_of_nonneg_left hsmall u.q_pos.le]
      have hq₀ := u.ha.2.1.2.1
      have ht : Paired.d u.p < 1 := by
        unfold Paired.d Params.k
        unfold Params.k at hstar
        linarith only [hstar,hq']
      have hD : Paired.D u.p < 1/6 := by
        unfold Paired.D
        linarith only [(show Odd 3 by decide).strictMono_pow ht]
      have h := mul_lt_mul_of_pos_left hD hP
      unfold P at h ⊢
      linarith only [h,ha,hq₀]
    have ha := lt_of_not_ge hsmall
    have ht : Paired.d u.p < 6/5 := by unfold Paired.d; linarith only [hstar,hk]
    have hD : Paired.D u.p < 3/10 := by
      unfold Paired.D
      linarith only [(show Odd 3 by decide).strictMono_pow ht]
    have h := mul_lt_mul_of_pos_left hD hP
    unfold P at h ⊢
    linarith only [h,ha,u.ha.2.1.2.1]
  have he : (u.x + u.y) ^ 2 * u.p.A < u.p.A * u.x * (1 + u.x) - u.y * (1 - u.y) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hP hd.1).le
    linarith only [mul_lt_mul_of_pos_right hc (mul_pos (sq_pos_of_pos hxy) hA), u.gap_bound hg]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr u.y_lt_one).le
  linarith only [he, mul_pos (mul_pos hA u.y_pos) hxy]


theorem b_pos (hg : Paired.gap u.p) : 0 < u.b :=
  (u.identities.2.2.2 ▸ mul_pos u.t_pos u.B_pos).trans (u.b_gt u.w_pos (u.y_lt hg))

theorem b_large (hg : Paired.gap u.p) (hq : 1/3 ≤ u.p.q) : 2*(u.a-2)/5 < u.b := by
  have h₀ : 1/5 ≤ u.p.t*u.p.q := by
    linarith only [mul_le_mul_of_nonneg_left hq u.t_pos.le,u.p.t_mul u.q_den.ne']
  have hh := mul_le_mul_of_nonneg_right h₀ u.P_pos.le
  have ht := u.b_gt u.w_pos (u.y_lt hg)
  unfold b₀ P at ht
  unfold P at hh
  linarith only [ht,hh]

end Lower
end FourCycles.Oblique
