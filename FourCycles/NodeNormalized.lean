module

public import FourCycles.NodeChart

@[expose] public section

/-! # The lower chart normalization and its two residues (§§10.5 and 12) -/

noncomputable section
open Set
namespace FourCycles.Oblique.Lower

variable (u : Lower)

theorem strict_bound :
    (u.S-(1+u.b₀))*u.x*(1+u.x) < u.H*(u.x+u.y)^2 := by
  have hA := u.ha.1
  have hA' : 0 < 1+u.p.A := by linarith
  have hq := u.q_pos
  have hk := (Paired.ranges_wide u.p u.ha).1
  have hβ := u.ha.2.1.2.2.2.trans u.ha.2.2.2.1
  have hh := u.ha.2.2.2.2.2
  unfold Params.f at hh
  have he : (1-u.p.p)*(1+u.p.A) = 1 := by unfold Params.p; field_simp; ring
  have hS : u.S-(1+u.b₀) = u.p.t*u.P*(u.p.k-u.p.p) := by
    unfold S b₀ Params.k Params.p
    field_simp
    ring
  rw [div_lt_div_iff₀ hk hβ] at hh
  have hj : (u.p.k-u.p.p)*u.p.β < u.p.k*u.p.θ*(1+u.p.A) := by
    calc
      _ = (1-u.p.p)*(u.p.k-u.p.p)*u.p.β*(1+u.p.A) := by
        linear_combination -(u.p.k-u.p.p)*u.p.β*he
      _ < _ := by linarith only [mul_lt_mul_of_pos_right hh hA']
  have hN : u.P*(u.p.k*u.p.θ) = (u.a-u.p.q)*u.N := by rw [u.theta]; unfold N; ring
  have hj' : u.P*(u.p.k-u.p.p)*((1+u.p.A)*u.p.β) <
      u.P*(u.p.k*u.p.θ)*(1+u.p.A)^2 := by
    linarith only [mul_lt_mul_of_pos_left hj (mul_pos u.P_pos hA')]
  rw [u.alpha_beta.2,hN,←u.x_add_y] at hj'
  rw [hS,H]
  apply lt_of_mul_lt_mul_left _ (mul_pos u.N_pos (sq_pos_of_pos u.span_pos)).le
  linarith only [mul_lt_mul_of_pos_left hj' u.t_pos]


theorem pole_bound : (u.a-1-u.b)*(1+u.x-u.y) < u.H := by
  let d := u.P/5-(1+u.b₀)
  let J := u.P*u.p.t*(1-2*u.p.q)
  have ht := u.p.t_mul u.q_den.ne'
  have he : u.H - (u.a-1-u.b)*(1+u.x-u.y) = u.H*(u.x-u.y)^2 +
      J*u.y*(1+u.x-u.y)-(u.S-(1+u.b₀))*(u.x+u.y)*(1+u.x-u.y) := by
    rw [u.b_eq]
    have hh : J = u.H + u.p.t*u.w - (1+u.b₀) := by
      unfold J H b₀ w P
      ring
    rw [hh]
    linear_combination (1-u.x)*(1+u.x-u.y)*u.identities.1
  by_cases hd : 0 < d
  swap
  · have hr : u.S-(1+u.b₀) < 0 := (sub_lt_sub_right u.S_lt (1+u.b₀)).trans_le (le_of_not_gt hd)
    have hq : 0 < 1-2*u.p.q := by linarith [u.ha.2.1.2.1]
    have hJ : 0 < J := mul_pos (mul_pos u.P_pos u.t_pos) hq
    have hD : 0 < 1+u.x-u.y := by linarith [u.x_pos,u.y_lt_one]
    linarith only [he,mul_nonneg u.H_pos.le (sq_nonneg (u.x-u.y)),
      mul_pos (mul_pos hJ u.y_pos) hD,mul_neg_of_neg_of_pos hr (mul_pos (add_pos u.x_pos u.y_pos) hD)]
  have hJ : 5*d < J := by
    unfold J d b₀
    have hh := congrArg (fun t => u.P*t) ht
    linarith only [hh,mul_pos (mul_pos u.P_pos u.t_pos) u.q_pos]
  have hb := Upper.square_bound u.x_pos u.y_pos u.y_lt_one u.H_pos hd hJ
    (sub_lt_sub_right u.S_lt (1+u.b₀)) u.strict_bound
  exact sub_pos.mp (he.symm ▸ hb)


theorem small_pos (hb : 0 < u.b) : 0 < u.small :=
  (div_pos_iff_of_pos_right u.diff_pos).mp hb

theorem damping_poly (x : ℝ) :
    mixed u.p u.r * x^2 + offset u.p u.r*x - (1+2*Q u.p u.r)*G u.p u.r =
      mixed u.p u.r * (x-u.big)*(x-u.small) := by
  have he := u.fac (unchart u.p u.r (0,x))
  rw [damping_eq _ _ u.hr u.hc.ne',chart_unchart _ _ u.hc.ne'] at he
  change _ = mixed u.p u.r*(x-u.small)*(x-u.big) at he
  linarith only [he]

def roots (hb : 0 < u.b) : (raw u.p u.r).BothRoots where
  r := u.small
  s := u.big
  hr := u.small_pos hb
  hrs := sub_pos.mp u.diff_pos
  B_ne := u.hB.ne'
  sum := by
    change offset u.p u.r = -mixed u.p u.r * (u.small+u.big)
    linear_combination u.damping_poly 1 - u.damping_poly 0
  prod := by
    change (1+2*Q u.p u.r)*G u.p u.r = -mixed u.p u.r * u.small * u.big
    linear_combination -u.damping_poly 0

variable (hb : 0 < u.b)

def params : DoubleParams := (u.roots hb).params

def change : Conjugacy u.p.field (u.params hb).field :=
  (rawChange _ _ u.hr u.hc.ne').trans (u.roots hb).change

theorem change_apply (z : Plane) :
    (u.change hb).map z = (u.roots hb).change.map (chart u.p u.r z) := by
  change (u.roots hb).change.map ((rawChange _ _ u.hr u.hc.ne').map z) = _
  rw [raw_apply]

theorem change_scale : (u.change hb).scale = (-mixed u.p u.r * u.small)⁻¹ := by
  change (-mixed u.p u.r * u.small)⁻¹ * 1 = _
  rw [mul_one]

theorem change_ordinate (z : Plane) :
    ((u.change hb).map z).2 = (chart u.p u.r z).2 / u.small := by
  rw [change_apply,Perko.Chart.BothRoots.ordinate]
  rfl

theorem change_trace (z : Plane) :
    (u.params hb).field.trace ((u.change hb).map z) = (u.change hb).scale * u.p.field.trace z := by
  rw [change_apply,change_scale]
  change (u.roots hb).params.field.trace ((u.roots hb).change.map _) = _
  rw [Perko.Chart.BothRoots.trace,raw_trace _ _ u.hc.ne']
  exact div_eq_inv_mul _ _

theorem change_smooth : ContDiff ℝ 3 (u.change hb).map :=
  ((u.roots hb).matrix.linear.contDiff.add contDiff_const).comp
    ((matrix u.p u.r).linear.contDiff.add contDiff_const)


theorem q_eq : (u.params hb).q = u.a := rfl

theorem K_eq : (u.params hb).K = 1 + 1/u.b := by
  change u.big / u.small = 1 + 1 / (u.small / (u.big-u.small))
  have h := (u.small_pos hb).ne'
  field_simp
  ring

theorem regular : (u.params hb).regular := by
  rw [DoubleParams.regular, u.K_eq hb, u.q_eq hb]
  have h := one_div_pos.mpr hb
  have h' := u.a_gt
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩


theorem C_eq : (u.params hb).C = u.p.q*(u.p.q*u.a-1)/u.B^2 := by
  change u.p.q*(u.p.q*Q u.p u.r-1)/(mixed u.p u.r)^2 = _
  rw [u.mixed_eq]; rfl

theorem L_eq : (u.params hb).L = (u.a-u.p.q)*u.w / (u.P^2*u.B^2) := by
  rw [DoubleParams.L,q_eq,C_eq,show 1+2*u.a = u.P by unfold P; ring]
  have hp := u.P_pos.ne'
  have hB := u.B_pos.ne'
  field_simp
  unfold P B w
  ring

private theorem root_value {y : ℝ} (hy : y = u.v ∨ y = u.l) :
    (u.params hb).R (ordinate u.p u.r y/u.small) =
      -c u.p u.r*u.p.t*(y-u.p.A)*(1+y)/(u.B*u.small)^2 := by
  let z := zeroTraceLine u.p y
  have he : dampingNumerator u.p u.r z = 0 := by
    rw [u.fac]
    change _ * (ordinate u.p u.r y - _) * (ordinate u.p u.r y - _) = _
    rcases hy with h | h <;> simp [h]
  have hQ : Q u.p u.r ≠ -(1/2) := by linarith [u.hQ]
  have hv := velocity_at_zero u.p u.r u.q_den.ne' hQ y he
  let m := (u.roots hb).matrix.apply (chart u.p u.r z)
  have hm : m.2 = ordinate u.p u.r y/u.small := by
    dsimp [m,Perko.Chart.BothRoots.matrix,roots,Perko.Mat.apply,ordinate,z]
    ring
  have hn : m.2 ≠ 0 := by
    have h₁ := (u.small_pos hb)
    have h₂ : 0 < u.big := h₁.trans (sub_pos.mp u.diff_pos)
    rw [hm]
    rcases hy with hy | hy <;> rw [hy]
    · exact div_ne_zero h₁.ne' h₁.ne'
    · exact div_ne_zero h₂.ne' h₁.ne'
  have h : (u.params hb).field.eval m =
      (-c u.p u.r*u.p.t*(y-u.p.A)*(1+y)/(u.B*u.small)^2,0) := by
    have hh := (u.roots hb).velocity (chart u.p u.r z)
    rw [raw_velocity _ _ u.hr u.hc.ne',hv] at hh
    refine hh.trans ?_
    have hB := u.B_pos.ne'
    have hs := (u.small_pos hb).ne'
    change (-mixed u.p u.r*u.small)⁻¹ • ((u.roots hb).matrix.apply _) = _
    dsimp only [Perko.Chart.BothRoots.matrix,Perko.Mat.apply,roots,raw]
    rw [u.mixed_eq]
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · simp
  have he' := congrArg Prod.snd h
  have hy' : m.1 = -(u.params hb).chart.g/m.2 := by
    apply (eq_div_iff hn).mpr
    dsimp [DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval] at he'
    linarith only [he']
  rw [← hm,DoubleParams.R,Perko.Chart.R,←hy']
  exact congrArg Prod.fst h

theorem small_eq : u.small = u.b*u.p.t * c u.p u.r * u.P*u.span := by
  have he : u.b*(u.big-u.small) = u.small := div_mul_cancel₀ _ u.diff_pos.ne'
  change u.b*(ordinate _ _ _ - ordinate _ _ _) = _ at he
  rw [u.diff] at he
  unfold span
  linarith only [he]

private theorem scale_eq :
    c u.p u.r*u.p.t*u.span^2/(u.B*u.small)^2 / ((u.params hb).K-1) =
      (u.params hb).L / (u.b*u.H) := by
  rw [u.K_eq hb,u.L_eq hb,u.small_eq]
  have hB := u.B_pos.ne'
  have ht := u.t_pos.ne'
  have hP := u.P_pos.ne'
  have hS := u.span_pos.ne'
  have hc := u.hc
  have hq : u.a-u.p.q ≠ 0 := by linarith [u.a_gt,u.ha.2.1.2.1]
  unfold H
  simp only [add_sub_cancel_left]
  field_simp
  linear_combination -u.w_c


theorem U_eq : (u.params hb).U = (u.params hb).L/(u.b*u.H)*u.x*u.y := by
  have hr := u.root_value hb (.inl rfl)
  change (u.params hb).R (u.small/u.small) = _ at hr
  rw [div_self (u.small_pos hb).ne'] at hr
  rw [DoubleParams.U,hr,←scale_eq u hb]
  have hS := u.span_pos.ne'
  have he : (u.p.A-u.v)*(1+u.v) = u.span^2*u.x*u.y := by unfold x y; field_simp
  calc
    _ = (c u.p u.r*u.p.t/(u.B*u.small)^2 / ((u.params hb).K-1))*((u.p.A-u.v)*(1+u.v)) := by ring
    _ = _ := by rw [he]; ring

theorem V_eq : (u.params hb).V = (u.params hb).L/(u.b*u.H)*(1+u.x)*(1-u.y) := by
  have hr := u.root_value hb (.inr rfl)
  change (u.params hb).R (u.params hb).K = _ at hr
  rw [DoubleParams.V,hr,←scale_eq u hb]
  have hS := u.span_pos.ne'
  have he : (u.l-u.p.A)*(1+u.l) = u.span^2*(1+u.x)*(1-u.y) := by
    unfold x y
    field_simp
    unfold span
    ring
  calc
    _ = (c u.p u.r*u.p.t/(u.B*u.small)^2 / ((u.params hb).K-1))*((u.l-u.p.A)*(1+u.l)) := by ring
    _ = _ := by rw [he]; ring

theorem residues : 0 < (u.params hb).L ∧ 0 < (u.params hb).U ∧ 0 < (u.params hb).V ∧
    u.b*(u.a-1-u.b)*((u.params hb).U+(u.params hb).V) < (u.params hb).L := by
  have hP := u.P_pos
  have hB := u.B_pos
  have hH := u.H_pos
  have hW := u.w_pos
  have hx := u.x_pos
  have hy := u.y_pos
  have hy' := sub_pos.mpr u.y_lt_one
  have hq : 0 < u.a-u.p.q := by linarith [u.a_gt,u.ha.2.1.2.1]
  have hL : 0 < (u.params hb).L := by rw [u.L_eq hb]; positivity
  rw [u.U_eq hb,u.V_eq hb]
  generalize (u.params hb).L = L at hL ⊢
  refine ⟨hL,by positivity,by positivity,?_⟩
  field_simp
  linarith only [u.pole_bound]

theorem j_eq : DoubleParams.Node.j (u.params hb) = u.b := by
  rw [DoubleParams.Node.j,u.K_eq hb,add_sub_cancel_left,one_div_one_div]

theorem delta_pos : 0 < DoubleParams.Node.delta (u.params hb) := by
  obtain ⟨hL,hU,hV,he⟩ := u.residues hb
  rw [DoubleParams.Node.delta,u.j_eq hb,u.q_eq hb]
  rcases le_total 0 (u.a-1-u.b) with h | h
  · linarith only [he,mul_nonneg (mul_nonneg hb.le hU.le) h]
  linarith only [hL,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hV.le hb.le) h]

end FourCycles.Oblique.Lower
