module

public import FourCycles.ObliquePole
public import FourCycles.ObliqueNormalized

@[expose] public section

/-! # Signed residues of the two upper charts (Lemma 12.4) -/

noncomputable section
namespace FourCycles.Oblique.Upper

variable {cut : ℝ} (u : Upper cut) (hb : 0 < u.b)

private theorem root_value {y : ℝ} (hy : y = u.l ∨ y = u.v) :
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
    rw [raw_velocity _ _ u.hr u.hc,hv] at hh
    refine hh.trans ?_
    have hB := u.B_pos.ne'
    have hs := (u.small_pos hb).ne'
    have hσ := σ_ne u.p u.r
    change (-mixed u.p u.r*u.small)⁻¹ • ((u.roots hb).matrix.apply _) = _
    dsimp only [Perko.Chart.BothRoots.matrix,Perko.Mat.apply,roots,raw]
    rw [u.mixed_eq]
    apply Prod.ext
    · dsimp
      field_simp
      rw [σ_sq]
      ring
    · simp
  have he' := congrArg Prod.snd h
  have hy' : m.1 = -(u.params hb).chart.g/m.2 := by
    apply (eq_div_iff hn).mpr
    dsimp [DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval] at he'
    linarith only [he']
  rw [← hm,DoubleParams.R,Perko.Chart.R,←hy']
  exact congrArg Prod.fst h

theorem small_eq : u.small = u.b*u.p.t * |c u.p u.r| * u.P*u.span := by
  have he : u.b*(u.big-u.small) = u.small := div_mul_cancel₀ _ u.diff_pos.ne'
  change u.b*(ordinate _ _ _ - ordinate _ _ _) = _ at he
  rw [u.diff] at he
  unfold span
  linarith only [he]

private theorem scale_eq :
    -c u.p u.r*u.p.t*u.span^2/(u.B*u.small)^2 / ((u.params hb).K-1) =
      (u.params hb).L / (u.b*u.H) := by
  rw [u.K_eq hb,u.L_eq hb,u.small_eq]
  have hB := u.B_pos.ne'
  have ht := u.t_pos.ne'
  have hP := u.P_pos.ne'
  have hS := u.span_pos.ne'
  have hc := u.hc
  have ha := abs_ne_zero.mpr hc
  have hq : u.a+u.p.q ≠ 0 := by linarith [u.a_gt,u.q_pos]
  unfold H
  simp only [add_sub_cancel_left]
  field_simp
  rw [sq_abs]
  linear_combination -c u.p u.r*u.w_c

theorem U_eq : (u.params hb).U =
    (u.params hb).L / (u.b*u.H) * (1+u.x)*(1-u.y) := by
  have hr := u.root_value hb (.inl rfl)
  change (u.params hb).R (u.small / u.small) = _ at hr
  rw [div_self (u.small_pos hb).ne'] at hr
  rw [DoubleParams.U,hr,←scale_eq u hb]
  have hS := u.span_pos.ne'
  have he : (u.l-u.p.A)*(1+u.l) = u.span^2*(1+u.x)*(1-u.y) := by
    unfold x y
    field_simp
    unfold span
    ring
  calc
    _ = (-c u.p u.r * u.p.t / (u.B*u.small)^2 / ((u.params hb).K-1)) *
      ((u.l-u.p.A)*(1+u.l)) := by ring
    _ = _ := by rw [he]; ring

theorem V_eq : (u.params hb).V = (u.params hb).L / (u.b*u.H)*u.x*u.y := by
  have hr := u.root_value hb (.inr rfl)
  change (u.params hb).R (u.params hb).K = _ at hr
  rw [DoubleParams.V,hr,←scale_eq u hb]
  have hS := u.span_pos.ne'
  have he : (u.p.A-u.v)*(1+u.v) = u.span^2*u.x*u.y := by unfold x y; field_simp
  calc
    _ = (-c u.p u.r*u.p.t / (u.B*u.small)^2 / ((u.params hb).K-1)) *
      ((u.p.A-u.v)*(1+u.v)) := by ring
    _ = _ := by rw [he]; ring

theorem residues {ε : ℝ} (he : 0 < ε*u.w) :
    0 < ε*(u.params hb).L ∧ 0 < ε*(u.params hb).U ∧ 0 < ε*(u.params hb).V ∧
      u.b*(u.a-u.b)*(ε*(u.params hb).U+ε*(u.params hb).V) < ε*(u.params hb).L := by
  have hP := u.P_pos
  have hB := u.B_pos
  have hH := u.H_pos
  have hx := u.x_pos
  have hy := u.y_pos
  have hy' := sub_pos.mpr u.y_lt_one
  have hq : 0 < u.a+u.p.q := by linarith [u.a_gt,u.q_pos]
  have hL : 0 < ε*(u.params hb).L := by
    rw [L_eq,show ε*((u.a+u.p.q)*u.w/(u.P^2*u.B^2)) =
      (u.a+u.p.q)*(ε*u.w)/(u.P^2*u.B^2) by ring]
    positivity
  have hU : ε*(u.params hb).U = (ε*(u.params hb).L)/(u.b*u.H)*(1+u.x)*(1-u.y) := by
    rw [U_eq]; ring
  have hV : ε*(u.params hb).V = (ε*(u.params hb).L)/(u.b*u.H)*u.x*u.y := by
    rw [V_eq]; ring
  rw [hU,hV]
  generalize ε*(u.params hb).L = L at hL ⊢
  refine ⟨hL,by positivity,by positivity,?_⟩
  field_simp
  linarith only [u.pole_bound]

end FourCycles.Oblique.Upper
