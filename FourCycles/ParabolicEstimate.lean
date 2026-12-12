module

public import FourCycles.ParabolicBoundary

@[expose] public section

/-!
# Estimates for the first and second parabolic responses

At a zero of the horizontal fitted derivative the ratio of
the second to the first response variation is independent
of the chosen direction. The section variation gives the
upper bound and the intercept variation gives three lower
bounds. Only the large-impulse regime requires an estimate
on the height of the trajectory.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u w : Data} {s : ℝ}

namespace Good
variable (h : Good u)
include h

theorem response : G u = T u^2 * X u - T u*Quarter.N (r u) (f u) := by
  unfold X
  have hp := (T_pos h.1).ne'
  field_simp
  ring

theorem rates (w : Data) : P u * rate u w = vary P w u - r u*vary N w u := by
  have he := (variation (P_s h.1.1) w).unique (((variation (r_s h.1.1) w).mul
    (variation (N_s h.1.1) w)).congr_of_eventuallyEq (((move_lim u w).eventually h.beyond).mono
      fun _ h => h.divide))
  simp only [Function.comp_apply,move_start] at he
  rw [rate,h.divide,he]
  have hn := h.rpos.ne'
  field_simp
  ring

theorem balance : r u*(c₀ u-1/2+k u) = d₀ u+1/2+j u := by
  have he := h.leftW.symm.trans h.rightW
  rw [h.divide] at he
  apply mul_left_cancel₀ h.Npos.ne'
  linarith only [he]

theorem Jα : J u (α u) = K u + H u := by
  let f := fun s => J₀ u (α u) s - Ks (s,u) - Hs (s,u)
  have hz : f u.1 = f 0 := by
    apply constant
    rw [uIcc_of_le h.Tpos.le]
    intro t ht
    have hd := ((h.J₀_rate (α u) ht).sub (h.Krate ht)).sub (h.Hrate ht)
    rw [h.α_pos ht] at hd
    convert! hd using 1
    ring
  unfold f at hz
  rw [h.J₀_start (α_time _)] at hz
  unfold J H K
  linarith only [hz]

theorem α_velocity (hs : s ∈ Icc 0 u.1) : δ (α u) speed (s,u) = ld (s,u)+md (s,u) := by
  have he := ((h.uniform.x s hs).hasDerivWithinAt).congr (s := Icc 0 u.1)
    (fun _ ht => h.α_pos ht) (h.α_pos hs)
  exact (uniqueDiffOn_Icc h.Tpos s hs).eq_deriv _ ((h.vary_pos _).x s hs).hasDerivWithinAt he

theorem rateα : P u*rate u (α u) = (r u+1)*(d₀ u-c₀ u) := by
  have hl := h.α_velocity (left_mem_Icc.mpr h.Tpos.le)
  have hr := h.α_velocity (right_mem_Icc.mpr h.Tpos.le)
  rw [h.vary_p _ (α_time _),h.dm] at hl
  rw [h.vary_n _ (α_time _),h.dl] at hr
  rw [h.rates,hl,show vary N (α u) u = -( -Real.exp (-u.1)/d u+md (u.1,u)) by linarith only [hr]]
  have he := h.balance
  unfold c₀ d₀ k j at *
  have hv := h.rpos.ne'
  have hd := h.dpos.ne'
  field_simp at he ⊢
  linarith only [he]

theorem Xupper : (r u-1)*X u < r u*c₀ u-d₀ u := by
  have hr := Dirichlet.hr h.1.1
  have ha := (h.pull_bounds h.alpha).1
  have he : P u*(r u-1)*pull u (α u) = (r u+1)*(r u*c₀ u-d₀ u-(r u-1)*X u) := by
    have hh : P u*K u = c₀ u-X u := by linarith only [h.left_id]
    have hv : P u*H u = r u*(d₀ u-X u) := by rw [h.divide,h.right_id]; ring
    have hp : r u-1 ≠ 0 := (sub_pos.mpr hr).ne'
    have hq : r u+1 ≠ 0 := (by linarith : 0 < r u+1).ne'
    have hj := h.rateα
    rw [h.pull_eq (α_time _),h.Jα,show r u^2-1=(r u-1)*(r u+1) by ring]
    field_simp
    linear_combination (r u^2-1)*(hh+hv)-(r u^2+1)*hj
  have hi := (mul_pos (mul_pos h.Ppos (sub_pos.mpr hr)) ha).trans_eq he
  exact sub_pos.mp (pos_of_mul_pos_right hi (by linarith only [hr]))

theorem Jsum : Quarter.J (r u) (f u) - Quarter.N (r u) (f u) =
    T u*(r u*k u-j u)/(r u-1) := by
  have hr := h.rpos.ne'
  have hp : r u-1 ≠ 0 := (sub_pos.mpr (Dirichlet.hr h.1.1)).ne'
  have he : E u ≠ 0 := Real.exp_ne_zero _
  have hd := h.dpos.ne'
  rw [T_eq h.1.1,Quarter.J,Quarter.N,k,j,f,inv_exp]
  field_simp
  ring

theorem upper : G u ≤ T u*(T u/(2*z u)-Quarter.J (r u) (f u)) := by
  have he : T u/(2*z u) - Quarter.J (r u) (f u) + Quarter.N (r u) (f u) =
      T u * ((r u*c₀ u-d₀ u)/(r u-1)) := by
    rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; ring,h.Jsum,asymmetry h.1.1,Quarter.z]
    have hr := Dirichlet.hr h.1.1
    have hn := (sub_pos.mpr hr).ne'
    have hp : r u+1 ≠ 0 := by linarith
    field_simp
    linear_combination -2*T u*h.balance
  have hx : X u ≤ (r u*c₀ u-d₀ u)/(r u-1) := by
    rw [le_div_iff₀ (sub_pos.mpr (Dirichlet.hr h.1.1)),mul_comm]
    exact h.Xupper.le
  have hv := mul_le_mul_of_nonneg_left hx (T_pos h.1).le
  rw [←he] at hv
  rw [h.response]
  nlinarith only [mul_le_mul_of_nonneg_left hv (T_pos h.1).le]

theorem X_smooth : ContDiffAt ℝ ω X u :=
  (h.c₀_s.sub ((P_s h.1.1).mul h.K_smooth)).congr_of_eventuallyEq (h.beyond.mono fun _ h => h.left_id)

theorem Xleft : -vary X (β u) u = I₀ u (β u)+s₀ u*K u+P u*vary K (β u) u := by
  have he := (variation h.X_smooth (β u)).unique (((variation h.c₀_s (β u)).sub
    ((variation (P_s h.1.1) (β u)).mul (variation h.K_smooth (β u)))).congr_of_eventuallyEq
      (((move_lim _ _).eventually h.beyond).mono fun _ h => h.left_id))
  simp only [Function.comp_apply,move_start] at he
  rw [he,h.I₀_eq (β_time _),s₀]
  ring

theorem Xright : -vary X (β u) u = Real.exp (-u.1)*I₁ u (β u)+s₁ u*H u+N u*vary H (β u) u := by
  have he := (variation h.X_smooth (β u)).unique (((variation h.d₀_s (β u)).sub
    ((variation (N_s h.1.1) (β u)).mul (variation h.H_smooth (β u)))).congr_of_eventuallyEq
      (((move_lim _ _).eventually h.beyond).mono fun _ h => h.right_id))
  simp only [Function.comp_apply,move_start] at he
  rw [he,h.I₁_exp (β_time _),s₁]
  ring

theorem Xbounds :
    (k u+j u+max 0 (-X u/2))*pull u (β u) < -vary X (β u) u ∧
    2*k u*pull u (β u) < -vary X (β u) u := by
  obtain ⟨hv,hb,hr⟩ := h.pull_bounds h.beta
  have hl := (mul_le_mul_of_nonneg_left hb h.k_pos.le).trans_lt h.left_bound
  have hh : pull u (β u) ≤ J u (β u) := hb.trans (sub_le_self _ hr)
  have hn := (mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right hr)) h.j_pos.le).trans_lt h.right_bound
  have ha := mul_pos h.Ppos (h.growK h.beta)
  have hd := mul_pos h.Npos (h.growH h.beta)
  have he : 2*(k u+j u)*pull u (β u)+P u*vary K (β u) u+N u*vary H (β u) u <
      -2*vary X (β u) u := by
    linarith only [hl,hn,h.I₀_lt,h.I₁_lt,h.Xleft,h.Xright]
  refine ⟨?_,by linarith only [hl,h.I₀_lt,h.Xleft,ha]⟩
  rcases le_total 0 (X u) with hp|hp
  · rw [max_eq_left (by linarith),add_zero]
    linarith only [he,ha,hd]
  rw [max_eq_right (by linarith)]
  have hJ := mul_le_mul_of_nonneg_right hh (neg_nonneg.mpr hp)
  have hp := mul_pos (h.J_pos h.beta) (h.p_pos h.mid)
  linarith only [h.impulse_sum h.beta,hJ,hp,he]

theorem N_variation (hw : Rising u w) :
    ∃ a ≥ 0, HasDerivAt (fun t => Quarter.N (r (move u w t)) (f (move u w t))) a 0 := by
  have hr := variation (r_s h.1.1) w
  have hv : r u ≠ 0 := h.rpos.ne'
  have he : 0 < E u := Real.exp_pos _
  have hE (t : ℝ) : E (move u w t) = E u := by simp [E,hw.1]
  let g := fun t => (r (move u w t)^2-1)/E u + E u - E u/(r (move u w t)^2)
  have hg : (fun t => Quarter.N (r (move u w t)) (f (move u w t))) =ᶠ[𝓝 0] g := by
    filter_upwards [(move_lim u w).eventually h.beyond] with t ha
    have hh := ha.rpos.ne'
    unfold g
    rw [Quarter.N,←r_eq ha.1.1,hE]
    field_simp
    ring
  have hd := ((((hr.pow 2).sub_const 1).div_const (E u)).add_const (E u)).sub
    ((hasDerivAt_const 0 (E u)).div (hr.pow 2) (by simp [hv]))
  have hb := hd.congr_of_eventuallyEq hg
  refine ⟨_,?_,hb⟩
  simp only [Function.comp_apply,move_start,zero_mul,zero_sub,neg_div,sub_neg_eq_add]
  have hx := Rising.rpos h hw
  have hi := h.rpos
  positivity

theorem ratio_bound {a : ℝ} (ha : (k u+j u+a)*pull u (β u) < -vary X (β u) u) :
    2*T u*X u + T u*a < vary G (β u) u / vary T (β u) u := by
  obtain ⟨v,hv,hv'⟩ := h.N_variation h.beta
  have hd := variation (T_s h.1.1) (β u)
  have he := (variation (G_s h.1.1) (β u)).unique
    ((((hd.pow 2).mul (variation h.X_smooth (β u))).sub (hd.mul hv')).congr_of_eventuallyEq
      (((move_lim _ _).eventually h.beyond).mono fun _ h => h.response))
  simp only [Function.comp_apply,Pi.pow_apply,move_start] at he
  have hm := T_pos h.1
  rw [←h.sum_id,pull] at ha
  have hi : -(Quarter.N (r u) (f u)+T u*a)*vary T (β u) u < -T u^2*vary X (β u) u := by
    field_simp at ha
    linarith only [ha]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  rw [lt_div_iff_of_neg (Rising.Tneg h h.beta),he]
  nlinarith only [hi,mul_nonneg hm.le hv]

theorem ratio_eq (hz : models.Jz u=0) : models.JT u / models.J u = vary G (β u) u / vary T (β u) u := by
  have hd : models.J u ≠ 0 := (models.det _ h.1).ne
  rw [div_eq_div_iff hd (Rising.Tneg h h.beta).ne]
  change vary G e₁ u*vary T e₂ u-vary G e₂ u*vary T e₁ u=0 at hz
  change (vary z e₁ u*vary G e₂ u-vary z e₂ u*vary G e₁ u)*vary T (β u) u =
    vary G (β u) u*(vary z e₁ u*vary T e₂ u-vary z e₂ u*vary T e₁ u)
  rw [by_columns T (β u) (β_time _),by_columns G (β u) (β_time _)]
  linear_combination -((β u).2.1*vary z e₁ u+(β u).2.2*vary z e₂ u)*hz

theorem diff_eq : k u-j u = (1-1/(f u)^2)/(r u*d u) := by
  rw [h.j_eq,k]
  ring

theorem criterion (hz : models.Jz u=0) (hi : T u < 6*A u → 0 < X u+(k u-j u)/2) :
    Nonempty (ZeroData u.1 (z u) (T u) (G u) (models.JT u/models.J u)) := by
  have h₁ := h.ratio_bound h.Xbounds.1
  have h₂ := h.ratio_bound (a := k u-j u) (by nlinarith only [h.Xbounds.2])
  rw [←h.ratio_eq hz] at h₁ h₂
  have ht := T_pos h.1
  refine ⟨⟨r u,f u,X u,d u,Dirichlet.hr h.1.1,r_eq h.1.1,asymmetry h.1.1,
    (quarter h.1).1,(quarter h.1).2,h.response,h.upper,?_,?_,?_⟩⟩
  · exact (le_add_of_nonneg_right (mul_nonneg ht.le (le_max_left _ _))).trans h₁.le
  · intro hn
    rw [max_eq_right (by linarith)] at h₁
    linarith only [h₁]
  intro _ hA
  rw [←h.diff_eq]
  exact ⟨h.dpos,hi hA,h₂.le⟩

end Good

/-- The estimate in Lemma 13.7 is needed only for a strict interior fit. -/
def Impulse : Prop := ∀ u, Good u → T u < 6*A u → 0 < X u+(k u-j u)/2

theorem of_impulse (hi : Impulse) : Models.Comparison :=
  ⟨models,realization,fun u hu hz => Good.criterion hu hz (hi u hu)⟩

end
end FourCycles.Quarter.Parabolic.Dirichlet
