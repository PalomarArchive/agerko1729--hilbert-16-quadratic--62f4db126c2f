module

public import FourCycles.ParabolicGreen

@[expose] public section

/-!
# Boundary comparison for the force variation

The scaled vertical response dominates the height above the
section. Differentiating the two endpoint force identities
gives the strict bounds on the weighted column integrals.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u w : Data} {s : ℝ}

def W₀ (u : Data) := b u + (input u)^2/2
def y (a : Phase) := point a - input a.2
def S (u : Data) := eval (δ (β u) point) u
def Sd (u : Data) := eval (δ (β u) speed) u
def s₀ (u : Data) := vary P (β u) u
def s₁ (u : Data) := vary N (β u) u
def rate (u w : Data) := vary r w u / r u
def pull (u w : Data) := -vary T w u / T u

namespace Good
variable (h : Good u)
include h

theorem P_over : P u/r u = N u := by rw [h.divide]; field_simp [h.rpos.ne']
theorem Wpos : 0 < W₀ u := by
  have he : W₀ u = u.2.2 * F u := by unfold W₀ b input slope F force; ring
  rw [he]
  exact mul_pos h.2.2 (force_pos h.1)

theorem unit : Law u (S u) (Sd u) (fun _ => 1) := by
  have he := h.vary_pos (β u)
  rw [β_b] at he
  exact he

theorem zeros : S u 0=0 ∧ S u u.1=0 := by
  simp only [S,eval,h.vary0 _ (β_time _),h.vary1 _ (β_time _),h.β_input,and_self]

theorem ends : Sd u 0=s₀ u ∧ Sd u u.1= -s₁ u :=
  ⟨h.vary_p _ (β_time _),h.vary_n _ (β_time _)⟩

theorem slopes : 0 < s₀ u ∧ 0 < s₁ u := by
  have hh := h.inward h.unit h.zeros.1 h.zeros.2 (fun _ _ => zero_lt_one)
  rw [h.ends.1,h.ends.2,neg_neg_iff_pos] at hh
  exact hh

theorem less (hs : s ∈ Ioo 0 u.1) :
    S u s < s₀ u*d u*m (s,u) ∧ S u s < s₁ u*d u*Real.exp u.1*l (s,u) := by
  have hh := h.envelope h.unit h.zeros.1 h.zeros.2 (fun _ _ => zero_lt_one) hs
  rwa [h.ends.1,h.ends.2,neg_neg] at hh

theorem height_law : Law u (eval y u) (eval speed u) (fun s => W₀ u-y (s,u)^2/2) := by
  refine ⟨fun _ hs => (h.yes hs).px.sub_const (input u),?_⟩
  intro s hs
  convert! (h.yes hs).pv using 1
  unfold eval W₀ y fall
  ring

theorem y_zero : y (0,u)=0 ∧ y (u.1,u)=0 := by simp [y,h.pos0,h.pos1]

theorem y_pos (hs : s ∈ Ioo 0 u.1) : 0 < y (s,u) := by
  have hc := cuts h.1.1
  have hh : pos (center u,u.2) < pos (center u+s,u.2) := by
    rcases le_total (center u+s) 0 with hl|hr
    · have hi := lt_add_of_pos_right (center u) hs.1
      exact hc.left.up (left_mem_Icc.mpr hc.before.le) ⟨hi.le,hl⟩ hi
    rw [hc.hits]
    have hi := add_lt_add_right hs.2 (center u)
    exact hc.right.down ⟨hr,hi.le⟩ (right_mem_Icc.mpr hc.after.le) hi
  exact sub_pos.mpr (add_lt_add_right (mul_lt_mul_of_pos_left hh h.2.2) _)

theorem stronger : P u < W₀ u*s₀ u ∧ N u < W₀ u*s₁ u := by
  have hf := (h.unit.scale (W₀ u)).difference h.height_law
  have hh := h.inward hf (by simp [eval,h.zeros,h.y_zero]) (by simp [eval,h.zeros,h.y_zero])
    (fun t ht => by
      simp only [Pi.sub_apply,mul_one,sub_sub_cancel]
      exact div_pos (sq_pos_of_pos (h.y_pos ht)) (by norm_num))
  simp only [Pi.sub_apply,eval,h.ends.1,h.ends.2,h.p0,h.n1,mul_neg] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem I₀_lt : I₀ u (β u) < s₀ u*K u := by
  have ha (s) (hs : s ∈ Icc 0 u.1) := h.B₀_rate (β u) hs
  have hb (s) (hs : s ∈ Icc 0 u.1) := (h.Krate hs).const_mul (s₀ u)
  have he := compare h.Tpos (fun s hs => (ha s hs).differentiableAt)
    (fun s hs => (hb s hs).differentiableAt) (fun s hs => by
      have ht := Ioo_subset_Icc_self hs
      rw [(ha s ht).deriv,(hb s ht).deriv]
      have hi := mul_lt_mul_of_pos_left (h.less hs).1 (mul_pos (Real.exp_pos s) (sq_pos_of_pos (h.pair hs).1))
      unfold S eval g at *
      linarith only [hi])
  rw [h.B₀_end (β_time _)] at he
  unfold I₀ K
  simp only [eval] at he
  linarith only [he]

theorem I₁_lt : Real.exp (-u.1)*I₁ u (β u) < s₁ u*H u := by
  have ha (s) (hs : s ∈ Icc 0 u.1) := h.B₁_rate (β u) hs
  have hb (s) (hs : s ∈ Icc 0 u.1) := (h.Hrate hs).const_mul (s₁ u*Real.exp u.1)
  have he := compare h.Tpos (fun s hs => (ha s hs).differentiableAt)
    (fun s hs => (hb s hs).differentiableAt) (fun s hs => by
      have ht := Ioo_subset_Icc_self hs
      rw [(ha s ht).deriv,(hb s ht).deriv]
      have hi := mul_lt_mul_of_pos_left (h.less hs).2 (mul_pos (Real.exp_pos s) (sq_pos_of_pos (h.pair hs).2))
      unfold S eval g at *
      linarith only [hi])
  rw [h.B₁_start (β_time _)] at he
  unfold I₁ H
  rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _)]
  simp only [eval] at he
  linarith only [he]

theorem leftW : W₀ u = P u*(c₀ u-1/2+k u) := by
  have he := h.first.accel
  rw [fall,h.p0,h.pos0,h.dm,h.divide] at he
  rw [W₀,h.divide,c₀,k]
  have hp := h.rpos.ne'
  have hn := h.dpos.ne'
  field_simp at he ⊢
  linarith only [he]

theorem rightW : W₀ u = N u*(d₀ u+1/2+j u) := by
  have he := h.last.accel
  rw [fall,h.n1,h.pos1,h.dl,h.divide] at he
  rw [W₀,d₀,j]
  have hn := h.dpos.ne'
  field_simp at he ⊢
  linarith only [he]

theorem k_pos : 0 < k u := one_div_pos.mpr (mul_pos h.rpos h.dpos)
theorem j_pos : 0 < j u := div_pos (mul_pos h.rpos (Real.exp_pos _)) h.dpos

theorem j_eq : j u = k u / f u^2 := by
  have hr := h.rpos.ne'
  have hd := h.dpos.ne'
  have he : E u ≠ 0 := Real.exp_ne_zero _
  rw [j,k,f,inv_exp]
  field_simp

theorem W_diff : HasDerivAt (W₀ ∘ move u (β u)) 1 0 := by
  have he := (variation (b_s.contDiffAt (x:=u)) (β u)).add (((variation (input_s h.1.1) (β u)).pow 2).div_const 2)
  rw [h.β_input,β_b,mul_zero,zero_div,add_zero] at he
  exact he

theorem k_diff (hw : w.1=0) : HasDerivAt (k ∘ move u w) (k u*(J u w-rate u w)) 0 := by
  have hd := h.dpos.ne'
  have hr := h.rpos.ne'
  have hh := (variation (r_s h.1.1) w).mul (variation (d_smooth h.1.1) w)
  convert! (hasDerivAt_const (0:ℝ) (1:ℝ)).div hh (by simp [hr,hd]) using 1
  simp only [Function.comp_apply,Pi.mul_apply,move_start,k,h.J_eq hw,rate]
  field_simp
  ring

theorem j_diff (hw : w.1=0) : HasDerivAt (j ∘ move u w) (j u*(J u w+rate u w)) 0 := by
  have hd := h.dpos.ne'
  have hr := h.rpos.ne'
  have hh := ((variation (r_s h.1.1) w).mul_const (Real.exp (-u.1))).div
    (variation (d_smooth h.1.1) w) (by simpa using hd)
  convert! hh using 1
  · ext t
    simp only [Function.comp_apply,Pi.div_apply,j,move_fst _ _ _ hw]
  simp only [Function.comp_apply,move_start,j,h.J_eq hw,rate]
  field_simp
  ring

theorem I₁_exp (hw : w.1=0) : Real.exp (-u.1)*I₁ u w = -vary d₀ w u := by
  rw [h.I₁_eq hw,Real.exp_neg]
  field_simp

theorem left_bound : k u*(J u (β u)-rate u (β u)) < I₀ u (β u) := by
  have ha := (variation (P_s h.1.1) (β u)).mul
    (((variation h.c₀_s (β u)).sub_const (1/2)).add (h.k_diff (β_time u)))
  have he := h.W_diff.unique (ha.congr_of_eventuallyEq
    (((move_lim u (β u)).eventually h.beyond).mono fun _ h => h.leftW))
  simp only [Pi.add_apply,Function.comp_apply,move_start] at he
  have hp := h.stronger.1
  rw [h.leftW] at hp
  rw [h.I₀_eq (β_time _)]
  have hv : 1 < vary P (β u) u * (c₀ u-1/2+k u) := by
    apply lt_of_mul_lt_mul_left _ h.Ppos.le
    unfold s₀ at hp
    nlinarith only [hp]
  apply lt_of_mul_lt_mul_left _ h.Ppos.le
  nlinarith only [he,hv]

theorem right_bound : j u*(J u (β u)+rate u (β u)) < Real.exp (-u.1)*I₁ u (β u) := by
  have ha := (variation (N_s h.1.1) (β u)).mul
    (((variation h.d₀_s (β u)).add_const (1/2)).add (h.j_diff (β_time u)))
  have he := h.W_diff.unique (ha.congr_of_eventuallyEq
    (((move_lim u (β u)).eventually h.beyond).mono fun _ h => h.rightW))
  simp only [Pi.add_apply,Function.comp_apply,move_start] at he
  have hp := h.stronger.2
  rw [h.rightW] at hp
  rw [h.I₁_exp (β_time _)]
  have hv : 1 < vary N (β u) u * (d₀ u+1/2+j u) := by
    apply lt_of_mul_lt_mul_left _ h.Npos.le
    unfold s₁ at hp
    nlinarith only [hp]
  apply lt_of_mul_lt_mul_left _ h.Npos.le
  nlinarith only [he,hv]

theorem pull_eq (hw : w.1=0) :
    pull u w = J u w - (r u^2+1)/(r u^2-1)*rate u w := by
  have hd := h.dpos.ne'
  have hr := h.rpos.ne'
  have he : E u ≠ 0 := Real.exp_ne_zero _
  have ha := variation (r_s h.1.1) w
  have hb := ((variation (d_smooth h.1.1) w).const_mul (E u)).mul
    (ha.sub ((hasDerivAt_const (0:ℝ) (1:ℝ)).div ha (by simpa using hr)))
  have hc : ∀ᶠ a in 𝓝 (0:ℝ), T (move u w a) =
      E u*d (move u w a)*(r (move u w a) - 1/r (move u w a)) := by
    filter_upwards [(move_lim u w).eventually h.beyond] with a hh
    rw [T_eq hh.1.1,show E (move u w a) = E u by simp [E,hw]]
  have hp := (variation (T_s h.1.1) w).unique (hb.congr_of_eventuallyEq hc)
  simp only [Function.comp_apply,Pi.sub_apply,Pi.div_apply,move_start] at hp
  have hv : r u^2-1 ≠ 0 := by nlinarith only [Dirichlet.hr h.1.1]
  rw [pull,hp,T_eq h.1.1,h.J_eq hw,rate]
  field_simp
  ring

theorem pull_bounds (hw : Rising u w) : 0 < pull u w ∧ pull u w ≤ J u w - rate u w ∧ 0 ≤ rate u w := by
  have hp : 0 ≤ rate u w := div_nonneg (Rising.rpos h hw) h.rpos.le
  have hd : 1 ≤ (r u^2+1)/(r u^2-1) := (le_div_iff₀ (by nlinarith only [Dirichlet.hr h.1.1])).mpr (by linarith)
  refine ⟨div_pos (neg_pos.mpr (Rising.Tneg h hw)) (T_pos h.1),?_,hp⟩
  rw [h.pull_eq hw.1]
  nlinarith only [mul_le_mul_of_nonneg_right hd hp]

end Good

end
end FourCycles.Quarter.Parabolic.Dirichlet
