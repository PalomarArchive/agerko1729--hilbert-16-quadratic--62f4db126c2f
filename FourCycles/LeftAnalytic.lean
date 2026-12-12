module

public import FourCycles.LeftCurvature
public import FourCycles.GlobalHeight

@[expose] public section

/-!
# Height derivatives of the shifted left force (§7.2)

The initial curvature criterion is computed on the positive
z axis. Its change of variable to height includes the
logarithmic derivative of the inverse speed.
-/

namespace FourCycles.Source
open Set Filter Saddle
open scoped Topology
noncomputable section

def model {p : Params} {b : Positive.Profile} (hp : p.saddleRange)
    (d : One.SourceBounds p b) (h : Positive.Represents p b) (hd : 0 < b.d) : Slope :=
  ⟨One.index p,p.A,b.ρ/p.A,1/b.S,(d.toSourceDomain.basic h).1,hp.1,
    div_pos b.ρ_pos hp.1,left_good hp d h hd⟩

namespace Slope
variable (a : Slope) {x : ℝ} {p : Params}

def Z (x : ℝ) := x/(a.A-x)
def rate (p : Params) (x : ℝ) := -a.A*x^3/(S p x*(1+x)*(a.A-x)^3)
def profile (p : Params) (x : ℝ) :=
  S p x*((1+a.η*x)*(a.A*a.r-x))/((1+x)*(a.A-x))

theorem Z_pos (hx : 0 < x) (ha : x < a.A) : 0 < a.Z x := div_pos hx (sub_pos.mpr ha)

theorem rate_neg (hx : 0 < x) (ha : x < a.A) : a.rate p x < 0 := by
  have := S_pos p hx
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos a.ha) (pow_pos hx _))
    (by positivity)

theorem Z_deriv (hx : 0 < x) (ha : x < a.A) (hA : p.A=a.A) :
    HasDerivAt a.Z (a.rate p x*heightD p x) x := by
  have hS := S_pos p hx
  have hc := sub_pos.mpr ha
  convert! (hasDerivAt_id x).div ((hasDerivAt_const x a.A).sub (hasDerivAt_id x)) hc.ne' using 1
  simp only [heightD,rate,id_eq,Pi.sub_apply,hA]
  field_simp; ring

theorem L_Z (hx : x < a.A) : a.L (a.Z x)=a.A*(1+x)/(a.A-x) := by
  have := sub_pos.mpr hx
  unfold L l Z; field_simp; ring

theorem rate_log (hx : 0 < x) (ha : x < a.A) (hk : p.k=a.m/a.k) :
    a.logRate (a.Z x) = ((3-p.k)/x-1/(1+x)+3/(a.A-x))*(a.A-x)^2/a.A := by
  have hA := a.ha
  have hK := a.k_pos
  have hv := sub_pos.mpr ha
  have hz := a.Z_pos hx ha
  unfold logRate J
  rw [a.L_Z ha,hk,show 1+a.Z x = a.A/(a.A-x) by unfold Z; field_simp; ring]
  unfold Z l
  field_simp
  unfold k
  ring

theorem rate_deriv (hx : 0 < x) (ha : x < a.A) (hA : p.A=a.A) (hk : p.k=a.m/a.k) :
    HasDerivAt (a.rate p) (a.rate p x^2*a.logRate (a.Z x)*heightD p x) x := by
  have hA' := a.ha
  have hS := S_pos p hx
  have hc := sub_pos.mpr ha
  let h := hasDerivAt_id x
  have hd := (((S_deriv p hx).mul (h.const_add 1)).mul (((hasDerivAt_const x a.A).sub h).pow 3))
  have ht : S p x*(1+x)*(a.A-x)^3 ≠ 0 := by positivity
  convert! ((h.pow 3).const_mul (-a.A)).div hd ht using 1
  rw [a.rate_log hx ha hk]
  simp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,rate,heightD,Sd,hA]
  field_simp; ring

theorem profile_deriv (hx : 0 < x) (ha : x < a.A) (hA : p.A=a.A) (hk : p.k=a.m/a.k) :
    HasDerivAt (a.profile p) (-a.A/a.k*a.g (a.Z x)*heightD p x) x := by
  have hA' := a.ha
  have hK := a.k_pos
  have hS := S_pos p hx
  have hc := sub_pos.mpr ha
  let h := hasDerivAt_id x
  have hn := (S_deriv p hx).mul (((h.const_mul a.η).const_add 1).mul
    ((hasDerivAt_const x (a.A*a.r)).sub h))
  have hd := (h.const_add 1).mul ((hasDerivAt_const x a.A).sub h)
  have ht : (1+x)*(a.A-x) ≠ 0 := by positivity
  convert! hn.div hd ht using 1
  simp only [id_eq,Pi.mul_apply,Pi.sub_apply,heightD,Sd,hA,hk,g,a.L_Z ha]
  unfold Q jet jets Z
  dsimp only
  field_simp
  unfold k
  ring

end Slope

variable {p : Params} {b : Positive.Profile}

def leftForce (p : Params) := W p ∘ left p
def rightForce (p : Params) := W p ∘ right p

theorem leftForce_smooth (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (s : ℕ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ s (leftForce p) t := by
  obtain ⟨hl,hl',_⟩ := all_left hp hq hk ht
  exact (W_smooth hp s hl hl'.ne).comp t (left_smooth hp hq hk s ht)

theorem rightForce_smooth (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (s : ℕ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ s (rightForce p) t := by
  obtain ⟨hn,_⟩ := all_right hp hq hk ht
  exact (W_smooth hp s (hp.1.trans hn) hn.ne').comp t (right_smooth hp hq hk s ht)

theorem index_k (hq : 0 < p.q) (hk : 0 < p.k) : p.k=One.index p/(One.index p+1) := by
  have hm : 0 < One.index p := div_pos hk hq
  rw [eq_div_iff (by positivity)]
  unfold One.index
  field_simp
  unfold Params.k; ring

theorem gamma_small (hq : 0 < p.q) (hk : 0 < p.k) : 0 < p.γ ∧ p.γ < 2/9 := by
  rw [← Positive.gamma_eq]
  refine ⟨(Positive.gamma_bounds hq).1,?_⟩
  rw [Positive.γ,div_lt_iff₀ (by positivity)]
  unfold Params.k at hk
  linarith only [mul_pos hk (show 0 < 2+p.q by positivity)]

theorem left_formula (hp : p.saddleRange) (d : One.SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) {t : ℝ} (ht : 0 < t) :
    let a := model hp d h hd
    HasDerivAt (leftForce p) (p.γ-b.u*b.S*a.A/a.k*a.g (a.Z (left p t))) t := by
  let a := model hp d h hd
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have ha := hp.1
  have hS := b.S_pos
  have h₁ : p.k=a.m/a.k := index_k hq hk
  have hf {t : ℝ} (ht : 0 < t) : leftForce p t =
      p.γ*(t-F p p.A)+b.u*b.S*a.profile p (left p t) := by
    obtain ⟨hx,hx',he,_⟩ := all_left hp hq hk ht
    have hγ : t-F p p.A= -F p (left p t) := by
      rw [height_eq p (by linarith)] at he
      linarith only [he]
    rw [hγ,leftForce,Function.comp_apply,One.represented_force h hx hx'.ne,Positive.Profile.Q,h.A]
    change _ = _ + b.u*b.S*(S p (left p t)*((1+1/b.S*left p t)*(p.A*(b.ρ/p.A)-left p t))/
      ((1+left p t)*(p.A-left p t)))
    rw [mul_div_cancel₀ _ ha.ne',show left p t-p.A = -(p.A-left p t) by ring,div_neg]
    have hc := sub_pos.mpr hx'
    unfold J
    field_simp; ring
  obtain ⟨hx,hx',_,hl⟩ := all_left hp hq hk ht
  have hv := ((a.profile_deriv hx hx' rfl h₁).comp t hl).const_mul (b.u*b.S)
  have hw := (((hasDerivAt_id t).sub_const (F p p.A)).const_mul p.γ).add hv
  have he : leftForce p =ᶠ[𝓝 t] fun v => p.γ*(v-F p p.A)+b.u*b.S*a.profile p (left p v) := by
    filter_upwards [eventually_gt_nhds ht] with v hv
    exact hf hv
  dsimp only
  convert! hw.congr_of_eventuallyEq he using 1
  rw [mul_inv_cancel_right₀ (heightD_left p hx hx').ne,mul_one]
  ring

theorem power_second {G V : ℝ → ℝ} {t D : ℝ} (h : ∀ᶠ x in 𝓝 t, HasDerivAt G (V x) x)
    (hV : HasDerivAt V D t) (hg : 0 < G t) :
    iteratedDeriv 2 (fun x => G x^(-(2/3:ℝ))) t =
      (2/9)*G t^(-(8/3:ℝ))*(5*(V t)^2-3*G t*D) := by
  have hd := h.self_of_nhds
  have he : deriv (fun x => G x^(-(2/3:ℝ))) =ᶠ[𝓝 t]
      fun x => V x*(-(2/3:ℝ))*G x^(-(5/3:ℝ)) := by
    filter_upwards [h,hd.continuousAt.eventually_const_lt hg] with x hx hpos
    rw [(hx.rpow_const (p := -(2/3:ℝ)) (.inl hpos.ne')).deriv,show -(2/3:ℝ)-1= -(5/3) by norm_num]
  have hv := (hV.mul_const (-(2/3:ℝ))).mul (hd.rpow_const (p := -(5/3:ℝ)) (.inl hg.ne'))
  change HasDerivAt (fun x => V x*(-(2/3:ℝ))*G x^(-(5/3:ℝ))) _ t at hv
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,he.deriv_eq,hv.deriv,
    show -(5/3:ℝ)-1= -(8/3:ℝ) by norm_num,show -(5/3:ℝ)= -(8/3:ℝ)+1 by norm_num,Real.rpow_add_one hg.ne']
  ring

theorem left_conditions (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 3 (leftForce p) t ∧ deriv (leftForce p) t < p.γ ∧
    0 < deriv (deriv (leftForce p)) t ∧
    ∀ δ, p.γ ≤ δ → iteratedDeriv 2 (fun x => (δ-deriv (leftForce p) x)^(-(2/3:ℝ))) t < 0 := by
  let a := model hp d h hd
  let Z := a.Z ∘ left p
  let U := a.rate p ∘ left p
  let K := b.u*b.S*a.A/a.k
  let V := fun x => K*a.gd (Z x)*U x
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hK : 0 < K := div_pos (mul_pos (mul_pos b.u_pos b.S_pos) a.ha) a.k_pos
  have he {x : ℝ} (hx : 0 < x) : deriv (leftForce p) x=p.γ-K*a.g (Z x) :=
    (left_formula hp d h hd hx).deriv
  have hz {x : ℝ} (hx : 0 < x) : 0 < Z x ∧ U x < 0 ∧ HasDerivAt Z (U x) x ∧
      HasDerivAt U ((U x)^2*a.logRate (Z x)) x := by
    obtain ⟨hl,hl',_,hu⟩ := all_left hp hq hk hx
    refine ⟨a.Z_pos hl hl',a.rate_neg hl hl',?_,?_⟩
    · have hv := (a.Z_deriv (p := p) hl hl' rfl).comp x hu
      rwa [mul_inv_cancel_right₀ (heightD_left p hl hl').ne] at hv
    have hv := (a.rate_deriv (p := p) hl hl' rfl (index_k hq hk)).comp x hu
    rwa [mul_inv_cancel_right₀ (heightD_left p hl hl').ne] at hv
  have hf {x : ℝ} (hx : 0 < x) : HasDerivAt (deriv (leftForce p)) (-V x) x := by
    have hb := (((a.g_deriv (hz hx).1).comp x (hz hx).2.2.1).const_mul K).const_sub p.γ
    have hh : deriv (leftForce p) =ᶠ[𝓝 x] fun v => p.γ-K*a.g (Z v) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact he hy
    convert! hb.congr_of_eventuallyEq hh using 1
    unfold V; ring
  obtain ⟨hZ,hU,hZd,hUd⟩ := hz ht
  have hG := a.g_pos hZ
  have hG' := a.gd_pos hZ
  have hγ : deriv (leftForce p) t < p.γ := by rw [he ht]; exact sub_lt_self _ (mul_pos hK hG)
  have hV' : V t < 0 := mul_neg_of_pos_of_neg (mul_pos hK hG') hU
  refine ⟨leftForce_smooth hp hq hk 3 ht,hγ,by rw [(hf ht).deriv]; exact neg_pos.mpr hV',?_⟩
  intro δ hδ
  let E := a.gdd (Z t)+a.gd (Z t)*a.logRate (Z t)
  let D := K*E*(U t)^2
  have hV : HasDerivAt V D t := by
    convert! (((a.gd_deriv hZ).comp t hZd).const_mul K).mul hUd using 1
    simp only [Function.comp_apply,D,E]; ring
  have hE : 5*(a.gd (Z t))^2 < 3*a.g (Z t)*E := a.power_test hZ
  have hE' := pos_of_mul_pos_right ((show 0 ≤ 5*(a.gd (Z t))^2 by positivity).trans_lt hE)
    (show 0 ≤ 3*a.g (Z t) by positivity)
  have hU' := sq_pos_of_neg hU
  have hD : 0 < D := mul_pos (mul_pos hK hE') hU'
  have hh : ∀ᶠ x in 𝓝 t, HasDerivAt (fun t => δ-deriv (leftForce p) t) (V x) x := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    simpa only [neg_neg] using (hf hx).const_sub δ
  have hg := sub_pos.mpr (hγ.trans_le hδ)
  rw [power_second hh hV hg]
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [he ht]
  have hu := mul_le_mul_of_nonneg_right hδ hD.le
  unfold V D
  unfold D at hu
  linarith only [hu,mul_lt_mul_of_pos_left hE (mul_pos (sq_pos_of_pos hK) hU')]

end
end FourCycles.Source
