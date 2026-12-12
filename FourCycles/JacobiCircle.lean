module

public import FourCycles.JacobiPair
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The comparison at affine slope 6/25

Lemma 15.15 follows from a maximum argument at the common
singular turn limit. The comparison of logarithmic derivatives
requires no fourth-order turn expansion.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response.Order Real
open scoped Topology

namespace Circle

variable {T : ℝ}

def m (p : Response.Order.Curve T) (t : ℝ) := 1-4*p.z t*p.σ t

def ode (z m l : ℝ) := ((4*l-1+m^2)*z^2+(1-m)*(1-3*m))/(4*z)

theorem derivative (p : Response.Order.Curve T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (m p) (ode (p.z t) (m p t) (p.input t)) t := by
  have hz := (p.zmem t (Ioo_subset_Ioc_self ht)).1.ne'
  convert! (((p.zd t ht).const_mul 4).mul (p.σd t ht)).const_sub 1 using 1
  unfold ode m
  field_simp
  ring

theorem start (p : Response.Order.Curve T) : Tendsto (m p) (𝓝[>] 0) (𝓝 (1/3)) := by
  convert! (p.zσ_lim.const_mul 4).const_sub 1 using 1
  · ext t
    unfold m
    ring
  · norm_num

theorem neg_from_turn {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ioo 0 T)) (hlim : Tendsto f (𝓝[>] 0) (𝓝 a)) (ha : a ≤ 0)
    (hd : ∀ t ∈ Ioo 0 T, 0 ≤ f t → deriv f t < 0) : ∀ t ∈ Ioo 0 T, f t < 0 := by
  intro t ht
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ := ((falls (hd t ht hn)).and (Ioo_mem_nhdsLT ht.1)).exists
  have hp : 0 < f s := hn.trans_lt hs
  let g := Function.update f 0 a
  have he : ∀ x, 0 < x → g x = f x := fun _ hx => Function.update_of_ne hx.ne' _ _
  have hgc : ContinuousOn g (Icc 0 t) :=
    Response.Order.extend (hc.mono fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩) hlim
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1.le) hgc
  have hv : g s ≤ g x := hmax (Ioo_subset_Icc_self hs')
  rw [he s hs'.1] at hv
  have hl : 0 < x := hx.1.lt_of_ne (by intro hh;rw [← hh] at hv; simp only [g,Function.update_self] at hv; linarith)
  rw [he x hl] at hv
  obtain ⟨y,hy,hy'⟩ := ((falls (hd x ⟨hl,hx.2.trans_lt ht.2⟩ (hp.le.trans hv))).and (Ioo_mem_nhdsLT hl)).exists
  have hh : g y ≤ g x := hmax (show y ∈ Icc 0 t from ⟨hy'.1.le,hy'.2.le.trans hx.2⟩)
  rw [he x hl,he y hy'.1] at hh
  exact hy.not_ge hh

theorem anti {x m n l : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (h : n ≤ m) (hh : m ≤ 1/2) :
    ode x m l ≤ ode x n l := by
  have hs : (x^2+3)*(m+n) ≤ 4 := by
    calc
      _ ≤ (x^2+3)*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 4 := by nlinarith only [pow_lt_one₀ hx.1.le hx.2 (by norm_num : 2 ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by exact mul_nonneg (by norm_num) hx.1.le)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)]

theorem below (p : Response.Order.Curve T) (h : ∀ t ∈ Ioo 0 T, p.input t ≤ 1/4) :
    ∀ t ∈ Ioo 0 T, m p t < 1/2 := by
  apply stays_below (fun _ ht => (derivative p ht).continuousAt.continuousWithinAt) (start p) (by norm_num)
  intro t ht he
  rw [(derivative p ht).deriv,he]
  have hz := p.zmem t (Ioo_subset_Ioc_self ht)
  refine div_neg_of_neg_of_pos ?_ (mul_pos (by norm_num) hz.1)
  nlinarith only [mul_le_mul_of_nonneg_right (h _ ht) (sq_nonneg (p.z t)),
    pow_lt_one₀ hz.1.le hz.2 (by norm_num : 2 ≠ 0)]

theorem above (p : Response.Order.Curve T) (h : ∀ t ∈ Ioo 0 T, 2/9 < p.input t) :
    ∀ t ∈ Ioo 0 T, 1/3 < m p t := by
  let f := fun t => 1/3-m p t
  have hc : ContinuousOn f (Ioo 0 T) :=
    fun _ ht => ((derivative p ht).const_sub (1/3)).continuousAt.continuousWithinAt
  have hp := neg_from_turn hc ((start p).const_sub (1/3)) (by norm_num) (by
    intro t ht hs
    have hz := p.zmem t (Ioo_subset_Ioc_self ht)
    have hh := anti (l := p.input t) hz (sub_nonneg.mp hs) (show (1/3:ℝ) ≤ 1/2 by norm_num)
    have hl : 0 < ode (p.z t) (1/3) (p.input t) := by
      refine div_pos ?_ (mul_pos (by norm_num) hz.1)
      nlinarith only [mul_lt_mul_of_pos_right (h t ht) (sq_pos_of_pos hz.1)]
    rw [show deriv f t = _ from ((derivative p ht).const_sub (1/3)).deriv]
    exact neg_neg_of_pos (hl.trans_le hh))
  exact fun _ ht => sub_neg.mp (hp _ ht)

end Circle


namespace Circle

variable {T : ℝ}

def affine : Reference := ⟨1/10,by norm_num,by norm_num⟩

theorem slope : affine.l = 6/25 := by norm_num [Reference.l,affine]

def v (t : ℝ) := exp (-t/5)
def speed (x : ℝ) := x^2*(2+x)/(1+2*x)
def rate (x : ℝ) := 2/5 - 3*x/(5*(2+x)*(1+2*x))

theorem speed_eq {t : ℝ} (ht : 0 < t) : affine.v t = speed (v t) := by
  let y := exp (t/10)
  have hp : 0 < y := exp_pos _
  have hA := (affine.apos ht).ne'
  have he : Reference.E t = y^5 := by
    unfold Reference.E y
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have hd : v t = (y^2)⁻¹ := by
    unfold v y
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    congr 1
    ring
  have hc : affine.C t = (y+y⁻¹)/2 := by
    unfold Reference.C
    rw [cosh_eq,Real.exp_neg,show affine.k*t = t/10 by unfold affine;ring]
  have hs : affine.S t = 5*(y-y⁻¹) := by
    unfold Reference.S
    rw [ite_eq_right (show affine.k ≠ 0 by norm_num [affine]),sinh_eq,Real.exp_neg,
      show affine.k*t = t/10 by unfold affine;ring]
    change (y-y⁻¹)/2/(1/10) = _
    ring
  have hv : 0 < v t := exp_pos _
  unfold Reference.v speed
  rw [div_eq_div_iff hA (by positivity),Reference.A,Reference.B,he,hd,hc,hs]
  field_simp
  ring

theorem rate_eq {t : ℝ} (ht : 0 < t) : m (affine.response T) t = rate (v t) := by
  have hu := affine.speed ht
  have hx := exp_pos (-t/5)
  change 0 < v t at hx
  have hv : HasDerivAt v (-v t/5) t := by
    convert! (((hasDerivAt_id t).neg.div_const 5).exp) using 1
    simp only [v,id_eq,Pi.neg_apply]
    ring
  have he : HasDerivAt affine.v (-rate (v t)*affine.v t) t := by
    have hd := ((hv.pow 2).mul (hv.const_add 2)).div ((hv.const_mul 2).const_add 1) (by positivity)
    have hm : affine.v =ᶠ[𝓝 t] speed ∘ v := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact speed_eq hs
    convert! hd.congr_of_eventuallyEq hm using 1
    rw [speed_eq ht,rate,speed]
    simp only [Pi.pow_apply,Pi.mul_apply]
    field_simp
    ring
  have ha := affine.apos ht
  have hb := affine.bpos ht
  have he' : HasDerivAt affine.v (-m (affine.response T) t*affine.v t) t := by
    convert! (affine.dB t).div (affine.dA t) ha.ne' using 1
    simp only [m,Reference.response,Reference.z,Reference.σ,Reference.a,Reference.h,Reference.v]
    field_simp
    ring
  exact neg_inj.mp (mul_right_cancel₀ hu.1.ne' (he'.unique he))

theorem rate_bounds {t : ℝ} (ht : 0 < t) : rate (v t) ∈ Ioo (1/3:ℝ) (2/5) := by
  have hp : 0 < v t := exp_pos _
  have hn : v t < 1 := exp_lt_one_iff.mpr (by linarith)
  unfold rate
  constructor
  · field_simp
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hn)]
  · exact sub_lt_self _ (by positivity)

end Circle


namespace Circle

variable {T : ℝ}

theorem mono_z {x y n : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hn : n ∈ Icc (1/3:ℝ) (2/5)) :
    ode x n (6/25) ≤ ode y n (6/25) := by
  have hy := hx.trans_le hxy
  have hp : 0 ≤ (4*(6/25)-1+n^2)*x*y - (1-n)*(1-3*n) := by
    have h₁ : 0 ≤ 4*(6/25)-1+n^2 := by nlinarith only [hn.1]
    have h₂ : 0 ≤ 1-n := by linarith only [hn.2]
    have h₃ : 1-3*n ≤ 0 := by linarith only [hn.1]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h₂ h₃).trans (by positivity))
  unfold ode
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hp]

theorem order (p : Response.Order.Curve T) (hi : ∀ t ∈ Ioo 0 T, p.input t < 6/25)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : p.z t ≤ affine.z t := by
  refine (p.forward (affine.response T) le_rfl ht (by simp) ?_).1
  intro s hs
  change p.input s ≤ affine.l
  rw [slope]
  exact (hi _ ⟨hs.1,hs.2.trans_lt ht.2⟩).le

/-- Whenever the gap is nonnegative the scalar equation drives it
strictly downward. This also handles an initial equality. -/
theorem comparison (p : Response.Order.Curve T) (hi : ∀ t ∈ Ioo 0 T, p.input t < 6/25)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : m p t < rate (v t) := by
  let q := affine.response T
  have hc : ContinuousOn (m p-m q) (Ioo 0 T) :=
    fun _ hx => ((derivative p hx).sub (derivative q hx)).continuousAt.continuousWithinAt
  have hn := neg_from_turn hc ((start p).sub (start q)) (by norm_num) (by
    intro x hx h
    rw [((derivative p hx).sub (derivative q hx)).deriv,sub_neg]
    have hz := p.zmem _ (Ioo_subset_Ioc_self hx)
    have hb := below p (fun _ hu => (hi _ hu).le.trans (by norm_num)) _ hx
    have he := anti (l := p.input x) hz (sub_nonneg.mp h) hb.le
    have hm : m q x ∈ Icc (1/3:ℝ) (2/5) := by
      rw [rate_eq hx.1]
      exact Ioo_subset_Icc_self (rate_bounds hx.1)
    have ho := mono_z hz.1 (order p hi hx) hm
    change _ < ode (affine.z x) (m q x) affine.l
    rw [slope]
    refine he.trans_lt ((show ode (p.z x) (m q x) (p.input x) < ode (p.z x) (m q x) (6/25) from ?_).trans_le ho)
    apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) hz.1)
    nlinarith only [mul_lt_mul_of_pos_right (hi _ hx) (sq_pos_of_pos hz.1)])
  exact (sub_neg.mp (hn _ ht)).trans_eq (rate_eq ht.1)

theorem rate_anti {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1) (hxy : x ≤ y) : rate y ≤ rate x := by
  have hp := hx.trans_le hxy
  have hz : 0 ≤ 1-x*y := by
    nlinarith only [mul_le_mul (hxy.trans hy) hy hp.le (by norm_num)]
  unfold rate
  rw [sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hz (sub_nonneg.mpr hxy)]

theorem speed_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : speed x ≤ speed y := by
  have hy := hx.trans_le hxy
  have hp : 0 ≤ (2*(x+y)+x^2+x*y+y^2+4*x*y+2*x*y*(x+y)) := by positivity
  unfold speed
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hp (sub_nonneg.mpr hxy)]

end Circle

namespace Circle

theorem v_six : 3/10 < v 6 := by
  have hp := Real.exp_pos 1
  have hm := pow_le_pow_left₀ hp.le Real.exp_one_lt_d9.le 6
  have hr : Real.exp (6/5)^5 = (Real.exp 1)^6 := by
    rw [← Real.exp_nat_mul,←Real.exp_nat_mul]
    norm_num
  have he : Real.exp (6/5) < 10/3 := by
    by_contra! hn
    have hi := pow_le_pow_left₀ (show (0:ℝ) ≤ 10/3 by norm_num) hn 5
    rw [hr] at hi
    norm_num at hi hm
    linarith only [hi,hm]
  unfold v
  rw [neg_div,Real.exp_neg]
  have h := one_div_lt_one_div_of_lt (Real.exp_pos _) he
  norm_num [one_div] at h
  exact h

theorem v_three : 1/2 < v 3 := by
  have he : v 3^2 = v 6 := by
    unfold v
    rw [←Real.exp_nat_mul]
    norm_num
  have hp : 0 < v 3 := Real.exp_pos _
  nlinarith only [v_six,he,hp]

theorem decreasing : Antitone v := fun x y h => Real.exp_le_exp.mpr (by linarith)

theorem first {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 3) : rate (v t) ≤ 34/100 := by
  have he : v t ≤ 1 := exp_le_one_iff.mpr (by linarith only [ht.1])
  exact (rate_anti (by norm_num) he (v_three.le.trans (decreasing ht.2))).trans (by norm_num [rate])

theorem last {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 6) : rate (v t) ≤ 36/100 ∧ 1/8 < affine.v t := by
  have he : v t ≤ 1 := exp_le_one_iff.mpr (by linarith only [ht.1])
  have hv := v_six.le.trans (decreasing ht.2)
  rw [speed_eq ht.1]
  exact ⟨(rate_anti (by norm_num) he hv).trans (by norm_num [rate]),
    (show (1/8:ℝ) < speed (3/10) by norm_num [speed]).trans_le (speed_mono (by norm_num) hv)⟩

variable {T tE tEE : ℝ} {i : SingularFlight tE tEE} (a : Visits i T)

theorem visit_m {t : ℝ} (ht : t ∈ Ioo 0 T) : m a.response t = a.m t := by
  obtain ⟨hp,hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  simp only [m,Visits.response,Visits.z,Visits.σ,Visits.L,Visits.m,Pi.add_apply]
  field_simp

/-- Lemma 15.15 for physical visits. -/
theorem bounds (hi : ∀ t ∈ Ioo 0 T, a.input t < 6/25) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    a.m t < rate (v t) ∧ (t ≤ 3 → a.m t < 34/100) ∧ (t ≤ 6 → a.m t < 36/100 ∧ 1/8 < a.u t) := by
  have hm := comparison a.response hi ht
  rw [visit_m a ht] at hm
  refine ⟨hm,fun h => hm.trans_le (first ⟨ht.1,h⟩),?_⟩
  intro h
  obtain ⟨hl,hr⟩ := last ⟨ht.1,h⟩
  refine ⟨hm.trans_le hl,hr.trans_le ?_⟩
  exact a.below_input affine (fun _ hs => (hi _ hs).le.trans_eq slope.symm) ht

end Circle

namespace Circle

variable {tE tiEE teEE T : ℝ} {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

theorem coefficient {u m : ℝ} (hu : u ∈ Ioo (1/8:ℝ) 1) (hm : m < 36/100) :
    (3+Cut.w u)*m < 1+Cut.w u := by
  have hh := sub_pos.mpr hu.2
  have he := mul_lt_mul_of_pos_left hm (show 0 < 3-2*u by linarith [hu.2])
  unfold Cut.w
  field_simp
  nlinarith only [he,hu.1]

/-- Lemma 15.16 in the positive-turn regime. -/
theorem short (sw : Cut.OneSwitch a.clock b.clock)
    (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t)
    (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r) (htop : e.C.a e.C.τ < 6/25)
    (hdec : ∀ t ∈ Ioo 0 T, deriv a.u t ≤ 0) (hT : T ≤ 6) :
    i.J (1/2) ≤ e.J (1/2) := by
  by_contra! hturn
  have hd : 1/128 ≤ e.δ := by unfold SingularFlight.δ; linarith
  have hh := a.early_incoming b sw h₀ h₁ hturn ext hd hdec
  have ht := a.terminal_match b h₀ h₁
  have hr := (one_lt_div (e.rate.pos (by norm_num))).mpr hturn
  have hf : b.F T < a.F T := (one_lt_div (b.F_pos ⟨b.duration_pos, le_rfl⟩)).mp (ht.2.symm ▸ hr)
  have hi : ∀ t ∈ Ioo 0 T, b.input t < 6/25 := fun _ ht => (Visits.slope_max ext (b.out_mem ht)).trans_lt htop
  have hc := Late.branch_cont a b b.clock.uCont (fun _ ht => b.ratio_mem ht)
  have hdrop : StrictAntiOn (Late.branch a b b.u) (Ioc 0 T) := by
    apply Cut.strictAnti_of_right_drop hc
    intro x hx
    have h := Ioo_subset_Ioc_self hx
    obtain ⟨hm,hu⟩ := (bounds b hi hx).2.2 (hx.2.le.trans hT)
    exact Late.branch_drop a b hx (b.ratio_mem h) (b.speed_deriv hx)
      (Or.inr (coefficient ⟨hu,(b.ratio_mem h).2⟩ hm)) le_rfl (Or.inl rfl) (sw.positive hf h)
  have hlast : T ∈ Ioc (0:ℝ) T := right_mem_Ioc.mpr b.duration_pos
  have hv : Late.branch a b b.u T ≤ 0 := by
    apply ge_of_tendsto (Late.branch_limit a b)
    exact Eventually.mono (Ioo_mem_nhdsGT b.duration_pos)
      fun _ hx => (hdrop (Ioo_subset_Ioc_self hx) hlast hx.2).le
  rw [Late.branch,a.terminal.2.1,b.terminal.2.1] at hv
  have hneg := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hf) (Real.exp_pos (-T)))
    (Late.d_neg (Late.w_pos (b.ratio_mem hlast)))
  linarith only [hv,hneg,hh]

end Circle


namespace Circle

private theorem nonneg {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (h₀ : f 0 = 0) (h : ∀ x, 0 < x → 0 ≤ g x) {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun _ _ => (hd _).continuousAt.continuousWithinAt) (fun _ _ => hd _)
  have hg := h y hy.1
  rwa [he,h₀,sub_zero,sub_zero,le_div_iff₀ hx,zero_mul] at hg

theorem hyperbolic {x : ℝ} (hx : 0 < x) :
    3*(sinh x-x) ≤ x*(cosh x-1) ∧ cosh x/sinh x ≤ 1/x+x/3 := by
  have h₁ : ∀ t : ℝ, 0 < t → 0 ≤ t*cosh t-sinh t := by
    intro t ht
    refine nonneg (f := fun z => z*cosh z-sinh z) (g := fun z => z*sinh z) ?_ (by simp)
      (fun _ h => mul_nonneg h.le (sinh_pos_iff.mpr h).le) ht
    intro z
    convert! ((hasDerivAt_id z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z) using 1
    simp only [id_eq]
    ring
  have h₂ : ∀ t : ℝ, 0 < t → 0 ≤ t*sinh t+2-2*cosh t := by
    intro t ht
    refine nonneg (f := fun z => z*sinh z+2-2*cosh z) ?_ (by simp) h₁ ht
    intro z
    convert! (((hasDerivAt_id z).mul (hasDerivAt_sinh z)).add_const 2).sub
      ((hasDerivAt_cosh z).const_mul 2) using 1
    simp only [id_eq]
    ring
  have h₃ : 0 ≤ x*(cosh x+2)-3*sinh x := by
    refine nonneg (f := fun z => z*(cosh z+2)-3*sinh z) ?_ (by simp) h₂ hx
    intro z
    convert! ((hasDerivAt_id z).mul ((hasDerivAt_cosh z).add_const 2)).sub
      ((hasDerivAt_sinh z).const_mul 3) using 1
    simp only [id_eq]
    ring
  have h₄ : 0 ≤ (3+x^2)*sinh x-3*x*cosh x := by
    refine nonneg (f := fun z => (3+z^2)*sinh z-3*z*cosh z) (g := fun z => z*(z*cosh z-sinh z))
      ?_ (by simp) (fun _ h => mul_nonneg h.le (h₁ _ h)) hx
    intro z
    convert! (((hasDerivAt_pow 2 z).const_add 3).mul (hasDerivAt_sinh z)).sub
      (((hasDerivAt_id z).const_mul 3).mul (hasDerivAt_cosh z)) using 1
    simp only [id_eq]
    ring
  refine ⟨by linarith only [h₃],?_⟩
  have hs := sinh_pos_iff.mpr hx
  field_simp
  linarith only [h₄]

theorem baseline {t : ℝ} (ht : 0 < t) :
    1/Reference.baseline.z t = cosh (t/6)/sinh (t/6) := by
  let q := Reference.baseline
  have ha := q.apos ht
  have hg := sub_pos.mpr (q.order ht)
  have hh := sinh_pos_iff.mpr (show 0 < t/6 by positivity)
  have hv : q.B t/q.A t = (exp (t/6)^2)⁻¹ := (Reference.baseline_eq ht).trans (Reference.base_square t)
  change 1/q.z t = _
  rw [Reference.z,one_div,inv_div,div_eq_div_iff hg.ne' hh.ne',sinh_eq,cosh_eq,exp_neg]
  field_simp at hv ⊢
  linear_combination 2*hv

theorem quarter {t : ℝ} (ht : 0 < t) : Reference.quarter.z t ≤ t/6 := by
  let q := Reference.quarter
  have he : q.A t+q.B t = 2*(cosh (t/2)-1) := by
    simp only [Reference.A,Reference.B,Reference.E,Reference.C,q,Reference.quarter,zero_mul,cosh_eq,exp_neg,exp_zero]
    ring
  have hh := (hyperbolic (show 0 < t/2 by positivity)).1
  rw [Reference.z,div_le_iff₀ (add_pos (q.apos ht) (q.bpos ht)),he,(Reference.quarter_eq t).2]
  linarith only [hh]

theorem reciprocal (p : Reference) (hl : 2/9 ≤ p.l) {t : ℝ} (ht : 0 < t) :
    6/t ≤ 1/p.z t ∧ 1/p.z t ≤ 6/t+t/18 := by
  let q := Reference.baseline
  let r := Reference.quarter
  have hp := (p.zmem ht).1
  have hq := (q.zmem ht).1
  have h₁ : q.l ≤ p.l := le_trans (by norm_num [q,Reference.baseline,Reference.l]) hl
  have h₂ : p.l ≤ r.l := by simp only [Reference.l,r,Reference.quarter]; nlinarith only [sq_nonneg p.k]
  have h : t ∈ Ioo 0 (t+1) := ⟨ht,lt_add_one t⟩
  have ha : q.z t ≤ p.z t :=
    ((q.response (t+1)).forward (p.response (t+1)) le_rfl h (by simp) (fun _ _ => h₁)).1
  have hb : p.z t ≤ r.z t :=
    ((p.response (t+1)).forward (r.response (t+1)) le_rfl h (by simp) (fun _ _ => h₂)).1
  constructor
  · rw [div_le_div_iff₀ ht hp]
    linarith only [hb.trans (quarter ht)]
  · refine (one_div_le_one_div_of_le hq ha).trans ?_
    rw [baseline ht]
    convert! (hyperbolic (show 0 < t/6 by positivity)).2 using 1
    ring

end Circle

end FourCycles.Jacobi
