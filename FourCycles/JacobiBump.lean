module

public import FourCycles.JacobiCircle

@[expose] public section

/-!
# The comparison clock for additional stationary points

A slower affine comparison before time six is accelerated after six.
Cooperative comparison is made on regular intervals, as the comparison
starts with a different singular turn limit.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response.Order Real
open scoped Topology

namespace Bump

private theorem first {x y : ℝ} {f : ℝ → ℝ} (h : ContinuousOn f (Icc x y)) (hx : 0 < f x)
    (hxy : x ≤ y) (hy : f y ≤ 0) :
    ∃ s ∈ Ioc x y, f s = 0 ∧ ∀ r ∈ Ico x s, 0 < f r := by
  let S := Icc x y ∩ f ⁻¹' Iic 0
  obtain ⟨s,hs,hm⟩ := (h.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0).exists_isLeast
    (show S.Nonempty from ⟨y,⟨hxy,le_rfl⟩,hy⟩)
  have hp : x < s := hs.1.1.lt_of_ne (by rintro rfl; exact hx.not_ge hs.2)
  obtain ⟨z,hz,hv⟩ := intermediate_value_Icc' hp.le (h.mono (Icc_subset_Icc_right hs.1.2)) ⟨hs.2,hx.le⟩
  have hd := hm ⟨⟨hz.1,hz.2.trans hs.1.2⟩,hv.le⟩
  rw [le_antisymm hz.2 hd] at hv
  refine ⟨s,⟨hp,hs.1.2⟩,hv,?_⟩
  intro r hr
  by_contra! hh
  exact hr.2.not_ge (hm ⟨⟨hr.1,hr.2.le.trans hs.1.2⟩,hh⟩)

private theorem hit {f g : ℝ → ℝ} {x t d e : ℝ} (hx : x < t) (hf : HasDerivAt f d t)
    (hg : HasDerivAt g e t) (hv : f t = g t) (hp : ∀ s ∈ Ico x t, f s < g s) : e ≤ d := by
  by_contra! hn
  have hh : deriv (f-g) t < 0 := by rw [(hf.sub hg).deriv]; exact sub_neg.mpr hn
  obtain ⟨s,hs,hr⟩ := ((falls hh).and (Ioo_mem_nhdsLT hx)).exists
  simp only [Pi.sub_apply,hv,sub_self,sub_pos] at hs
  exact hs.not_ge (hp s (Ioo_subset_Ico_self hr)).le

theorem strict_order {x y T : ℝ} (p : Response.Order.Curve T)
    {z a l : ℝ → ℝ} (hx : 0 < x) (hy : y < T) (hxy : x ≤ y)
    (hz : ∀ t ∈ Icc x y, z t ∈ Ioo (0:ℝ) 1)
    (hf : ∀ t ∈ Icc x y, HasDerivAt z (F (z t) (a t)) t)
    (hg : ∀ t ∈ Icc x y, HasDerivAt a (M (z t) (a t)+l t/4) t)
    (he : z x < p.z x ∧ a x < p.a x)
    (hi : ∀ t ∈ Ioc x y, l t < p.input t) : z y < p.z y ∧ a y < p.a y := by
  have hsub : Icc x y ⊆ Ioo 0 T := fun _ ht => ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩
  let u := fun t => min (p.z t-z t) (p.a t-a t)
  have h₂ : ContinuousOn u (Icc x y) :=
    (show ContinuousOn (p.z-z) (Icc x y) from fun t ht =>
      ((p.zda (hsub ht)).sub (hf t ht)).continuousAt.continuousWithinAt).inf
    (show ContinuousOn (p.a-a) (Icc x y) from fun t ht =>
      ((p.ad (hsub ht)).sub (hg t ht)).continuousAt.continuousWithinAt)
  have hh (s : ℝ) : 0 < u s ↔ z s < p.z s ∧ a s < p.a s := by simp [u]
  rw [←hh y]
  by_contra! h
  obtain ⟨t,ht,hv,hp⟩ := first h₂ ((hh _).mpr he) hxy h
  have h₁ := Ioc_subset_Icc_self ht
  have h₃ := hsub h₁
  have h₄ := hz _ h₁
  have h₅ := p.zmem _ (Ioo_subset_Ioc_self h₃)
  have hlu : z t ≤ p.z t := sub_nonneg.mp (hv.symm.trans_le (min_le_left _ _))
  have hlv : a t < p.a t := by
    refine lt_of_le_of_ne (sub_nonneg.mp (hv.symm.trans_le (min_le_right _ _))) ?_
    intro hval
    have huv := hit ht.1 (hg _ h₁) (p.ad h₃) hval (fun _ hs => ((hh _).mp (hp _ hs)).2)
    rw [hval] at huv
    linarith only [huv,(Mmono (p.a t)).monotoneOn h₄ h₅ hlu,hi _ ht]
  have hzu : z t = p.z t := by
    by_contra hn
    exact ((hh _).mpr ⟨hlu.lt_of_ne hn,hlv⟩).ne' hv
  have hu := hit ht.1 (hf _ h₁) (p.zda h₃) hzu (fun _ hs => ((hh _).mp (hp _ hs)).1)
  rw [hzu,F,F,V,V] at hu
  have hlt := sub_pos.mpr (pow_lt_one₀ h₅.1.le h₅.2 (by norm_num : 2 ≠ 0))
  nlinarith only [hu,mul_pos (mul_pos hlt h₅.1) (sub_pos.mpr hlv)]

end Bump

namespace Bump

def m (p : Reference) := Circle.m (p.response 0)

theorem zd (p : Reference) {t : ℝ} (ht : 0 < t) :
    HasDerivAt p.z ((1-(p.z t)^2)*m p t/2) t := by
  convert! p.zd ht using 1
  unfold m Circle.m
  change (1-p.z t^2)*(1-4*p.z t*p.σ t)/2 = _
  ring

theorem md (p : Reference) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (m p) (Circle.ode (p.z t) (m p t) p.l) t :=
  Circle.derivative (p.response (t+1)) ⟨ht,lt_add_one t⟩

theorem positive (p : Reference) (hi : 2/9 < p.l) {t : ℝ} (ht : 0 < t) : 1/3 < m p t :=
  Circle.above (p.response (t+1)) (fun _ _ => hi) _ ⟨ht,lt_add_one t⟩

theorem increasing (p : Reference) (hi : 2/9 < p.l) : StrictMonoOn p.z (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ ht => (zd p ht).continuousAt.continuousWithinAt)
  intro t ht
  have hp : 0 < t := interior_subset ht
  rw [(zd p hp).deriv]
  have hz := p.zmem hp
  have hv := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by norm_num : 2 ≠ 0))
  have hm := (show (0:ℝ)<1/3 by norm_num).trans (positive p hi hp)
  positivity

/-- The input cost of the rescaling (15.26). Here `u` is reciprocal imbalance. -/
def cost (l B b m u : ℝ) :=
  l+(1-B^2)*(1/4-l)+b*m*u-(1-B)*(1+B-4*B*m)*u^2/4

theorem rescale {z r l B b : ℝ} (hz : z ≠ 0) :
    b*r+B^2*Circle.ode z r l = Circle.ode z (B*r) (cost l B b r (1/z)) := by
  unfold Circle.ode cost
  field_simp
  ring

def aux (z r : ℝ → ℝ) (t : ℝ) := -(1-r t)/(4*z t) - j (z t)

theorem cooperative {z r : ℝ → ℝ} {l t : ℝ}
    (h : 0 < z t) (hz : HasDerivAt z ((1-z t^2)*r t/2) t)
    (hr : HasDerivAt r (Circle.ode (z t) (r t) l) t) :
    HasDerivAt z (F (z t) (aux z r t)) t ∧
      HasDerivAt (aux z r) (M (z t) (aux z r t)+l/4) t := by
  have hd : V (z t) (aux z r t) = (1-r t)/(4*z t) := by unfold V aux; ring
  have he : F (z t) (aux z r t) = (1-z t^2)*r t/2 := by
    rw [F,hd]
    field_simp
    ring
  refine ⟨he.symm ▸ hz,?_⟩
  convert! (((hr.const_sub 1).neg.div (hz.const_mul 4) (by positivity)).sub ((jd h).comp t hz)) using 1
  simp only [M,hd,he,Pi.neg_apply,Circle.ode]
  field_simp
  ring

/-- One smooth segment of the comparison clock. -/
structure Clock where
  y : ℝ → ℝ
  B : ℝ → ℝ
  b : ℝ
  first : ∀ t, HasDerivAt y (B t) t
  second : ∀ t, HasDerivAt B b t

namespace Clock

variable (w : Clock) (p : Reference)

def z := p.z ∘ w.y
def rate (s : ℝ) := w.B s*m p (w.y s)
def a := aux (w.z p) (w.rate p)
def input (s : ℝ) := cost p.l (w.B s) w.b (m p (w.y s)) (1/w.z p s)

theorem system {s : ℝ} (h : 0 < w.y s) :
    HasDerivAt (w.z p) (F (w.z p s) (w.a p s)) s ∧
    HasDerivAt (w.a p) (M (w.z p s) (w.a p s)+w.input p s/4) s := by
  have hz := (p.zmem h).1
  apply cooperative (z := w.z p) (r := w.rate p) (l := w.input p s) (t := s) hz
  · convert! (zd p h).comp s (w.first s) using 1
    simp only [z,rate,Function.comp_apply]
    ring
  · convert! (w.second s).mul ((md p h).comp s (w.first s)) using 1
    simp only [rate,input,z,Function.comp_apply,←rescale hz.ne']
    ring

theorem compare {T x y : ℝ} (q : Response.Order.Curve T) (hx : 0 < x) (hy : y < T) (hxy : x ≤ y)
    (hz : ∀ s ∈ Icc x y, 0 < w.y s)
    (he : w.z p x < q.z x ∧ w.a p x < q.a x)
    (hi : ∀ s ∈ Ioc x y, w.input p s < q.input s) : w.z p y < q.z y ∧ w.a p y < q.a y :=
  strict_order q hx hy hxy (fun _ hs => p.zmem (hz _ hs))
    (fun _ hs => (w.system p (hz _ hs)).1) (fun _ hs => (w.system p (hz _ hs)).2) he hi

end Clock

def early (d : ℝ) : Clock where
  y := fun t => t-d*t*(1-t/6)
  B := fun t => 1-d*(1-t/3)
  b := d/3
  first := by
    intro t
    have h := hasDerivAt_id t
    convert! h.sub ((h.const_mul d).mul ((h.div_const 6).const_sub 1)) using 1
    simp only [id_eq]
    ring
  second := by
    intro t
    convert! (((((hasDerivAt_id t).div_const 3).const_sub 1).const_mul d).const_sub 1) using 1
    ring

def late (d : ℝ) : Clock where
  y := fun t => t+d*(t-6)
  B := fun _ => 1+d
  b := 0
  first := by
    intro t
    convert! (hasDerivAt_id t).add (((hasDerivAt_id t).sub_const 6).const_mul d) using 1
    ring
  second := fun _ => hasDerivAt_const _ _

theorem match_six (d : ℝ) (p : Reference) : (early d).z p 6 = (late d).z p 6 ∧
    (early d).a p 6 = (late d).a p 6 := by
  norm_num [Clock.z,Clock.a,aux,Clock.rate,early,late]

end Bump


namespace Bump

variable {d T : ℝ} (hd : d ∈ Ioo (0:ℝ) (2/25))
include hd

theorem times {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 6) : (23/25)*t < (early d).y t ∧ (early d).y t ≤ t := by
  change (23/25)*t < t-d*t*(1-t/6) ∧ t-d*t*(1-t/6) ≤ t
  have hp := mul_pos hd.1 ht.1
  constructor
  · nlinarith only [mul_lt_mul_of_pos_right hd.2 ht.1,mul_pos hp ht.1]
  · linarith only [mul_nonneg hp.le (show 0 ≤ 1-t/6 by linarith only [ht.2])]

theorem times_pos {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 6) : 0 < (early d).y t :=
  (mul_pos (by norm_num) ht.1).trans (times hd ht).1

theorem times_late {t : ℝ} (ht : 6 < t) : t < (late d).y t :=
  lt_add_of_pos_right t (mul_pos hd.1 (sub_pos.mpr ht))

theorem limit_z (p : Reference) :
    Tendsto (fun t => (early d).z p t/t) (𝓝[>] 0) (𝓝 ((1-d)/6)) ∧
    Tendsto ((early d).rate p) (𝓝[>] 0) (𝓝 ((1-d)/3)) := by
  let w := early d
  have h₀ : w.y 0 = 0 := by simp [w,early]
  have hb : w.B 0 = 1-d := by simp [w,early]
  have hz : Tendsto w.y (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (w.first 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [h₀] at h
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<6 by norm_num)] with t ht
      exact times_pos hd (Ioo_subset_Ioc_self ht)
  have hi : Tendsto (fun t => w.y t/t) (𝓝[>] 0) (𝓝 (1-d)) := by
    simpa only [zero_add,h₀,sub_zero,smul_eq_mul,inv_mul_eq_div,hb] using
      (w.first 0).tendsto_slope_zero_right
  have hu := (p.zlim.comp hz).mul hi
  have hm := ((w.second 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
    ((Circle.start (p.response 0)).comp hz)
  rw [hb,mul_one_div] at hm
  rw [one_div_mul_eq_div] at hu
  refine ⟨hu.congr' ?_,hm⟩
  filter_upwards [hz.eventually self_mem_nhdsWithin] with t ht
  exact div_mul_div_cancel₀ (ne_of_gt ht)

theorem limit_a (p : Reference) :
    Tendsto (fun t => t*(early d).a p t) (𝓝[>] 0) (𝓝 (-(2+d)/(2*(1-d)))) := by
  obtain ⟨hz,hm⟩ := limit_z hd p
  have he : 1-d ≠ 0 := by linarith only [hd.2]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ : Tendsto ((early d).z p) (𝓝[>] 0) (𝓝 0) := by
    have h := hz.mul ht
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (ne_of_gt ht)
  have hj : Continuous j := (continuous_id.div_const 4).sub (continuous_mul_log.div_const 6)
  have hl := (((hm.const_sub 1).neg.div (hz.const_mul 4) (by positivity)).sub
    (ht.mul ((hj.tendsto 0).comp h₀)))
  have hh : -(1-(1-d)/3)/(4*((1-d)/6))-0*j 0 = -(2+d)/(2*(1-d)) := by
    field_simp
    ring
  rw [hh] at hl
  refine hl.congr' (.of_forall (fun t => ?_))
  simp only [Clock.a,aux,Function.comp_apply,Pi.div_apply]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem initial (p : Reference) (q : Response.Order.Curve T) :
    ∀ᶠ t in 𝓝[>] 0, (early d).z p t < q.z t ∧ (early d).a p t < q.a t := by
  have hlt : -(2+d)/(2*(1-d)) < -1 := by
    rw [div_lt_iff₀ (by linarith only [hd.2])]
    linarith only [hd.1]
  have h : Tendsto (fun t => t*q.a t) (𝓝[>] 0) (𝓝 (-1)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hh := (ht.mul q.a_lim).sub_const 1
    rw [zero_mul,zero_sub] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne := (show 0 < t from ht).ne'
    field_simp
    ring
  filter_upwards [self_mem_nhdsWithin,(limit_a hd p).eventually_lt h hlt,
    (limit_z hd p).1.eventually_lt q.zlim (by linarith only [hd.1])] with t ht h₁ h₂
  exact ⟨(div_lt_div_iff_of_pos_right ht).mp h₂,(mul_lt_mul_iff_right₀ ht).mp h₁⟩

end Bump

namespace Bump

def l (d : ℝ) := 6/25-d/10
def drift (t B c u r : ℝ) := (1-t/3)*(1+B)*c + r*u/3 - (1-t/3)*(1+B-4*B*r)*u^2/4

theorem input_eq {t d : ℝ} (p : Reference) : (early d).input p t =
    p.l + d*drift t ((early d).B t) (1/4-p.l) (1/(early d).z p t) (m p ((early d).y t)) := by
  simp only [Clock.input,cost,drift,early]
  ring

/-- Dimensionless estimates below and above the acceleration switch. -/
structure Trial (t B c u r : ℝ) : Prop where
  time : t ∈ Ioc (0:ℝ) 6
  speed : 0 < B
  small : t ≤ 3 → B ≤ 1
  large : 3 ≤ t → 1 ≤ B
  slope : c ∈ Ioo (0:ℝ) (2/100)
  lower : 6 ≤ t*u
  upper : t*u ≤ 66/10+t^2/18
  narrow : t ≤ 3 → r ≤ 34/100
  rate : r ∈ Icc (1/3:ℝ) (36/100)

namespace Trial

variable {t B c u r : ℝ} (h : Trial t B c u r)
include h

theorem u_pos : 0 < u := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.lower) h.time.1.le

theorem small_cost (ht : t ≤ 3) :
    (1-t/3)*(1+B)*c ≤ 4/100 ∧ 64/100 ≤ 1+B-4*B*r := by
  have hm := h.small ht
  have h₀ := h.speed
  have hx : (1-t/3)*(1+B) ≤ 2 := calc
    _ ≤ 1*(1+B) := mul_le_mul_of_nonneg_right (by linarith only [h.time.1]) (by linarith)
    _ ≤ 2 := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hx h.slope.1.le,h.slope.2]
  · linarith only [mul_le_mul_of_nonneg_left (h.narrow ht) h₀.le,hm]

theorem first (ht : t ≤ 22/10) : t^2*drift t B c u r < -576/100+28/10*t := by
  have hs : t ≤ 3 := by linarith only [ht]
  have hp := h.time.1
  have hu : 0 < t*u := mul_pos hp h.u_pos
  obtain ⟨h₁,h₂⟩ := h.small_cost hs
  have hw : t*u ≤ 69/10 := by nlinarith only [h.upper,pow_le_pow_left₀ hp.le ht 2]
  have ha : r*(t*u) ≤ (34/100)*(69/10) := mul_le_mul (h.narrow hs) hw hu.le (by norm_num)
  have hb : (64/100)*36 ≤ (1+B-4*B*r)*(t*u)^2 :=
    mul_le_mul h₂ (by nlinarith only [h.lower,sq_nonneg (t*u-6)]) (by norm_num) (by linarith only [h₂])
  unfold drift
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t),mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-t/3 by linarith only [hs]),
    mul_le_mul_of_nonneg_right ht hp.le,hp]

theorem middle (ht : 22/10 ≤ t) (hs : t ≤ 3) : drift t B c u r < 7/10 := by
  obtain ⟨h₁,h₂⟩ := h.small_cost hs
  have hu : u ≤ 4 := by
    nlinarith only [h.upper,mul_le_mul_of_nonneg_right ht h.u_pos.le,pow_le_pow_left₀ h.time.1.le hs 2]
  have hx := mul_nonneg (mul_nonneg (show 0 ≤ 1-t/3 by linarith only [hs])
    (show 0 ≤ 1+B-4*B*r by linarith only [h₂])) (sq_nonneg u)
  unfold drift
  linarith only [h₁,hx,mul_le_mul h.rate.2 hu h.u_pos.le (by norm_num)]

theorem big (ht : 3 ≤ t) : drift t B c u r < 7/10 := by
  have hu := h.u_pos
  have hp := h.time.1
  have h₁ : (1-t/3)*(1+B)*c ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht])
      (by linarith only [h.speed])) h.slope.1.le
  have h₂ : 1+B-4*B*r ≤ 2/3 := by linarith only [mul_le_mul_of_nonneg_left h.rate.1 h.speed.le, h.large ht]
  have h₃ : t*u ≤ 86/10 := by nlinarith only [h.upper,pow_le_pow_left₀ hp.le h.time.2 2]
  have h₄ : u ≤ 29/10 := by linarith only [h₃,mul_le_mul_of_nonneg_right ht hu.le]
  have h₅ : (t-3)*u^2 ≤ (86/10)^2/12 := by
    nlinarith only [mul_nonneg (sq_nonneg (t-6)) (sq_nonneg u),
      pow_le_pow_left₀ (mul_pos hp hu).le h₃ 2]
  have h₆ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg u))
  unfold drift
  linarith only [h₁,h₅,h₆,mul_le_mul h.rate.2 h₄ hu.le (by norm_num)]

end Trial

end Bump


namespace Bump

variable {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (2/25))
include hd

theorem slopes : 2/9 < l d ∧ l d < 6/25 := by unfold l; constructor <;> linarith only [hd.1,hd.2]

theorem trial (p : Reference) (hl : p.l = l d) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 6) :
    Trial t ((early d).B t) (1/4-p.l) (1/(early d).z p t) (m p ((early d).y t)) := by
  let y := (early d).y t
  have hp : 0 < y := times_pos hd ht
  obtain ⟨h₁,h₂⟩ := times hd ht
  change _ < y at h₁
  change y ≤ t at h₂
  have hu := Circle.reciprocal p ((slopes hd).1.le.trans_eq hl.symm) hp
  have hq : m p y < Circle.rate (Circle.v y) := Circle.comparison (p.response (y+1))
    (fun _ _ => hl.trans_lt (slopes hd).2) ⟨hp,lt_add_one y⟩
  have ht' := ht.1
  refine ⟨ht,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 0 < 1-d*(1-t/3)
    nlinarith only [hd.2,mul_pos hd.1 ht']
  · intro h
    change 1-d*(1-t/3) ≤ 1
    linarith only [mul_nonneg hd.1.le (show 0 ≤ 1-t/3 by linarith only [h])]
  · intro h
    change 1 ≤ 1-d*(1-t/3)
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd.1.le (show 1-t/3 ≤ 0 by linarith only [h])]
  · rw [hl,l]
    constructor <;> linarith only [hd.1,hd.2]
  · change 6 ≤ t*(1/p.z y)
    have h := (div_le_iff₀ hp).mp hu.1
    linarith only [h,mul_le_mul_of_nonneg_left h₂ (one_div_pos.mpr (p.zmem hp).1).le]
  · change t*(1/p.z y) ≤ _
    have ha : 6*t/y ≤ 66/10 := (div_le_iff₀ hp).mpr (by linarith only [h₁,ht'])
    calc
      _ ≤ t*(6/y+y/18) := mul_le_mul_of_nonneg_left hu.2 ht'.le
      _ = 6*t/y+t*y/18 := by ring
      _ ≤ _ := by linarith only [ha,mul_le_mul_of_nonneg_left h₂ ht'.le]
  · exact fun h => hq.le.trans (Circle.first ⟨hp,h₂.trans h⟩)
  · exact ⟨(positive p ((slopes hd).1.trans_eq hl.symm) hp).le,
      hq.le.trans (Circle.last ⟨hp,h₂.trans ht.2⟩).1⟩

theorem high : l d + d/10 < gamma (5+2*d) ∧ l d + 7*d/10 < gamma (5+2*d) + 16*d/(5+2*d)^2 := by
  let P := 5+2*d
  have hp : 5 < P := by unfold P; linarith only [hd.1]
  have hh : P < 129/25 := by unfold P; linarith only [hd.2]
  have hz : 0 < P := by linarith
  have h₁ : l d + d/10 < gamma P := by
    unfold gamma l
    field_simp
    nlinarith only [hp,sq_nonneg (P-5)]
  have h₂ : 6*d/10 ≤ 16*d/P^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hz)]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hh.le 2) hd.1.le,hd.1]
  exact ⟨h₁,by linarith only [h₁,h₂]⟩

/-- Duration and deficit bounds of Lemma 14.9. -/
def Deficit (d t u : ℝ) :=
  (u < gamma (5+2*d)+16*d/(5+2*d)^2 → t < 22/10) ∧
  (u < gamma (5+2*d) → t^2*(gamma (5+2*d)-u) < d*(5-14/10*t-6/10*t^2))

theorem gain {t u : ℝ} (h : Deficit d t u) (ht : 22/10 ≤ t) : l d + 7*d/10 < u :=
  (high hd).2.trans_le (le_of_not_gt fun hn => ht.not_gt (h.1 hn))

theorem early_input (p : Reference) (hl : p.l = l d) {t u : ℝ} (ht : t ∈ Ioc (0:ℝ) 6)
    (h : Deficit d t u) : (early d).input p t < u := by
  have htr := trial hd p hl ht
  rw [input_eq]
  rcases le_or_gt t (22/10) with hs | hs
  · have h₁ := mul_lt_mul_of_pos_left (htr.first hs) hd.1
    have h₂ := mul_lt_mul_of_pos_left (high hd).1 (sq_pos_of_pos ht.1)
    rw [← hl] at h₂
    rcases lt_or_ge u (gamma (5+2*d)) with hu | hu
    · have he := h.2 hu
      apply lt_of_mul_lt_mul_left (a := t^2) _ (sq_nonneg t)
      nlinarith only [h₁,h₂,he,hd.1,mul_nonneg hd.1.le (sq_nonneg (t-1))]
    · refine lt_of_lt_of_le ?_ hu
      apply lt_of_mul_lt_mul_left (a := t^2) _ (sq_nonneg t)
      have hz : -576/100+28/10*t-t^2/10 ≤ 0 := by nlinarith only [hs,sq_nonneg (t-22/10)]
      nlinarith only [h₁,h₂,mul_nonpos_of_nonneg_of_nonpos hd.1.le hz]
  · have hx := gain hd h hs.le
    rw [←hl] at hx
    rcases le_total t 3 with h' | h'
    · linarith only [mul_lt_mul_of_pos_left (htr.middle hs.le h') hd.1,hx]
    · linarith only [mul_lt_mul_of_pos_left (htr.big h') hd.1,hx]

theorem late_input (p : Reference) (hl : p.l = l d) {t u : ℝ} (ht : 6 < t)
    (h : Deficit d t u) : (late d).input p t < u := by
  have hh := gain hd h (by linarith only [ht])
  let y := (late d).y t
  let r := m p y
  let z := 1/p.z y
  have hy : 6 < y := ht.trans (times_late hd ht)
  have hp : 0 < y := by linarith
  have h₁ := (slopes hd).1.trans_eq hl.symm
  have hz : 0 < z := one_div_pos.mpr (p.zmem hp).1
  have hv : z ≤ 3/2 := by
    have h' := (increasing p h₁) (show (0:ℝ)<6 by norm_num) hp hy
    have hx := (Circle.reciprocal p h₁.le (t := 6) (by norm_num)).2
    exact (one_div_le_one_div_of_le (p.zmem (by norm_num)).1 h'.le).trans (hx.trans (by norm_num))
  have hr : 1/3 ≤ r := (positive p h₁ hp).le
  have hb : 0 < 1+d := by linarith only [hd.1]
  have h₂ : 1+(1+d)-4*(1+d)*r ≤ 2/3 := by
    linarith only [mul_le_mul_of_nonneg_left hr hb.le,hd.1]
  have h₃ : (1-(1+d)^2)*(1/4-p.l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith only [hd.1,sq_nonneg d]) (by rw [hl]; linarith only [(slopes hd).2])
  have h₄ : (1+(1+d)-4*(1+d)*r)*z^2 ≤ 3/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg z),pow_le_pow_left₀ hz.le hv 2]
  change cost p.l (1+d) 0 r z < u
  unfold cost
  rw [←hl] at hh
  linarith only [hh,h₃,mul_le_mul_of_nonneg_left h₄ hd.1.le,hd.1]

end Bump


namespace Bump

variable {d T : ℝ} (hd : d ∈ Ioo (0:ℝ) (2/25))

private theorem terminal {z y : ℝ → ℝ} {b : ℝ} (h : b < T)
    (hz : ContinuousWithinAt z (Ioc b T) T) (hy : ContinuousWithinAt y (Ioc b T) T)
    (he : ∀ s ∈ Ioo b T, z s ≤ y s) : z T ≤ y T := by
  have hl : 𝓝[<] T ≤ 𝓝[Ioc b T] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Eventually.mono (Ioo_mem_nhdsLT h) fun _ hs => Ioo_subset_Ioc_self hs))
  exact le_of_tendsto_of_tendsto (hz.mono_left hl) (hy.mono_left hl)
    (Eventually.mono (Ioo_mem_nhdsLT h) he)

include hd

theorem slower (p : Reference) (hp : p.l = l d) (q : Response.Order.Curve T)
    (hi : ∀ t ∈ Ioo 0 T, Deficit d t (q.input t)) (hT : 6 < T) : p.z T < q.z T := by
  have hpos : 0 < T := by linarith
  have he : (early d).z p 6 < q.z 6 ∧ (early d).a p 6 < q.a 6 := by
    obtain ⟨x,hx,hx'⟩ := ((initial hd p q).and (Ioo_mem_nhdsGT (show (0:ℝ)<6 by norm_num))).exists
    exact (early d).compare p q hx'.1 hT hx'.2.le
      (fun _ hy => times_pos hd ⟨hx'.1.trans_le hy.1,hy.2⟩) hx
      (fun _ hy => early_input hd p hp ⟨hx'.1.trans hy.1,hy.2⟩
        (hi _ ⟨hx'.1.trans hy.1,hy.2.trans_lt hT⟩))
  rw [(match_six d p).1,(match_six d p).2] at he
  have hs : ∀ t ∈ Ioo 6 T, (late d).z p t ≤ q.z t := by
    intro t ht
    refine ((late d).compare p q (by norm_num) ht.2 ht.1.le ?_ he ?_).1.le
    · intro x hx
      change 0 < x+d*(x-6)
      have h := mul_nonneg hd.1.le (sub_nonneg.mpr hx.1)
      linarith only [hx.1,h]
    · exact fun _ hy => late_input hd p hp hy.1 (hi _ ⟨by linarith only [hy.1],hy.2.trans_lt ht.2⟩)
  have hlast := times_late hd hT
  have hk := (late d).system p (hpos.trans hlast)
  have hv := terminal hT hk.1.continuousAt.continuousWithinAt
    ((q.zcont T ⟨hpos,le_rfl⟩).mono (Ioc_subset_Ioc_left (by norm_num))) hs
  exact ((increasing p ((slopes hd).1.trans_eq hp.symm)) hpos (hpos.trans hlast) hlast).trans_le hv

/-- Lemma 15.16. Both terminal imbalances come
from the same section speeds. -/
theorem duration (a b : Response.Order.Curve T) (hz : a.z T = b.z T)
    (hi : ∀ t ∈ Ioo 0 T, Deficit d t (a.input t)) (he : ∀ t ∈ Ioo 0 T, b.input t < l d) :
    T ≤ 6 := by
  by_contra! hn
  have hpos : 0 < T := by linarith
  have h₁ := slopes hd
  have h₂ : 1/4-l d < 1/4 := by linarith only [h₁.1]
  let p := Reference.ofDeficit (1/4-l d) h₂
  have hp : p.l = l d := by
    rw [show p.l = 1/4-(1/4-l d) from Reference.exact_slope h₂ (by linarith only [h₁.2])]
    ring
  have ha := slower hd p hp a hi hn
  have hb := terminal hpos (b.zcont T ⟨hpos,le_rfl⟩) (p.zd hpos).continuousAt.continuousWithinAt
    (fun t ht => (b.forward (p.response T) le_rfl ht (by simp)
      (fun s hs => (he s ⟨hs.1,hs.2.trans_lt ht.2⟩).le.trans_eq hp.symm)).1)
  exact (ha.trans_eq hz).not_ge hb

end Bump

namespace VisitData

variable {d3 : ℝ} (a : VisitData d3)

/-- Only the lower chart with additional stationary points can have an
outgoing stop strictly before the section. In that case these are the
estimate inputs from Lemma 14.9. -/
def Stationary : Prop :=
  (a.roots.leg (-1) (Or.inl rfl)).stop < 1/2 → 2/9 < a.e.C.a a.e.C.τ →
    ∃ d ∈ Ioo (0:ℝ) (2/25), a.e.C.a a.e.C.τ < Bump.l d ∧
      ∀ t ∈ Ioo 0 a.e.C.t, Bump.Deficit d t (a.vI.input t)

/-- The additional stationary points are impossible in the strictly
positive turn regime. This is the implication needed in `ProjectedPair`. -/
theorem stop_of_stationary (hb : a.Stationary) (hl : 1/128 ≤ a.e.δ)
    (hdec : ∀ t ∈ Ioo 0 a.e.C.t, deriv a.vI.u t ≤ 0) (hturn : a.e.J (1/2) < a.i.J (1/2)) :
    1/2 ≤ (a.roots.leg (-1) (Or.inl rfl)).stop := by
  by_contra! hn
  obtain ⟨sw,_⟩ := a.vI.orderSwitch a.vE a.ordered
  have hh := (a.vI.early a.vE sw a.launch a.finish hturn a.roots.exterior hl hdec).2.1
  unfold SingularFlight.δ at hh
  obtain ⟨d,hd,hs,hdef⟩ := hb hn (by linarith only [hh])
  have hz : a.vI.z a.e.C.t = a.vE.z a.e.C.t := by
    rw [Visits.z,Visits.z,a.vI.ends.1,a.vI.ends.2,a.vE.ends.1,a.vE.ends.2,a.launch,a.finish]
  have hT := Bump.duration hd a.vI.response a.vE.response hz hdef
    (fun t ht => (Visits.slope_max a.roots.exterior (a.vE.out_mem ht)).trans_lt hs)
  exact hturn.not_ge (Circle.short a.vI a.vE sw a.launch a.finish a.roots.exterior
    (hs.trans (Bump.slopes hd).2) hdec hT)

end VisitData

end FourCycles.Jacobi
