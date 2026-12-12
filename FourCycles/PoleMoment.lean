module

public import FourCycles.AdjacentProfiles

@[expose] public section

/-!
# Weighted means at two positive damping roots (§6)

A secant fit in the pole coordinate compares the interval mean
to its endpoint mean. The error factors exactly as the product
of two linear factors and a positive quadratic. Coalescing the
two interpolation nodes gives the lower bound at the active pole.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def poleMean (r x y : ℝ) := -p.k*(p.S y/(y-r)-p.S x/(x-r))/(p.S y-p.S x)

theorem pole_mean_eq {r x y : ℝ} (h : p.S x < p.S y) :
    p.poleMean r x y*(p.S y-p.S x) = -p.k*(p.S y/(y-r)-p.S x/(x-r)) :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

theorem pole_active (hq : p.q < 1) {r x y : ℝ} (hx : 0 < x) (hr : r ∈ Ioo x y) :
    p.poleMean r x y < -p.k/(y-r) := by
  have hk : 0 < p.k := sub_pos.mpr hq
  have hs : p.S x < p.S y := Real.rpow_lt_rpow hx.le (hr.1.trans hr.2) hk
  have hf := div_neg_of_pos_of_neg (p.S_pos hx) (sub_neg.mpr hr.1)
  have he := div_pos (p.S_pos hx) (sub_pos.mpr hr.2)
  apply (div_lt_iff₀ (sub_pos.mpr hs)).mpr
  simp only [div_eq_mul_inv] at hf he ⊢
  linarith only [mul_lt_mul_of_pos_left (hf.trans he) hk]

theorem above_active (hq : p.q < 1) {r x y v : ℝ} (hx : 0 < x) (hr : r ∈ Ioo x y)
    (hv : 0 < v) (h : v < r ∨ y ≤ v) : p.poleMean r x y < p.b r v := by
  have hk : 0 < p.k := sub_pos.mpr hq
  have ha := p.pole_active hq hx hr
  have hn : v ≠ r := by rcases h with h | h; exact h.ne; exact (hr.2.trans_le h).ne'
  have he : p.b r v = v/(v-r)^2-p.k/(v-r) := by unfold b k; field_simp [sub_ne_zero.mpr hn]; ring
  have hp : 0 < v/(v-r)^2 := div_pos hv (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  rw [he,neg_div] at *
  rcases h with h | h
  · linarith only [ha,hp,div_pos hk (sub_pos.mpr hr.2),div_neg_of_pos_of_neg hk (sub_neg.mpr h)]
  have hh := div_le_div_of_nonneg_left hk.le (sub_pos.mpr hr.2) (sub_le_sub_right h r)
  linarith only [ha,hp,hh]

theorem mean_gap (hp : p.regular) (hq : p.q < 1) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (h₁ : p.A x ≠ 0) (h₂ : p.A y ≠ 0) (hF : p.F x = p.F y) :
    p.k*(p.D y-p.D x)=(p.S y-p.S x)*(p.L+p.U*p.poleMean 1 x y+p.V*p.poleMean p.K x y) := by
  have hk : 0 < p.k := sub_pos.mpr hq
  have hs : p.S x < p.S y := Real.rpow_lt_rpow hx.le hxy hk
  rw [p.D_eq hp hx.ne' (p.away h₁).1 (p.away h₁).2,
      p.D_eq hp (hx.trans hxy).ne' (p.away h₂).1 (p.away h₂).2,hF]
  linear_combination -p.U*p.pole_mean_eq (r := 1) hs - p.V*p.pole_mean_eq (r := p.K) hs +
    (p.S y-p.S x)*(div_mul_cancel₀ p.L hk.ne')

/-- Algebra of the quartic secant in the adjacent pole coordinate. -/
structure PoleFit (p : DoubleParams) where
  r : ℝ
  α : ℝ
  c : ℝ
  a : ℝ
  b : ℝ
  hk : 1 < p.K
  rp : 0 < r
  ap : 0 < a
  al : a ≤ α
  ar : α ≤ b
  csign : 0 < c ∨ (1 < a ∧ -5/2 < c)

namespace PoleFit

variable {p} (w : PoleFit p)

def d := w.a+w.b+w.c
def n := w.α*(w.a+w.b)-w.a*w.b
def r₀ := w.α*w.a*w.b/w.n
def u := (p.k-w.a*w.b+w.d*(w.a+w.b)-w.d*w.r₀)/w.r
def v := (w.a*w.b*w.d-(w.a+w.b)*w.d*w.r₀)/(p.K-1)
def Q (z : ℝ) := z^2+w.d*(z+w.r₀)

theorem bp : 0 < w.b := (w.ap.trans_le w.al).trans_le w.ar
theorem np : 0 < w.n := by
  unfold n
  linarith only [mul_pos (w.ap.trans_le w.al) w.ap,mul_le_mul_of_nonneg_right w.al w.bp.le]

theorem rp₀ : 0 < w.r₀ :=
  div_pos (mul_pos (mul_pos (w.ap.trans_le w.al) w.ap) w.bp) w.np

theorem upper : w.r₀ ≤ w.b := by
  apply (div_le_iff₀ w.np).mpr
  unfold n
  linarith only [mul_le_mul_of_nonneg_right w.al (sq_nonneg w.b)]

theorem Q_pos {z : ℝ} (hz : 0 < z) (hu : 0 < w.c ∨ 1 ≤ z) : 0 < w.Q z := by
  have hr := w.rp₀
  unfold Q
  rcases le_or_gt 0 w.d with hd | hd
  · positivity
  have hc : ¬0 < w.c := by unfold d at hd; linarith only [hd,w.ap,w.bp]
  obtain ⟨ha,hh⟩ := w.csign.resolve_left hc
  have hz' := hu.resolve_left hc
  have hb := (ha.trans_le w.al).trans_le w.ar
  have hdc : w.b-3/2 < w.d := by unfold d; linarith
  linarith only [mul_le_mul_of_nonpos_left w.upper hd.le,
    mul_lt_mul_of_pos_right hdc (add_pos hz w.bp),
    mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ z+w.b-1/2 by linarith),
    mul_pos (sub_pos.mpr hb) (show 0 < w.b+1/2 by linarith)]

/-- The coordinate identities are the same in either orientation. -/
def Maps (s z : ℝ) : Prop :=
  w.r*p.b w.r s = z^2+w.c*z+p.k ∧ w.r*z^2*p.reach s = -(p.K-1)*(z-w.α)

theorem identity {s z : ℝ} (h : w.Maps s z) :
    w.r*z^2*(p.b w.r s-w.u-w.v*p.reach s)=(z-w.a)*(z-w.b)*w.Q z := by
  have hu := div_mul_cancel₀ (p.k-w.a*w.b+w.d*(w.a+w.b)-w.d*w.r₀) w.rp.ne'
  have hv := div_mul_cancel₀ (w.a*w.b*w.d-(w.a+w.b)*w.d*w.r₀) (sub_pos.mpr w.hk).ne'
  have hn := div_mul_cancel₀ (w.α*w.a*w.b) w.np.ne'
  change w.u * _ = _ at hu
  change w.v * _ = _ at hv
  change w.r₀ * _ = _ at hn
  unfold n at hn
  unfold Q
  have hh : w.d=w.a+w.b+w.c := rfl
  linear_combination z^2*h.1 - w.v*h.2 - z^2*hu + (z-w.α)*hv + w.d*hn -
    z^3*hh

theorem hits {s z : ℝ} (h : w.Maps s z) (he : z=w.a ∨ z=w.b) :
    p.b w.r s = w.u+w.v*p.reach s := by
  have hz : 0 < z := he.elim (fun h => h.symm ▸ w.ap) (fun h => h.symm ▸ w.bp)
  have hd := w.identity h
  have he' : (z-w.a)*(z-w.b) = 0 := he.elim (fun h => by simp [h]) (fun h => by simp [h])
  rw [he',zero_mul] at hd
  linarith only [(mul_eq_zero.mp hd).resolve_left (mul_pos w.rp (sq_pos_of_pos hz)).ne']

end PoleFit

theorem mean_test (hp : p.regular) (hq : p.q < 1) {x y r c m u v : ℝ} (hx : 0 < x)
    (hm : m ∈ Ioo x y) (hr : r ∉ Icc x y) (hF : p.F x = p.F y)
    (he : ∀ t ∈ Ioo x y, t ≠ m → 0 < c*(u+v*p.reach t-p.b r t)) :
    0 < c*(u-p.poleMean r x y) := by
  have hk : 0 < p.k := sub_pos.mpr hq
  have hxy := hm.1.trans hm.2
  have hs : p.S x < p.S y := Real.rpow_lt_rpow hx.le hxy hk
  let f := fun t => c*(p.S t/(t-r)+(u/p.k)*p.S t+v*p.F t)
  have hd (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt f (p.S t/t*(c*(u+v*p.reach t-p.b r t))) t := by
    have hh := hx.trans_le ht.1
    have hn : t-r ≠ 0 := sub_ne_zero.mpr (fun e => hr (e ▸ ht))
    have h := p.S_deriv hh
    convert! (((h.div ((hasDerivAt_id' t).sub_const r) hn).add (h.const_mul (u/p.k))).add
      ((p.F_deriv hp hh).const_mul v)).const_mul c using 1
    dsimp only [reach,b,Fd,A]
    field_simp
    unfold k
    ring
  have grow {a b : ℝ} (ha : x ≤ a) (hab : a < b) (hb : b ≤ y) (hn : m ∉ Ioo a b) : f a < f b := by
    have hh : StrictMonoOn f (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hd t ⟨ha.trans ht.1,ht.2.trans hb⟩).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t ht
      have hi : t ∈ Ioo x y := ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
      rw [(hd t (Ioo_subset_Icc_self hi)).deriv]
      exact mul_pos (div_pos (p.S_pos (hx.trans hi.1)) (hx.trans hi.1))
        (he t hi (fun e => hn (e ▸ ht)))
    exact hh ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hg := (grow le_rfl hm.1 hm.2.le (by simp)).trans (grow hm.1.le hm.2 le_rfl (by simp))
  have hEq : p.k*(f y-f x) = (p.S y-p.S x)*(c*(u-p.poleMean r x y)) := by
    unfold f
    rw [hF]
    linear_combination c*p.pole_mean_eq (r := r) hs + c*(p.S y-p.S x)*(div_mul_cancel₀ u hk.ne')
  exact pos_of_mul_pos_right (hEq ▸ mul_pos hk (sub_pos.mpr hg)) (sub_nonneg.mpr hs.le)

/-- A pair of integration endpoints straddles the active root m. -/
structure PoleChart (p : DoubleParams) (x y m r' : ℝ) extends PoleFit p where
  active : m ∈ Ioo x y
  xp : 0 < x
  away : r' ∉ Icc x y
  inactive : toPoleFit.r = r'
  z : ℝ → ℝ
  chart : ∀ s ∈ Icc x y, toPoleFit.Maps s (z s)
  endpoints : (z x=a ∧ z y=b) ∨ (z x=b ∧ z y=a)
  point : z m = α
  interior' : ∀ s ∈ Ioo x y, z s ∈ Ioo a b
  inj : ∀ s ∈ Ioo x y, s ≠ m → z s ≠ α

namespace PoleChart
variable {p} {x y m r : ℝ} (w : PoleChart p x y m r)

theorem pair_end : p.b r x = w.u+w.v*p.reach x ∧ p.b r y = w.u+w.v*p.reach y := by
  have hxy := w.active.1.trans w.active.2
  have hl := w.toPoleFit.hits (w.chart x ⟨le_rfl,hxy.le⟩)
    (w.endpoints.elim (fun h => .inl h.1) (fun h => .inr h.1))
  have hr := w.toPoleFit.hits (w.chart y ⟨hxy.le,le_rfl⟩)
    (w.endpoints.elim (fun h => .inr h.2) (fun h => .inl h.2))
  rw [w.inactive] at hl hr
  exact ⟨hl,hr⟩

theorem positive (s : ℝ) (hs : s ∈ Ioo x y) : 0 < w.z s ∧ (0 < w.c ∨ 1 ≤ w.z s) := by
  have h := (w.interior' s hs).1
  exact ⟨w.ap.trans h,w.csign.imp_right (fun h' => (h'.1.trans h).le)⟩

theorem upper (hp : p.regular) (hq : p.q < 1) (hf : p.F x = p.F y) : p.poleMean r x y < w.u := by
  have h := p.mean_test hp hq (c := 1) (u := w.u) (v := w.v) w.xp w.active w.away hf (by
    intro t ht _
    have hm := w.toPoleFit.identity (w.chart t (Ioo_subset_Icc_self ht))
    obtain ⟨h₁,h₂⟩ := w.interior' t ht
    obtain ⟨hz,hc⟩ := w.positive t ht
    have hh := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂))
      (w.toPoleFit.Q_pos hz hc)
    rw [←hm] at hh
    have he := neg_of_mul_neg_right hh (mul_nonneg w.rp.le (sq_nonneg _))
    rw [w.inactive] at he
    linarith only [he])
  simpa only [one_mul,sub_pos] using h

def tangent : PoleFit p :=
  ⟨w.toPoleFit.r,w.α,w.c,w.α,w.α,w.hk,w.rp,w.ap.trans_le w.al,le_rfl,le_rfl,
    w.csign.imp_right (fun h => ⟨h.1.trans_le w.al,h.2⟩)⟩

include w in
theorem lower (hp : p.regular) (hq : p.q < 1) (hf : p.F x = p.F y) :
    p.b r m < p.poleMean r x y := by
  let a := w.tangent
  have ha : a.r = r := w.inactive
  have hk : p.reach m = 0 := by
    have hm := (w.chart m (Ioo_subset_Icc_self w.active)).2
    rw [w.point,sub_self,mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (mul_pos w.rp (sq_pos_of_pos (w.ap.trans_le w.al))).ne'
  have he := a.hits (w.chart m (Ioo_subset_Icc_self w.active)) (.inl w.point)
  rw [ha,hk,mul_zero,add_zero] at he
  rw [he]
  have h := p.mean_test hp hq (c := -1) (u := a.u) (v := a.v) w.xp w.active w.away hf (by
    intro t ht hn
    have hm := a.identity (w.chart t (Ioo_subset_Icc_self ht))
    obtain ⟨hz,hc⟩ := w.positive t ht
    have hp : 0 < (w.z t-a.a)*(w.z t-a.b) :=
      mul_self_pos.mpr (sub_ne_zero.mpr (w.inj t ht hn))
    have hh := mul_pos hp (a.Q_pos hz hc)
    rw [←hm] at hh
    have he := pos_of_mul_pos_right hh (mul_nonneg a.rp.le (sq_nonneg _))
    rw [ha] at he
    linarith only [he])
  simpa only [neg_one_mul,neg_pos,sub_neg] using h

end PoleChart

def poleLow (hp : p.regular) (hq : p.q < 1) {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 1 p.K) :
    PoleChart p x y 1 p.K where
  r := p.K
  α := p.ZL 1
  c := 1+p.k
  a := p.ZL x
  b := p.ZL y
  hk := hp.1
  rp := zero_lt_one.trans hp.1
  ap := div_pos hx.1 (sub_pos.mpr (hx.2.trans hp.1))
  al := (p.ZL_incr hp.1 (hx.2.trans hp.1) hp.1 hx.2).le
  ar := (p.ZL_incr hp.1 hp.1 hy.2 hy.1).le
  csign := .inl (by unfold k; linarith)
  active := ⟨hx.2,hy.1⟩
  xp := hx.1
  away := fun h => hy.2.not_ge h.2
  inactive := rfl
  z := p.ZL
  chart := by
    intro s hs
    have h := hx.1.trans_le hs.1
    have h' := hs.2.trans_lt hy.2
    have h₁ := hp.1
    dsimp [PoleFit.Maps,b,ZL,reach,k]
    constructor <;> field_simp [(sub_neg.mpr h').ne,(sub_pos.mpr h').ne',(sub_pos.mpr h₁).ne'] <;> ring
  endpoints := .inl ⟨rfl,rfl⟩
  point := rfl
  interior' := fun s hs => ⟨p.ZL_incr hp.1 (hx.2.trans hp.1) (hs.2.trans hy.2) hs.1,
    p.ZL_incr hp.1 (hs.2.trans hy.2) hy.2 hs.2⟩
  inj := fun s hs h => fun e => h ((p.ZL_incr hp.1).injOn (hs.2.trans hy.2) hp.1 e)

def poleHigh (hp : p.regular) (hq : -(1/2) < p.q) {x y : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : p.K < y) :
    PoleChart p x y p.K 1 where
  r := 1
  α := ZH p.K
  c := -(1+p.k)
  a := ZH y
  b := ZH x
  hk := hp.1
  rp := zero_lt_one
  ap := zero_lt_one.trans (p.PH_outer hp hy).1
  al := (ZH_decr hp.1 (hp.1.trans hy) hy).le
  ar := (ZH_decr hx.1 hp.1 hx.2).le
  csign := .inr ⟨(p.PH_outer hp hy).1,by unfold k; linarith⟩
  active := ⟨hx.2,hy⟩
  xp := zero_lt_one.trans hx.1
  away := fun h => hx.1.not_ge h.1
  inactive := rfl
  z := ZH
  chart := by
    intro s hs
    have h := hx.1.trans_le hs.1
    have h₁ := hp.1
    dsimp [PoleFit.Maps,b,ZH,reach,k]
    constructor <;> field_simp [(sub_pos.mpr h).ne',(sub_pos.mpr h₁).ne'] <;> ring
  endpoints := .inr ⟨rfl,rfl⟩
  point := rfl
  interior' := fun s hs => ⟨ZH_decr (hx.1.trans hs.1) (hp.1.trans hy) hs.2,
    ZH_decr hx.1 (hx.1.trans hs.1) hs.1⟩
  inj := fun s hs h => fun e => h (ZH_decr.injOn (hx.1.trans hs.1) hp.1 e)

end FourCycles.DoubleParams
