module

public import FourCycles.WeightClock
public import FourCycles.DoubleGraph

@[expose] public section

/-!
# Exponential-time comparison on physical trajectories

The two primitives in the normalized weight come from ordinary
integrals in physical time. In particular, no improper change of
variables at a section crossing or a turn is required.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- A portion of the tour between two successive crossings of the
section. The shift of the horizontal constant does not affect the
relation between divergence and the vertical velocity. -/
structure Wing (p : Params) (σ : ℝ) where
  side : σ = 1 ∨ σ = -1
  a : ℝ
  b : ℝ
  ab : a < b
  Y : ℝ → ℝ
  Q : ℝ → ℝ
  W : ℝ → ℝ
  upper : ∀ t ∈ Icc a b, 0 < Y t
  qcont : ContinuousOn Q (Icc a b)
  motion : ∀ t ∈ Icc a b, HasDerivAt Y (Q t) t
  factor : ∀ t ∈ Icc a b,
    HasDerivAt W (-((1+2*p.q)*Q t/Y t + p.h (Y t)) * W t) t
  positive : ∀ t ∈ Icc a b, 0 < W t
  starts : Y a = p.A
  ends : Y b = p.A
  outside : ∀ t ∈ Ioo a b, 0 < σ * (Y t - p.A)

namespace Wing
variable {p : Params} {σ : ℝ} (w : Wing p σ)

def V (t : ℝ) := scale p (w.Y t) * w.W t
def lower := min (w.V w.a) (w.V w.b)
def span := |w.V w.b - w.V w.a|
def clock (t : ℝ) := (w.V t - w.lower) / w.span
def c := w.lower / w.span

theorem pos (t : ℝ) (ht : t ∈ Icc w.a w.b) : 0 < w.V t :=
  mul_pos (Real.rpow_pos_of_pos (w.upper _ ht) _) (w.positive _ ht)

theorem rate (t : ℝ) (ht : t ∈ Icc w.a w.b) : HasDerivAt w.V (-p.h (w.Y t) * w.V t) t := by
  convert! ((scale_rate p (w.upper _ ht)).comp t (w.motion _ ht)).mul (w.factor _ ht) using 1
  simp only [V,Function.comp_apply]
  ring

theorem sign (t : ℝ) (ht : t ∈ Ioo w.a w.b) : 0 < σ * p.h (w.Y t) := by
  have ht' := w.upper _ (Ioo_subset_Icc_self ht)
  unfold Params.h
  rw [←mul_div_assoc,←mul_assoc]
  exact div_pos (mul_pos (w.outside _ ht) (by linarith)) ht'

theorem vdec (h : σ = 1) : StrictAntiOn w.V (Icc w.a w.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => (w.rate t ht).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  have hi := Ioo_subset_Icc_self ht
  rw [(w.rate _ hi).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by simpa [h] using w.sign _ ht)) (w.pos _ hi)

theorem vinc (h : σ = -1) : StrictMonoOn w.V (Icc w.a w.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (w.rate t ht).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  have hi := Ioo_subset_Icc_self ht
  rw [(w.rate _ hi).deriv]
  exact mul_pos (by simpa [h] using w.sign _ ht) (w.pos _ hi)

theorem mem_a : w.a ∈ Icc w.a w.b := ⟨le_rfl,w.ab.le⟩
theorem mem_b : w.b ∈ Icc w.a w.b := ⟨w.ab.le,le_rfl⟩

theorem lower_pos : 0 < w.lower := lt_min (w.pos _ w.mem_a) (w.pos _ w.mem_b)

theorem span_pos : 0 < w.span := by
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  rcases w.side with h|h
  · exact (w.vdec h w.mem_a w.mem_b w.ab).ne
  · exact (w.vinc h w.mem_a w.mem_b w.ab).ne'

theorem clock_dec (h : σ = 1) : StrictAntiOn w.clock (Icc w.a w.b) := fun _ ht _ hu he =>
  div_lt_div_of_pos_right (sub_lt_sub_right (w.vdec h ht hu he) _) w.span_pos

theorem clock_inc (h : σ = -1) : StrictMonoOn w.clock (Icc w.a w.b) := fun _ ht _ hu he =>
  div_lt_div_of_pos_right (sub_lt_sub_right (w.vinc h ht hu he) _) w.span_pos

theorem clock_rate (t : ℝ) (ht : t ∈ Icc w.a w.b) :
    HasDerivAt w.clock (-p.h (w.Y t) * w.V t / w.span) t :=
  ((w.rate _ ht).sub_const _).div_const _

theorem clock_ends_upper (h : σ = 1) :
    w.clock w.a = 1 ∧ w.clock w.b = 0 := by
  have he := w.vdec h w.mem_a w.mem_b w.ab
  simp [clock,lower,span,min_eq_right he.le,abs_of_neg (sub_neg.mpr he),(sub_pos.mpr he).ne']

theorem clock_ends_lower (h : σ = -1) :
    w.clock w.a = 0 ∧ w.clock w.b = 1 := by
  have he := w.vinc h w.mem_a w.mem_b w.ab
  simp [clock,lower,span,min_eq_left he.le,abs_of_pos (sub_pos.mpr he),(sub_pos.mpr he).ne']

def inverse : DoubleParams.Pullback w.clock w.a w.b 0 1 := Classical.choice (by
  have hc : ContinuousOn w.clock (Icc w.a w.b) := fun t ht => (w.clock_rate t ht).continuousAt.continuousWithinAt
  rcases w.side with h|h
  · exact DoubleParams.Pullback.of_anti w.ab.le hc (w.clock_dec h)
      (w.clock_ends_upper h).1 (w.clock_ends_upper h).2
  · exact DoubleParams.Pullback.of_mono w.ab.le hc (w.clock_inc h)
      (w.clock_ends_lower h).1 (w.clock_ends_lower h).2)

def time := w.inverse.x

theorem upper_end (h : σ = 1) : w.time 0 = w.b ∧ w.time 1 = w.a := by
  have he := w.clock_ends_upper h
  exact ⟨he.2 ▸ w.inverse.left _ w.mem_b,he.1 ▸ w.inverse.left _ w.mem_a⟩

theorem lower_end (h : σ = -1) : w.time 0 = w.a ∧ w.time 1 = w.b := by
  have he := w.clock_ends_lower h
  exact ⟨he.1 ▸ w.inverse.left _ w.mem_a,he.2 ▸ w.inverse.left _ w.mem_b⟩

theorem time_rate {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt w.time (-p.h (w.Y (w.time u)) * w.V (w.time u) / w.span)⁻¹ u := by
  have ht := w.inverse.interior hu
  have hx := Ioo_subset_Icc_self ht
  exact w.inverse.deriv hu (w.clock_rate _ hx)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul (w.sign _ ht).ne'))
      (w.pos _ hx).ne') w.span_pos.ne')

theorem square_rate (u : ℝ) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun s => (w.Y (w.time s)-p.A)^2)
      (-w.Q (w.time u) / (u+w.c) * (2*w.Y (w.time u)/(1+w.Y (w.time u)))) u := by
  have ht : w.time u ∈ Ioo w.a w.b := w.inverse.interior hu
  have hx := Ioo_subset_Icc_self ht
  have dy := (w.motion _ hx).comp u (w.time_rate hu)
  have e : u + w.c = w.V (w.time u) / w.span := by
    calc
      _ = w.clock (w.time u) + w.c := by rw [show w.clock (w.time u) = u from w.inverse.right _ (Ioo_subset_Icc_self hu)]
      _ = _ := by unfold clock c; ring
  have hy := w.upper _ hx
  have hh := right_ne_zero_of_mul (w.outside _ ht).ne'
  have hv := w.pos _ hx
  have hs := w.span_pos
  convert! (dy.sub_const p.A).pow 2 using 1
  rw [e]
  simp only [Params.h,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

lemma integral_cont {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun y => ∫ t in a..y, f t) (Icc a b) := by
  rw [←uIcc_of_le hab] at hc ⊢
  exact intervalIntegral.continuousOn_primitive_interval (hc.integrableOn_compact isCompact_uIcc)

private lemma integral_deriv {a b t : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (fun y => ∫ s in a..y, f s) (f t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact hc.mono (Icc_subset_Icc_right ht.2.le)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht
  · exact hc.continuousAt (Icc_mem_nhds ht.1 ht.2)

def n (t : ℝ) := w.W t * w.Y t * (1+w.Y t)
def d (t : ℝ) := w.W t * w.Q t
def J (t : ℝ) := w.W t * primitive p (w.Y t)
def N (t : ℝ) := (-σ / w.span) * (∫ s in w.a..t, w.n s)
def H (t : ℝ) := (-σ / w.span) * ((∫ s in w.a..t, w.d s) - w.J t)

theorem yc : ContinuousOn w.Y (Icc w.a w.b) := fun t ht => (w.motion t ht).continuousAt.continuousWithinAt
theorem wc : ContinuousOn w.W (Icc w.a w.b) := fun t ht => (w.factor t ht).continuousAt.continuousWithinAt
theorem nc : ContinuousOn w.n (Icc w.a w.b) := (w.wc.mul w.yc).mul (continuousOn_const.add w.yc)
theorem dc : ContinuousOn w.d (Icc w.a w.b) := w.wc.mul w.qcont

theorem j_rate (hp : p.admissible) (t : ℝ) (ht : t ∈ Icc w.a w.b) :
    HasDerivAt w.J (w.d t - w.W t * p.h (w.Y t) * primitive p (w.Y t)) t := by
  have hj := (primitive_deriv p hp.1 hp.2.1.1 (w.upper _ ht)).comp t (w.motion _ ht)
  convert! (w.factor _ ht).mul hj using 1
  simp only [Function.comp_apply,d]
  ring

theorem numerator_rate (u : ℝ) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (w.N ∘ w.time) (σ*pole p (w.Y (w.time u))) u := by
  have ht : w.time u ∈ Ioo w.a w.b := w.inverse.interior hu
  have hx := Ioo_subset_Icc_self ht
  have hn := (integral_deriv w.nc ht).const_mul (-σ / w.span)
  have hy := w.upper _ hx
  have hp := right_ne_zero_of_mul (w.outside _ ht).ne'
  have hw := w.positive _ hx
  have hs := w.span_pos
  have he : scale p (w.Y (w.time u)) * w.Y (w.time u)^(1-2*p.q) = w.Y (w.time u)^2 := by
    rw [scale,←Real.rpow_add hy,show 1+2*p.q+(1-2*p.q) = 2 by ring,Real.rpow_two]
  have hl : 0 < scale p (w.Y (w.time u)) := Real.rpow_pos_of_pos hy _
  convert! hn.comp u (w.time_rate hu) using 1
  unfold pole V Params.h n
  field_simp
  linear_combination σ * he

theorem denominator_rate (hp : p.admissible) (u : ℝ) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (w.H ∘ w.time) (σ*base p (w.Y (w.time u))) u := by
  have ht : w.time u ∈ Ioo w.a w.b := w.inverse.interior hu
  have hx := Ioo_subset_Icc_self ht
  have he := ((integral_deriv w.dc ht).sub (w.j_rate hp _ hx)).const_mul (-σ / w.span)
  have hv := w.positive _ hx
  have hs := w.span_pos
  have hh := right_ne_zero_of_mul (w.sign _ ht).ne'
  have hl : 0 < scale p (w.Y (w.time u)) := Real.rpow_pos_of_pos (w.upper _ hx) _
  convert! he.comp u (w.time_rate hu) using 1
  unfold base V
  field_simp
  ring

def stroke (hp : p.admissible) : Stroke p σ where
  c := w.c
  pos := div_pos w.lower_pos w.span_pos
  side := w.side
  Y := w.Y ∘ w.time
  Q := w.Q ∘ w.time
  N := w.N ∘ w.time
  H := w.H ∘ w.time
  ycont := w.yc.comp w.inverse.cont w.inverse.closed
  qcont := w.qcont.comp w.inverse.cont w.inverse.closed
  ncont := (continuousOn_const.mul (integral_cont w.ab.le w.nc)).comp w.inverse.cont w.inverse.closed
  hcont := by
    have hj : ContinuousOn w.J (Icc w.a w.b) := fun t ht => (w.j_rate hp t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul ((integral_cont w.ab.le w.dc).sub hj)).comp w.inverse.cont w.inverse.closed
  upper := fun t ht => w.upper _ (w.inverse.closed ht)
  starts := by
    rcases w.side with h|h
    · simpa [(w.upper_end h).1] using w.ends
    · simpa [(w.lower_end h).1] using w.starts
  ends := by
    rcases w.side with h|h
    · simpa [(w.upper_end h).2] using w.starts
    · simpa [(w.lower_end h).2] using w.ends
  outside := fun t ht => w.outside _ (w.inverse.interior ht)
  ordinate := w.square_rate
  num := w.numerator_rate
  den := w.denominator_rate hp

def numerator := (∫ t in w.a..w.b, w.n t) / w.span
def denominator := (∫ t in w.a..w.b, w.d t) / w.span

theorem values (hp : p.admissible) :
    (w.stroke hp).numerator = w.numerator ∧ (w.stroke hp).denominator = w.denominator := by
  have he : primitive p p.A = 0 := by simp [primitive,hp.1.ne']
  have ha : w.J w.a = 0 := by simp [J,w.starts,he]
  have hb : w.J w.b = 0 := by simp [J,w.ends,he]
  change w.N (w.time 1) - w.N (w.time 0) = _ ∧ w.H (w.time 1) - w.H (w.time 0) = _
  rcases w.side with h|h
  · obtain ⟨e₁,e₂⟩ := w.upper_end h
    simp [N,H,e₁,e₂,ha,hb,numerator,denominator,h,div_eq_mul_inv,mul_comm]
  · obtain ⟨e₁,e₂⟩ := w.lower_end h
    simp [N,H,e₁,e₂,ha,hb,numerator,denominator,h,div_eq_mul_inv,mul_comm]

theorem positive_values (hp : p.admissible) : 0 < w.numerator ∧ 0 < w.denominator := by
  rw [←(w.values hp).1,←(w.values hp).2]
  exact (w.stroke hp).positive hp

/-- Physical comparison data. The outer wing has a single turn. At
equal ordinates its descending velocity is more negative and its
ascending velocity more positive. -/
structure Nested (i o : Wing p σ) (s : ℝ) : Prop where
  turn : s ∈ Icc o.a o.b
  duration : o.c ≤ i.c
  out : ∀ t ∈ Icc o.a o.b, ∀ v ∈ Icc i.a i.b,
    0 ≤ σ*(t-s) → o.Y t = i.Y v → o.Q t ≤ 0 ∧ o.Q t < i.Q v
  back : ∀ t ∈ Icc o.a o.b, ∀ v ∈ Icc i.a i.b,
    σ*(t-s) ≤ 0 → o.Y t = i.Y v → 0 ≤ o.Q t ∧ i.Q v < o.Q t

variable {i o : Wing p σ} {s : ℝ} (u : Nested i o s)

private lemma orient {t v : ℝ} (ht : t ∈ Icc w.a w.b) (hv : v ∈ Icc w.a w.b)
    (h : w.clock t ≤ w.clock v) : 0 ≤ σ*(t-v) := by
  rcases w.side with e|e
  · have hl := le_of_not_gt (fun hx : t < v => h.not_gt (w.clock_dec e ht hv hx))
    simp only [e,one_mul,sub_nonneg]
    exact hl
  · have hl := le_of_not_gt (fun hx : v < t => h.not_gt (w.clock_inc e hv ht hx))
    simp only [e,neg_one_mul,neg_nonneg,sub_nonpos]
    exact hl

include u in
theorem Nested.stroke (hp : p.admissible) :
    (i.stroke hp).Nested (o.stroke hp) (o.clock s) := by
  refine ⟨u.duration,?_,?_⟩
  · intro t ht y hy hv he
    have hl := o.orient (o.inverse.closed ht) u.turn (by rwa [o.inverse.right _ ht])
    exact u.out _ (o.inverse.closed ht) _ (i.inverse.closed hy) hl he.symm
  · intro t ht y hy hv he
    have hl := o.orient u.turn (o.inverse.closed ht) (by rwa [o.inverse.right _ ht])
    exact u.back _ (o.inverse.closed ht) _ (i.inverse.closed hy) (by linarith) he.symm

include u in
theorem Nested.order (hp : p.admissible) :
    o.numerator < i.numerator ∧ i.denominator < o.denominator := by
  have h := (u.stroke hp).order hp
  rwa [(o.values hp).1,(o.values hp).2,(i.values hp).1,(i.values hp).2] at h

include u in
theorem Nested.improves (hp : p.admissible) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    i.denominator + (i.stroke hp).improvement r (o.c/i.c) < o.denominator := by
  have ha : 0 < i.c := (i.stroke hp).pos
  have hb : 0 < o.c := (o.stroke hp).pos
  have hc : o.c/i.c ∈ Ioc 0 1 := ⟨div_pos hb ha,(div_le_one ha).mpr u.duration⟩
  have hd : o.c ≤ (o.c/i.c)*i.c := by rw [div_mul_cancel₀ _ ha.ne']
  have he := (u.stroke hp).improves hp hc hd hr
  rwa [(i.values hp).2,(o.values hp).2] at he

end Wing

/-- A complete section tour split at the descending passage. -/
structure Wings (p : Params) where
  e : Wing p 1
  i : Wing p (-1)

namespace Wings

variable {p : Params} (v : Wings p)

def balance := v.i.span / v.e.span

theorem balance_pos : 0 < v.balance := div_pos v.i.span_pos v.e.span_pos

def bound (b c : ℝ) := (v.e.numerator + b*v.i.numerator) /
  (v.e.denominator + c + b*v.i.denominator)
def S := v.bound v.balance 0

def Nested (u v : Wings p) : Prop :=
  (∃ s, u.e.Nested v.e s) ∧ (∃ t, u.i.Nested v.i t)

variable {v} {u : Wings p}

theorem Nested.compare (h : u.Nested v) (hp : p.admissible) {c : ℝ}
    (hc : u.e.denominator + c < v.e.denominator)
    (hd : 0 < u.e.denominator + c + v.balance*u.i.denominator) : v.S < u.bound v.balance c := by
  obtain ⟨⟨s,he⟩,⟨t,hi⟩⟩ := h
  have hb := v.balance_pos
  have hm := add_lt_add (he.order hp).1 (mul_lt_mul_of_pos_left (hi.order hp).1 hb)
  have hn := add_lt_add hc (mul_lt_mul_of_pos_left (hi.order hp).2 hb)
  have ht := add_pos (v.e.positive_values hp).1 (mul_pos hb (v.i.positive_values hp).1)
  unfold S bound
  rw [add_zero]
  exact (div_lt_div_of_pos_left ht hd hn).trans (div_lt_div_of_pos_right hm hd)

theorem Nested.decrease (h : u.Nested v) (hp : p.admissible) (hb : v.balance = u.balance) :
    v.S < u.S := by
  obtain ⟨s,he⟩ := h.1
  change v.S < u.bound u.balance 0
  rw [←hb]
  apply h.compare hp
  · simpa using (he.order hp).2
  · rw [add_zero]
    exact add_pos (u.e.positive_values hp).2 (mul_pos v.balance_pos (u.i.positive_values hp).2)

private theorem compare_deriv {f g : ℝ → ℝ} {a b x : ℝ}
    (df : HasDerivAt f a x) (dg : HasDerivAt g b x) (he : f x = g x)
    (hv : ∀ᶠ y in 𝓝[>] x, f y ≤ g y) : a ≤ b := by
  by_contra! hn
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos
    ((df.sub dg).deriv.symm ▸ sub_pos.mpr hn) (show (f-g) x = 0 from sub_eq_zero.mpr he)
  obtain ⟨y,hy,hm,hg⟩ := (hv.and ((ht.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  rw [sign_pos (sub_pos.mpr hg),sign_eq_one_iff] at hm
  exact (sub_pos.mp (show 0 < f y-g y from hm)).not_ge hy

/-- If the relative weights of the two wings are stationary, a
first-order increase of the exterior duration implies a strict
first-order decrease of the physical moment. Only right-hand
comparisons are needed. -/
theorem falling_of_le (u : Wings p) (hp : p.admissible) {S c b : ℝ → ℝ} {x z d : ℝ}
    (hS : HasDerivAt S z x) (hc : HasDerivAt c d x) (hd : d < 0) (hb : HasDerivAt b 0 x)
    (es : S x = u.S) (ec : c x = u.e.c) (eb : b x = u.balance)
    (he : ∀ᶠ y in 𝓝[>] x, ∃ v : Wings p, u.Nested v ∧ S y = v.S ∧ v.e.c ≤ c y ∧ c y ≤ c x ∧ b y = v.balance) :
    z < 0 := by
  let w := u.e.stroke hp
  obtain ⟨r,hr,q,hq,h⟩ := w.improvement_rate hp
  let k := fun y => w.improvement r (c y/u.e.c)
  have hpos : 0 < u.e.c := w.pos
  have eq : c x/u.e.c = 1 := by rw [ec,div_self hpos.ne']
  have hk : HasDerivAt k (q*(d/u.e.c)) x := h.comp_of_eq x (hc.div_const _) eq.symm
  have hk' : 0 < q*(d/u.e.c) := mul_pos_of_neg_of_neg hq (div_neg_of_neg_of_pos hd hpos)
  have ek : k x = 0 := by simp [k,eq,Stroke.improvement_at_one]
  let N := fun y => u.e.numerator + b y*u.i.numerator
  let H := fun y => u.e.denominator + k y + b y*u.i.denominator
  have hp₁ := u.e.positive_values hp
  have hp₂ := u.i.positive_values hp
  have hn : 0 < N x := by unfold N; rw [eb]; exact add_pos hp₁.1 (mul_pos u.balance_pos hp₂.1)
  have hh : 0 < H x := by
    unfold H
    rw [eb,ek,add_zero]
    exact add_pos hp₁.2 (mul_pos u.balance_pos hp₂.2)
  have dN : HasDerivAt N 0 x := by
    simpa only [zero_mul] using (hb.mul_const u.i.numerator).const_add u.e.numerator
  have dH : HasDerivAt H (q*(d/u.e.c)) x := by
    simpa only [zero_mul,add_zero] using! (hk.const_add u.e.denominator).add (hb.mul_const u.i.denominator)
  have hz := dN.div dH hh.ne'
  simp only [zero_mul,zero_sub] at hz
  have hz' : -(N x * (q*(d/u.e.c))) / H x ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hn hk')) (sq_pos_of_pos hh)
  refine (compare_deriv hS hz ?_ ?_).trans_lt hz'
  · simp only [Pi.div_apply,N,H,eb,ek,es]
    rfl
  filter_upwards [he,(dH.continuousAt.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds] with y hy hy'
  obtain ⟨v,hv,hs,he,hc',he'⟩ := hy
  obtain ⟨s,ha⟩ := hv.1
  have h₁ : u.e.denominator + k y < v.e.denominator := by
    have ht : 0 < v.e.c := (v.e.stroke hp).pos
    have h₁ : c y/u.e.c ∈ Ioc 0 1 :=
      ⟨div_pos (ht.trans_le he) hpos,(div_le_one hpos).mpr (ec ▸ hc')⟩
    have h₂ : v.e.c ≤ c y/u.e.c*u.e.c := by rwa [div_mul_cancel₀ _ hpos.ne']
    have hi := (ha.stroke hp).improves hp h₁ h₂ hr
    rwa [(u.e.values hp).2,(v.e.values hp).2] at hi
  have h₂ : 0 < u.e.denominator + k y + v.balance*u.i.denominator := by rwa [←he']
  change S y ≤ u.bound (b y) (k y)
  rw [hs,he']
  exact (hv.compare hp h₁ h₂).le

theorem falling (u : Wings p) (hp : p.admissible) {S c b : ℝ → ℝ} {x z d : ℝ}
    (hS : HasDerivAt S z x) (hc : HasDerivAt c d x) (hd : d < 0) (hb : HasDerivAt b 0 x)
    (es : S x = u.S) (ec : c x = u.e.c) (eb : b x = u.balance)
    (he : ∀ᶠ y in 𝓝[>] x, ∃ v : Wings p, u.Nested v ∧ S y = v.S ∧ c y = v.e.c ∧ b y = v.balance) :
    z < 0 := by
  apply u.falling_of_le hp hS hc hd hb es ec eb
  filter_upwards [he] with y hy
  obtain ⟨v,hv,hs,hc,hb⟩ := hy
  obtain ⟨r,hr⟩ := hv.1
  exact ⟨v,hv,hs,hc.ge,by rw [hc,ec]; exact hr.duration,hb⟩

end Wings

end
end FourCycles.Variation
