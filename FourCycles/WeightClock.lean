module

public import FourCycles.ReturnVariation
public import FourCycles.FlightSlope

@[expose] public section

/-!
# Order on a wing in normalized exponential time

We compare the two integrals of Lemma 5.12 by parametrizing each
wing in the direction from the descending to the ascending passage.
The parameter is the fraction of the total increase of the weight
`y ^ (1 + 2q) w`. The squared distance from the section then has
a nonsingular derivative at both endpoints. Comparison uses just
the vertical speeds and the wing durations.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

private lemma gain {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < g t) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc _ (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab
  rw [interior_Icc]
  exact fun t ht => (hd t ht).deriv.symm ▸ hp t ht

private lemma upward {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (hd : ∀ t ∈ Ioc 0 b, HasDerivAt f (g t) t)
    (hzero : 0 ≤ f 0) (hp : ∀ t ∈ Icc 0 b, f t = 0 → 0 < g t) : 0 < f b := by
  have h₀ : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb.le⟩
  rcases hzero.lt_or_eq with hz|hz
  · have hs := (hc _ h₀).eventually (lt_mem_nhds hz)
    rw [eventually_nhdsWithin_iff] at hs
    obtain ⟨l,r,⟨hl,hr⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    obtain ⟨s,h₁,h₂⟩ := exists_between (lt_min hr hb)
    have hr' := h₂.trans_le (min_le_left r b)
    have hb' := h₂.trans_le (min_le_right r b)
    have hi := he ⟨hl.trans h₁,hr'⟩ ⟨h₁.le,hb'.le⟩
    have hv (t : ℝ) (ht : t ∈ Icc s b) := hd t ⟨h₁.trans_le ht.1,ht.2⟩
    exact Excursion.upcross hb' (fun t ht => (hv t ht).differentiableAt)
      (fun t ht he => (hv t ht).deriv.symm ▸ hp t ⟨h₁.le.trans ht.1,ht.2⟩ he) hi.le
  have hz := hz.symm
  have hs := (hg _ h₀).eventually (lt_mem_nhds (hp 0 h₀ hz))
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨l,r,⟨hl,hr⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨s,h₁,h₂⟩ := exists_between (lt_min hr hb)
  have hr' := h₂.trans_le (min_le_left r b)
  have hb' := h₂.trans_le (min_le_right r b)
  have hi : f 0 < f s := gain h₁ (hc.mono (Icc_subset_Icc_right hb'.le))
    (fun t ht => hd t ⟨ht.1,(ht.2.trans hb').le⟩)
    (fun t ht => he ⟨hl.trans ht.1,ht.2.trans hr'⟩ ⟨ht.1.le,(ht.2.trans hb').le⟩)
  rw [hz] at hi
  have hv (t : ℝ) (ht : t ∈ Icc s b) := hd t ⟨h₁.trans_le ht.1,ht.2⟩
  exact Excursion.upcross hb' (fun t ht => (hv t ht).differentiableAt)
    (fun t ht he => (hv t ht).deriv.symm ▸ hp t ⟨h₁.le.trans ht.1,ht.2⟩ he) hi.le

private lemma downward {f g : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (hc : ContinuousOn f (Icc a 1)) (hg : ContinuousOn g (Icc a 1))
    (hd : ∀ t ∈ Ico a 1, HasDerivAt f (g t) t)
    (hz : 0 ≤ f 1) (hp : ∀ t ∈ Icc a 1, f t = 0 → g t < 0) : 0 < f a := by
  have hv : MapsTo (fun t : ℝ => 1-t) (Icc 0 (1-a)) (Icc a 1) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have ht : Continuous (fun t : ℝ => 1-t) := by fun_prop
  have he := upward (sub_pos.mpr ha) (hc.comp ht.continuousOn hv) ((hg.comp ht.continuousOn hv).neg)
    (fun t ht => by
      have he := (hd (1-t) ⟨(hv ⟨ht.1.le,ht.2⟩).1,by linarith [ht.1]⟩).comp t
        ((hasDerivAt_id t).const_sub 1)
      simpa using he)
    (by simpa using hz) (fun t ht hu => neg_pos.mpr (hp _ (hv ht) hu))
  simpa using he

def scale (p : Params) (y : ℝ) := y ^ (1+2*p.q)
def base (p : Params) (y : ℝ) := primitive p y / scale p y

theorem scale_rate (p : Params) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (scale p) ((1+2*p.q)/y * scale p y) y := by
  have h := Real.hasDerivAt_rpow_const (p := 1+2*p.q) (Or.inl hy.ne')
  convert! h using 1
  simp only [Real.rpow_sub hy,Real.rpow_one,scale]
  ring

theorem base_rate {p : Params} (hp : p.admissible) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (base p) (scale p y)⁻¹ y := by
  have ht : scale p y ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  convert! (primitive_deriv p hp.1 hp.2.1.1 hy).div (scale_rate p hy) ht using 1
  field_simp
  ring

/-- A wing parametrized by normalized weight. N and H are primitives
of the numerator and horizontal integrands divided by the total gain. -/
structure Stroke (p : Params) (σ : ℝ) where
  c : ℝ
  pos : 0 < c
  side : σ = 1 ∨ σ = -1
  Y : ℝ → ℝ
  Q : ℝ → ℝ
  N : ℝ → ℝ
  H : ℝ → ℝ
  ycont : ContinuousOn Y (Icc 0 1)
  qcont : ContinuousOn Q (Icc 0 1)
  ncont : ContinuousOn N (Icc 0 1)
  hcont : ContinuousOn H (Icc 0 1)
  upper : ∀ t ∈ Icc 0 1, 0 < Y t
  starts : Y 0 = p.A
  ends : Y 1 = p.A
  outside : ∀ t ∈ Ioo 0 1, 0 < σ * (Y t - p.A)
  ordinate : ∀ t ∈ Ioo 0 1, HasDerivAt (fun s => (Y s-p.A)^2)
    (-Q t / (t+c) * (2*Y t/(1+Y t))) t
  num : ∀ t ∈ Ioo 0 1, HasDerivAt N (σ * pole p (Y t)) t
  den : ∀ t ∈ Ioo 0 1, HasDerivAt H (σ * base p (Y t)) t

namespace Stroke

variable {p : Params} {σ : ℝ} (w : Stroke p σ)

def deviation (t : ℝ) := σ * (w.Y t-p.A)
def square (t : ℝ) := (w.Y t-p.A)^2
def rate (t : ℝ) := -w.Q t / (t+w.c) * (2*w.Y t/(1+w.Y t))
def numerator := w.N 1 - w.N 0
def denominator := w.H 1 - w.H 0

theorem nonneg (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ w.deviation t := by
  rcases ht.1.eq_or_lt with he|hl
  · simp [deviation,←he,w.starts]
  rcases ht.2.eq_or_lt with he|hr
  · simp [deviation,he,w.ends]
  exact (w.outside t ⟨hl,hr⟩).le

theorem sq (t : ℝ) : (w.deviation t)^2 = w.square t := by
  rcases w.side with he|he <;> simp only [deviation,square,mul_pow,he,neg_one_sq,one_mul]

theorem scont : ContinuousOn w.square (Icc 0 1) := (w.ycont.sub continuousOn_const).pow 2

theorem rcont : ContinuousOn w.rate (Icc 0 1) :=
  (w.qcont.neg.div (continuousOn_id.add continuousOn_const)
    (fun _ ht => (add_pos_of_nonneg_of_pos ht.1 w.pos).ne')).mul
    ((continuousOn_const.mul w.ycont).div (continuousOn_const.add w.ycont)
      (fun t ht => (add_pos zero_lt_one (w.upper t ht)).ne'))

/-- Outward nesting on both branches and weak increase of duration.
At a matching height on the outgoing branch the outer vertical
velocity is strictly smaller. On the other branch it is larger. -/
structure Nested (i o : Stroke p σ) (s : ℝ) : Prop where
  duration : o.c ≤ i.c
  out : ∀ t ∈ Icc 0 1, ∀ v ∈ Icc 0 1, t ≤ s → i.Y v = o.Y t → o.Q t ≤ 0 ∧ o.Q t < i.Q v
  back : ∀ t ∈ Icc 0 1, ∀ v ∈ Icc 0 1, s ≤ t → i.Y v = o.Y t → 0 ≤ o.Q t ∧ i.Q v < o.Q t

variable {i o : Stroke p σ} {s t : ℝ} (u : Nested i o s)

variable {a : ℝ}

private theorem line_closed (ha : a ∈ Ioc 0 1) : MapsTo (fun t => a*t) (Icc 0 1) (Icc 0 1) :=
  fun _ ht => ⟨mul_nonneg ha.1.le ht.1,(mul_le_mul_of_nonneg_right ha.2 ht.1).trans (by simpa using ht.2)⟩

private theorem line_open (ha : a ∈ Ioc 0 1) : MapsTo (fun t => a*t) (Ioo 0 1) (Ioo 0 1) :=
  fun _ ht => ⟨mul_pos ha.1 ht.1,(mul_le_mul_of_nonneg_right ha.2 ht.1.le).trans_lt (by simpa using ht.2)⟩

private lemma matching (ht : t ∈ Icc 0 1) (hu : a*t ∈ Icc 0 1)
    (he : o.square (a*t) - i.square t = 0) : i.Y t = o.Y (a*t) := by
  have hz : i.deviation t = o.deviation (a*t) := by
    apply (sq_eq_sq₀ (i.nonneg _ ht) (o.nonneg _ hu)).mp
    rw [i.sq,o.sq]
    linarith
  unfold deviation at hz
  have hσ : σ ≠ 0 := by rcases i.side with h|h <;> simp [h]
  exact sub_left_injective (mul_left_cancel₀ hσ hz)

include u in
private lemma compare (ha : a ∈ Ioc 0 1) (hc : o.c ≤ a*i.c) (ht : t ∈ Icc 0 1)
    (he : o.square (a*t) - i.square t = 0) :
    (a*t ≤ s → i.rate t < o.rate (a*t)*a) ∧ (s ≤ a*t → o.rate (a*t)*a < i.rate t) := by
  have hu := line_closed ha ht
  have hy := matching ht hu he
  have hi : 0 < t+i.c := add_pos_of_nonneg_of_pos ht.1 i.pos
  have ho : 0 < t+o.c/a := add_pos_of_nonneg_of_pos ht.1 (div_pos o.pos ha.1)
  have hb : t+o.c/a ≤ t+i.c := by rw [add_le_add_iff_left,div_le_iff₀ ha.1,mul_comm]; exact hc
  have hm : 0 < 2*o.Y (a*t)/(1+o.Y (a*t)) := by have := o.upper _ hu; positivity
  have hr : o.rate (a*t)*a = -o.Q (a*t)/(t+o.c/a)*(2*o.Y (a*t)/(1+o.Y (a*t))) := by
    unfold rate
    have he := add_pos_of_nonneg_of_pos hu.1 o.pos
    have h₁ := ha.1
    field_simp
  rw [hr,rate,hy]
  constructor
  · intro hl
    obtain ⟨h₀,hq⟩ := u.out _ hu _ ht hl hy
    apply mul_lt_mul_of_pos_right _ hm
    exact (div_lt_div_of_pos_right (neg_lt_neg hq) hi).trans_le
      (div_le_div_of_nonneg_left (neg_nonneg.mpr h₀) ho hb)
  · intro hr
    obtain ⟨h₀,hq⟩ := u.back _ hu _ ht hr hy
    apply mul_lt_mul_of_pos_right _ hm
    rw [neg_div,neg_div,neg_lt_neg_iff]
    exact (div_lt_div_of_pos_right hq hi).trans_le (div_le_div_of_nonneg_left h₀ ho hb)

include u in
/-- The comparison still holds when outer time is compressed by a
factor at least equal to the ratio of the two clock constants. -/
theorem Nested.height_compressed (ha : a ∈ Ioc 0 1) (hb : o.c ≤ a*i.c) (ht : t ∈ Ioo 0 1) :
    i.deviation t < o.deviation (a*t) := by
  have hc' := line_closed ha
  have ht' := Ioo_subset_Icc_self ht
  apply (sq_lt_sq₀ (i.nonneg _ ht') (o.nonneg _ (hc' ht'))).mp
  rw [i.sq,o.sq,←sub_pos]
  let f := fun x => o.square (a*x) - i.square x
  let g := fun x => o.rate (a*x)*a - i.rate x
  have ht₁ : Continuous (fun x : ℝ => a*x) := by fun_prop
  have hc : ContinuousOn f (Icc 0 1) := (o.scont.comp ht₁.continuousOn hc').sub i.scont
  have hg : ContinuousOn g (Icc 0 1) := ((o.rcont.comp ht₁.continuousOn hc').mul continuousOn_const).sub i.rcont
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt f (g x) x := by
    have hr := (o.ordinate _ (line_open ha hx)).comp x ((hasDerivAt_id x).const_mul a)
    simp only [mul_one] at hr
    exact hr.sub (i.ordinate _ hx)
  rcases le_total (a*t) s with hl|hr
  · have sub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2.le
    exact upward (f := f) ht.1 (hc.mono sub) (hg.mono sub) (fun x hx => hd x ⟨hx.1,hx.2.trans_lt ht.2⟩)
      (by simp [f,square,i.starts,o.starts])
      (fun x hx he => sub_pos.mpr ((compare u ha hb (sub hx) he).1
        ((mul_le_mul_of_nonneg_left hx.2 ha.1.le).trans hl)))
  · have sub : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1.le
    exact downward (f := f) ht.2 (hc.mono sub) (hg.mono sub) (fun x hx => hd x ⟨ht.1.trans_le hx.1,hx.2⟩)
      (by simp [f,square,i.ends,sq_nonneg])
      (fun x hx he => sub_neg.mpr ((compare u ha hb (sub hx) he).2
        (hr.trans (mul_le_mul_of_nonneg_left hx.1 ha.1.le))))

include u in
theorem Nested.height (ht : t ∈ Ioo 0 1) : i.deviation t < o.deviation t := by
  simpa using u.height_compressed (a := 1) ⟨zero_lt_one,le_rfl⟩ (by simpa using u.duration) ht

private theorem scores {y z : ℝ} (hp : p.admissible) (hy : 0 < y) (hyz : y < z)
    (he : p.A ∉ Icc y z) : pole p z < pole p y ∧ base p y < base p z := by
  have pos (t : ℝ) (ht : t ∈ Icc y z) := hy.trans_le ht.1
  have ne (t : ℝ) (ht : t ∈ Icc y z) : t ≠ p.A := fun h => he (h ▸ ht)
  have dN (t : ℝ) (ht : t ∈ Icc y z) := (pole_deriv p (pos _ ht) (ne _ ht)).neg
  have dH (t : ℝ) (ht : t ∈ Icc y z) := base_rate hp (pos _ ht)
  constructor
  · have hx := gain hyz (fun t ht => (dN t ht).continuousAt.continuousWithinAt)
      (fun t ht => dN t (Ioo_subset_Icc_self ht))
      (fun t ht => neg_pos.mpr (kernel_neg p hp (hy.trans ht.1) (ne t (Ioo_subset_Icc_self ht))))
    exact neg_lt_neg_iff.mp hx
  · exact gain hyz (fun t ht => (dH t ht).continuousAt.continuousWithinAt)
      (fun t ht => dH t (Ioo_subset_Icc_self ht))
      (fun t ht => inv_pos.mpr (Real.rpow_pos_of_pos (hy.trans ht.1) _))

include u in
theorem Nested.compressed_scores (hp : p.admissible) (ha : a ∈ Ioc 0 1) (hb : o.c ≤ a*i.c) (ht : t ∈ Ioo 0 1) :
    σ*pole p (o.Y (a*t)) < σ*pole p (i.Y t) ∧ σ*base p (i.Y t) < σ*base p (o.Y (a*t)) := by
  have hd := u.height_compressed ha hb ht
  have hi := i.outside t ht
  unfold deviation at hd
  rcases i.side with e|e
  · simp only [e,one_mul,sub_pos,sub_lt_sub_iff_right] at hi hd ⊢
    exact Stroke.scores hp (i.upper t (Ioo_subset_Icc_self ht)) hd (fun h => hi.not_ge h.1)
  · simp only [e,neg_one_mul,neg_lt_neg_iff,sub_lt_sub_iff_right,neg_pos,sub_neg] at hi hd ⊢
    exact Stroke.scores hp (o.upper _ (line_closed ha (Ioo_subset_Icc_self ht))) hd (fun h => hi.not_ge h.2)

include u in
theorem Nested.scores (hp : p.admissible) (ht : t ∈ Ioo 0 1) :
    σ*pole p (o.Y t) < σ*pole p (i.Y t) ∧ σ*base p (i.Y t) < σ*base p (o.Y t) := by
  simpa using u.compressed_scores (a := 1) hp ⟨zero_lt_one,le_rfl⟩ (by simpa using u.duration) ht

include u in
/-- Strict sign with no integrability assumption on the pole. Continuity
of the two physical primitives at the ends of the wing suffices. -/
theorem Nested.order (hp : p.admissible) :
    o.numerator < i.numerator ∧ i.denominator < o.denominator := by
  have hn := gain zero_lt_one (i.ncont.sub o.ncont)
    (fun t ht => (i.num t ht).sub (o.num t ht))
    (fun t ht => sub_pos.mpr (u.scores hp ht).1)
  have hd := gain zero_lt_one (o.hcont.sub i.hcont)
    (fun t ht => (o.den t ht).sub (i.den t ht))
    (fun t ht => sub_pos.mpr (u.scores hp ht).2)
  unfold numerator denominator
  simp only [Pi.sub_apply] at hn hd
  constructor <;> linarith

theorem positive (hp : p.admissible) : 0 < w.numerator ∧ 0 < w.denominator := by
  have hs (t : ℝ) (ht : t ∈ Ioo 0 1) :
      0 < σ * pole p (w.Y t) ∧ 0 < σ * base p (w.Y t) := by
    have hz := w.outside t ht
    have hy := w.upper t (Ioo_subset_Icc_self ht)
    have ha : w.Y t ≠ p.A := by intro he; simp [he] at hz
    have hi := primitive_sign p hp.1 hp.2.1.1 hy ha
    have hd : 0 < σ * p.h (w.Y t) := by
      unfold Params.h
      rw [←mul_div_assoc,←mul_assoc]
      exact div_pos (mul_pos hz (by linarith)) hy
    constructor
    · unfold pole
      rw [mul_comm,div_mul_eq_mul_div, mul_div_assoc]
      exact mul_pos (Real.rpow_pos_of_pos hy _) ((div_pos_iff).mpr (mul_pos_iff.mp hz))
    · unfold base scale
      rw [←mul_div_assoc]
      apply div_pos _ (Real.rpow_pos_of_pos hy _)
      rcases mul_pos_iff.mp hd with h|h
      · exact mul_pos h.1 (pos_of_mul_pos_right hi h.2.le)
      · exact mul_pos_of_neg_of_neg h.1 (neg_of_mul_pos_right hi h.2.le)
  exact ⟨sub_pos.mpr (gain zero_lt_one w.ncont w.num (fun t ht => (hs t ht).1)),
    sub_pos.mpr (gain zero_lt_one w.hcont w.den (fun t ht => (hs t ht).2))⟩

/-- The comparison for compressed time on the first part of the
interval gives a quantitative lower bound for denominator growth. -/
def improvement (w : Stroke p σ) (r a : ℝ) := a * (w.H r - w.H 0) - (w.H (a*r) - w.H 0)

include u in
theorem Nested.improves (hp : p.admissible) (ha : a ∈ Ioc 0 1) (hb : o.c ≤ a*i.c)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    i.denominator + i.improvement r a < o.denominator := by
  have ht := line_open ha hr
  have sub₁ : Icc 0 r ⊆ Icc 0 1 := Icc_subset_Icc_right hr.2.le
  have sub₂ : Icc (a*r) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1.le
  let f := fun t => o.H (a*t) - i.H t*a
  have hc : Continuous (fun t : ℝ => a*t) := by fun_prop
  have hf : ContinuousOn f (Icc 0 1) :=
    (o.hcont.comp hc.continuousOn (line_closed ha)).sub (i.hcont.mul continuousOn_const)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt f (σ*base p (o.Y (a*t))*a-σ*base p (i.Y t)*a) t := by
    have hx : t ∈ Ioo 0 1 := ⟨ht.1,ht.2.trans hr.2⟩
    have hy := (o.den _ (line_open ha hx)).comp t ((hasDerivAt_id t).const_mul a)
    simp only [mul_one] at hy
    exact hy.sub ((i.den t hx).mul_const a)
  have h₁ := gain hr.1 (hf.mono sub₁) hd (fun t hx => sub_pos.mpr (mul_lt_mul_of_pos_right
    (u.compressed_scores hp ha hb ⟨hx.1,hx.2.trans hr.2⟩).2 ha.1))
  have hu (t : ℝ) (hx : t ∈ Ioo (a*r) 1) : t ∈ Ioo 0 1 := ⟨ht.1.trans hx.1,hx.2⟩
  have h₂ := gain ht.2 ((o.hcont.sub i.hcont).mono sub₂)
    (fun t hx => (o.den t (hu t hx)).sub (i.den t (hu t hx)))
    (fun t hx => sub_pos.mpr (u.scores hp (hu t hx)).2)
  unfold denominator improvement
  simp only [Pi.sub_apply] at h₂
  simp only [f,mul_zero] at h₁
  linarith

theorem improvement_at_one (r : ℝ) : w.improvement r 1 = 0 := by simp [improvement]

/-- Compression produces a gain of first order for some interior
rate. This avoids differentiating the singular clock at a turn. -/
theorem improvement_rate (hp : p.admissible) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ d, d < 0 ∧ HasDerivAt (w.improvement r) d 1 := by
  let h := fun t => σ * base p (w.Y t)
  have he : base p p.A = 0 := by simp [base,primitive,hp.1.ne']
  have h₀ : h 0 = 0 := by simp [h,w.starts,he]
  have h₁ : h 1 = 0 := by simp [h,w.ends,he]
  have hc : ContinuousOn h (Icc 0 1) := fun t ht =>
    continuousWithinAt_const.mul ((base_rate hp (w.upper t ht)).continuousAt.comp_continuousWithinAt
      (w.ycont t ht))
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hc
  have hy : 0 < h r := by
    obtain ⟨c,hh,hd⟩ := exists_hasDerivAt_eq_slope w.H h zero_lt_one w.hcont w.den
    have hg := hmax (Ioo_subset_Icc_self hh)
    have hpos := (w.positive hp).2
    unfold denominator at hpos
    simp only [sub_zero,div_one] at hd
    exact hpos.trans_le (hd ▸ hg)
  have hr' : r ∈ Ioo (0:ℝ) 1 :=
    ⟨hr.1.lt_of_ne (by intro e; rw [←e,h₀] at hy; exact lt_irrefl _ hy),
      hr.2.lt_of_ne (by intro e; rw [e,h₁] at hy; exact lt_irrefl _ hy)⟩
  have ev := (hc _ hz).eventually (gt_mem_nhds (h₀.symm ▸ hy))
  rw [eventually_nhdsWithin_iff] at ev
  obtain ⟨l,v,⟨hl,hv⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨k,hk,hm⟩ := exists_between (lt_min hv hr'.1)
  have hkr := hm.trans_le (min_le_right _ _)
  have hkv := hm.trans_le (min_le_left _ _)
  have test {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      ∃ t ∈ Ioo a b, w.H b-w.H a = h t*(b-a) := by
    obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope w.H h hab (w.hcont.mono (Icc_subset_Icc ha hb))
      (fun t ht => w.den t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)
    exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hab).ne').mp hd).symm⟩
  obtain ⟨t,ht,hg⟩ := test le_rfl (hkr.le.trans hr.2) hk
  obtain ⟨s,hs,hj⟩ := test hk.le hr.2 hkr
  have hlt : h t < h r := hu ⟨hl.trans ht.1,ht.2.trans hkv⟩ ⟨ht.1.le,ht.2.le.trans (hkr.le.trans hr.2)⟩
  have hle : h s ≤ h r := hmax ⟨hk.le.trans hs.1.le,hs.2.le.trans hr.2⟩
  refine ⟨r,hr',w.H r-w.H 0-h r*r,?_,?_⟩
  · linarith [mul_lt_mul_of_pos_right hlt hk,mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hkr.le)]
  · have dg := (w.den _ hr').comp_of_eq 1 ((hasDerivAt_id (1:ℝ)).mul_const r) (by simp)
    simpa only [one_mul] using!
      ((hasDerivAt_id (1:ℝ)).mul_const (w.H r-w.H 0)).sub (dg.sub_const (w.H 0))

end Stroke

end
end FourCycles.Variation
