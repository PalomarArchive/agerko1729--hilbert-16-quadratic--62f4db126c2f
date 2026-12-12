module

public import FourCycles.WeightedWing
public import FourCycles.ReturnVariation

@[expose] public section

/-!
# Strict order of return-map variations from excursion comparison

These statements reduce Lemma 5.12 to the geometry of the two
excursions and growth of the exterior duration. At a triple return
the terminal weight is stationary. The imbalance between the two
wings therefore has zero derivative even off the neutral locus.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory Restoration
open scoped Topology

noncomputable section

variable {p : Params} {b : ℝ} {h : Trajectory (shift p b)}

/-- A crossing of the section on the descending branch between
one exterior and one interior excursion. -/
structure Passages (h : Trajectory (shift p b)) (t : ℝ) : Prop where
  cross : t ∈ Ioo 0 h.T
  starts : h.y 0 = p.A
  hits : h.y t = p.A
  above : ∀ s ∈ Ioo 0 t, p.A < h.y s
  below : ∀ s ∈ Ioo t h.T, h.y s < p.A

namespace Passages

variable {t : ℝ} (u : Passages h t)

def wing (hp : (shift p b).admissible) {a c σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hac : a < c) (hr : Icc a c ⊆ Icc 0 h.T) (ha : h.y a = p.A) (hc : h.y c = p.A)
    (hw : ∀ s ∈ Ioo a c, 0 < σ * (h.y s-p.A)) : Wing p σ where
  side := hσ
  a := a
  b := c
  ab := hac
  Y := h.y
  Q := h.Q
  W := h.w
  upper := fun _ hx => h.upper _ (hr hx)
  qcont := fun s hs =>
    (Retention.field_rate (shift p b).field (h.solution s (hr hs))).continuousAt.snd.continuousWithinAt
  motion := fun _ hx => h.y_rate _ (hr hx)
  factor := fun s hs => by
    have hv := h.weight _ (hr hs)
    rw [h.trace_eq hp _ (hr hs)] at hv
    exact hv
  positive := fun _ hx => h.positive _ (hr hx)
  starts := ha
  ends := hc
  outside := hw

include u in
theorem ends : h.y h.T = p.A := by rw [Trajectory.y,h.closed]; exact u.starts

def wings (hp : (shift p b).admissible) : Wings p where
  e := wing hp (Or.inl rfl) u.cross.1 (Icc_subset_Icc_right u.cross.2.le) u.starts u.hits
    (fun s hs => by simpa using u.above s hs)
  i := wing hp (Or.inr rfl) u.cross.2 (Icc_subset_Icc_left u.cross.1.le) u.hits u.ends
    (fun s hs => by simpa using u.below s hs)

variable (hp : (shift p b).admissible)

theorem values :
    (u.wings hp).e.V (u.wings hp).e.a = scale p p.A ∧
    (u.wings hp).e.V (u.wings hp).e.b = scale p p.A * h.w t ∧
    (u.wings hp).i.V (u.wings hp).i.a = scale p p.A * h.w t ∧
    (u.wings hp).i.V (u.wings hp).i.b = scale p p.A * h.w h.T := by
  simp only [wings,wing,Wing.V,u.starts,u.hits,u.ends,h.start,mul_one,and_self]

include u hp in
theorem mid : h.w t < 1 ∧ h.w t < h.w h.T := by
  let e := (u.wings hp).e
  let i := (u.wings hp).i
  have ha := e.vdec rfl e.mem_a e.mem_b e.ab
  have hb := i.vinc rfl i.mem_a i.mem_b i.ab
  obtain ⟨h₁,h₂,h₃,h₄⟩ := u.values hp
  dsimp only [e] at ha
  dsimp only [i] at hb
  rw [h₁,h₂] at ha
  rw [h₃,h₄] at hb
  have hs : 0 < scale p p.A := Real.rpow_pos_of_pos hp.1 _
  constructor
  · apply lt_of_mul_lt_mul_left _ hs.le
    simpa using ha
  · exact lt_of_mul_lt_mul_left hb hs.le

theorem constants :
    (u.wings hp).balance = (h.w h.T - h.w t)/(1-h.w t) ∧
    (u.wings hp).e.c = h.w t/(1-h.w t) ∧
    (u.wings hp).i.c = h.w t/(h.w h.T - h.w t) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := u.values hp
  obtain ⟨ha,hb⟩ := u.mid hp
  have hs : 0 < scale p p.A := Real.rpow_pos_of_pos hp.1 _
  have he : scale p p.A * h.w t < scale p p.A := by simpa using mul_lt_mul_of_pos_left ha hs
  have hi := mul_lt_mul_of_pos_left hb hs
  simp only [Wings.balance,Wing.c,Wing.lower,Wing.span,h₁,h₂,h₃,h₄,
    min_eq_right he.le,min_eq_left hi.le,abs_of_pos (sub_pos.mpr hi),abs_of_neg (sub_neg.mpr he),
    neg_sub]
  rw [←mul_sub]
  rw [show scale p p.A - scale p p.A * h.w t = scale p p.A * (1-h.w t) by ring]
  simp [mul_div_mul_left _ _ hs.ne']

theorem moment : (u.wings hp).S = h.S := by
  let e := (u.wings hp).e
  let i := (u.wings hp).i
  have join (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 h.T)) :
      (∫ x in 0..t, f x) + (∫ x in t..h.T, f x) = ∫ x in 0..h.T, f x := by
    apply intervalIntegral.integral_add_adjacent_intervals <;> apply ContinuousOn.intervalIntegrable
    · rw [uIcc_of_le u.cross.1.le]
      exact hc.mono (Icc_subset_Icc_right u.cross.2.le)
    · rw [uIcc_of_le u.cross.2.le]
      exact hc.mono (Icc_subset_Icc_left u.cross.1.le)
  have he := e.span_pos.ne'
  have hi := i.span_pos.ne'
  have ee (a b : ℝ) : a/e.span + (i.span/e.span)*(b/i.span) = (a+b)/e.span := by field_simp
  have en : e.numerator + i.span/e.span*i.numerator = h.numerator/e.span := by
    rw [Wing.numerator,Wing.numerator,ee]
    exact congrArg (fun x => x/e.span) (join _ h.continuous_num)
  have ed : e.denominator + i.span/e.span*i.denominator = h.horizontal/e.span := by
    rw [Wing.denominator,Wing.denominator,ee]
    exact congrArg (fun x => x/e.span) (join _ h.continuous_Q)
  change (e.numerator+i.span/e.span*i.numerator)/(e.denominator+0+i.span/e.span*i.denominator) = _
  rw [add_zero,en,ed,div_div_div_cancel_right₀ he]
  rfl

theorem neutral (hw : h.w h.T = 1) :
    (u.wings hp).balance = 1 ∧ (u.wings hp).i.c = (u.wings hp).e.c := by
  have he := u.constants hp
  rw [hw,div_self (sub_pos.mpr (u.mid hp).1).ne'] at he
  exact ⟨he.1,he.2.2.trans he.2.1.symm⟩

end Passages

variable {d : ℝ} {k : Trajectory (shift p d)}

/-- Unimodality of the upper and lower excursions in physical time. -/
structure Turns (k : Trajectory (shift p d)) (t : ℝ) where
  e : ℝ
  i : ℝ
  ext : e ∈ Icc 0 t
  int : i ∈ Icc t k.T
  first : ∀ s ∈ Icc 0 e, 0 ≤ k.Q s
  middle : ∀ s ∈ Icc e i, k.Q s ≤ 0
  last : ∀ s ∈ Icc i k.T, 0 ≤ k.Q s

/-- At a common ordinate the outer point is farther out in the
direction of its vertical velocity. -/
def Faster (h : Trajectory (shift p b)) (k : Trajectory (shift p d)) : Prop :=
  ∀ s ∈ Icc 0 h.T, ∀ t ∈ Icc 0 k.T, h.y s = k.y t → 0 < k.Q t * (k.Q t - h.Q s)

namespace Passages

variable {t s : ℝ} (u : Passages h t) (v : Passages k s)
  (hp : (shift p b).admissible) (hq : (shift p d).admissible)

theorem nested (a : Turns k s) (hf : Faster h k)
    (he : (v.wings hq).e.c ≤ (u.wings hp).e.c) (hi : (v.wings hq).i.c ≤ (u.wings hp).i.c) :
    (u.wings hp).Nested (v.wings hq) := by
  have up (x y : ℝ) (hx : x ∈ Icc 0 k.T) (hy : y ∈ Icc 0 h.T)
      (hz : k.y x = h.y y) (hw : 0 ≤ k.Q x) : 0 ≤ k.Q x ∧ h.Q y < k.Q x :=
    ⟨hw,sub_pos.mp (pos_of_mul_pos_right (hf y hy x hx hz.symm) hw)⟩
  have dn (x y : ℝ) (hx : x ∈ Icc 0 k.T) (hy : y ∈ Icc 0 h.T)
      (hz : k.y x = h.y y) (hw : k.Q x ≤ 0) : k.Q x ≤ 0 ∧ k.Q x < h.Q y :=
    ⟨hw,sub_neg.mp (neg_of_mul_pos_right (hf y hy x hx hz.symm) hw)⟩
  have eu : Icc 0 t ⊆ Icc 0 h.T := Icc_subset_Icc_right u.cross.2.le
  have iu : Icc t h.T ⊆ Icc 0 h.T := Icc_subset_Icc_left u.cross.1.le
  have ev : Icc 0 s ⊆ Icc 0 k.T := Icc_subset_Icc_right v.cross.2.le
  have iv : Icc s k.T ⊆ Icc 0 k.T := Icc_subset_Icc_left v.cross.1.le
  refine ⟨⟨a.e,a.ext,he,?_,?_⟩,⟨a.i,a.int,hi,?_,?_⟩⟩
  · intro x hx y hy hw hz
    exact dn x y (ev hx) (eu hy) hz (a.middle x ⟨by linarith,hx.2.trans a.int.1⟩)
  · intro x hx y hy hw hz
    exact up x y (ev hx) (eu hy) hz (a.first x ⟨hx.1,by linarith⟩)
  · intro x hx y hy hw hz
    exact dn x y (iv hx) (iu hy) hz (a.middle x ⟨a.ext.2.trans hx.1,by linarith⟩)
  · intro x hx y hy hw hz
    exact up x y (iv hx) (iu hy) hz (a.last x ⟨by linarith,hx.2⟩)

include u v hp hq in
theorem order (ha : p.admissible) (a : Turns k s) (hf : Faster h k)
    (hh : h.w h.T = 1) (hk : k.w k.T = 1) (hw : k.w s ≤ h.w t) : k.S < h.S := by
  have he : (v.wings hq).e.c ≤ (u.wings hp).e.c := by
    rw [(u.constants hp).2.1,(v.constants hq).2.1,
      div_le_div_iff₀ (sub_pos.mpr (v.mid hq).1) (sub_pos.mpr (u.mid hp).1)]
    linarith
  have h₁ := u.neutral hp hh
  have h₂ := v.neutral hq hk
  have hi : (v.wings hq).i.c ≤ (u.wings hp).i.c := by rwa [h₁.2,h₂.2]
  rw [←u.moment hp,←v.moment hq]
  exact (u.nested v hp hq a hf he hi).decrease ha (h₂.1.trans h₁.1.symm)

end Passages

private lemma falls {f : ℝ → ℝ} {d x : ℝ} (df : HasDerivAt f d x) (hd : d < 0) :
    ∀ᶠ y in 𝓝[>] x, f y ≤ f x := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => f x-f y)
    ((df.const_sub (f x)).deriv.symm ▸ neg_pos.mpr hd)
    (show (fun y => f x - f y) x = 0 by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
  rw [sign_pos (sub_pos.mpr (show x < y from hy')),sign_eq_one_iff] at hy
  exact (sub_pos.mp hy).le

/-- Physical comparison for a stationary multiplier and increasing
exterior duration. All physical speed comparisons are one-sided. -/
theorem Passages.falling {t x z g : ℝ} (u : Passages h t)
    (hp : p.admissible) (hb : (shift p b).admissible) (hu : h.w h.T = 1)
    {S w f : ℝ → ℝ} (dS : HasDerivAt S z x) (dw : HasDerivAt w g x) (hg : g < 0)
    (df : HasDerivAt f 0 x) (hS : S x = h.S) (hw : w x = h.w t) (he : f x = 1)
    (compares : ∀ᶠ y in 𝓝[>] x, ∃ (d : ℝ) (k : Trajectory (shift p d)) (s : ℝ),
      (shift p d).admissible ∧ Passages k s ∧ Nonempty (Turns k s) ∧ Faster h k ∧
      S y = k.S ∧ w y = k.w s ∧ f y = k.w k.T) : z < 0 := by
  let a := u.wings hb
  let c := fun y => w y / (1-w y)
  let j := fun y => w y / (f y-w y)
  let l := fun y => (f y-w y)/(1-w y)
  have hr : 0 < 1-w x := by rw [hw]; exact sub_pos.mpr (u.mid hb).1
  have hn : f x-w x ≠ 0 := by rw [he]; exact hr.ne'
  have hc : HasDerivAt c (g / (1-w x)^2) x := by
    convert! dw.div (dw.const_sub 1) hr.ne' using 1
    ring
  have hj : HasDerivAt j (g / (1-w x)^2) x := by
    convert! dw.div (df.sub dw) hn using 1
    simp only [Pi.sub_apply,he]
    ring
  have hl : HasDerivAt l 0 x := by
    convert! (df.sub dw).div (dw.const_sub 1) hr.ne' using 1
    simp only [Pi.sub_apply,he]
    ring
  have hd : g / (1-w x)^2 < 0 := div_neg_of_neg_of_pos hg (sq_pos_of_pos hr)
  have es : S x = a.S := hS.trans (u.moment hb).symm
  have ec : c x = a.e.c := by simp [a,c,hw,(u.constants hb).2.1]
  have ej : j x = a.i.c := by simp [a,j,hw,(u.constants hb).2.2,hu,he]
  have el : l x = a.balance := by simp [a,l,hw,(u.constants hb).1,hu,he]
  apply a.falling hp dS hc hd hl es ec el
  filter_upwards [compares,falls hc hd,falls hj hd] with y hy h₁ h₂
  obtain ⟨d,k,s,hq,v,⟨hv⟩,hf,hy,h₃,h₄⟩ := hy
  have hh := v.constants hq
  have ek : c y = (v.wings hq).e.c := by simp [c,h₃,hh.2.1]
  have ei : j y = (v.wings hq).i.c := by simp [j,h₃,h₄,hh.2.2]
  have eb : l y = (v.wings hq).balance := by simp [l,h₃,h₄,hh.1]
  rw [ec,ek] at h₁
  rw [ej,ei] at h₂
  exact ⟨v.wings hq,u.nested v hb hq hv hf h₁ h₂,hy.trans (v.moment hq).symm,ek,eb⟩

variable {m : Maps} {D : Family} {x : ℝ} {β : ℝ → ℝ}

def Maps.finalWeight (m : Maps) (p : Params) (u : Input) := m.weight p u (m.time u)

theorem Regular.final_neutral (r : Regular m p D (point x 0))
    (hz : D (point x 0) = 0) (hd : deriv (slice D 0) x = 0) :
    (r.path hz).w (r.path hz).T = 1 := by
  have he := r.multiplier hz
  have h₁ : fderiv ℝ D (point x 0) radial = 0 :=
    (radial_eq (r.ddisp.differentiableAt (by norm_num))).trans hd
  simpa only [h₁,add_zero,mul_one] using! he

theorem Regular.final_rate (r : Regular m p D (x,0)) (v : Branch D x β)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    HasDerivAt (fun y => m.finalWeight p (point y (β y))) 0 x := by
  have hr := (r.alongRadial v h₂).const_add 1
  have he : 1 + fderiv ℝ D (point x (β x)) radial ≠ 0 := by
    rw [v.start,point_zero,radial_eq (r.ddisp.differentiableAt (by norm_num)),hd,add_zero]
    exact one_ne_zero
  have d := hr.inv he
  simp only [neg_zero,zero_div] at d
  apply d.congr_of_eventuallyEq
  have ht : Tendsto (fun y => point y (β y)) (𝓝 x) (𝓝 (x,0)) := by
    simpa [v.start] using v.velocity.continuousAt.tendsto
  filter_upwards [ht.eventually r.eventually,v.roots] with y hy hz
  exact eq_inv_of_mul_eq_one_left (hy.multiplier hz)

/-- Outward speed and duration comparisons in the parameter
direction which keeps the return periodic. -/
structure Growth (r : Regular m p D (point x 0)) (hz : D (point x 0) = 0)
    (β τ : ℝ → ℝ) : Prop where
  base : Passages (r.path hz) (τ x)
  rate : ∃ g < 0, HasDerivAt (fun y => m.weight p (point y (β y)) (τ y)) g x
  nested : ∀ᶠ y in 𝓝[>] x, ∀ (k : Regular m p D (point y (β y))) (h₀ : D (point y (β y)) = 0),
    Passages (k.path h₀) (τ y) ∧ Nonempty (Turns (k.path h₀) (τ y)) ∧ Faster (r.path hz) (k.path h₀)

theorem Growth.falling {r : Regular m p D (point x 0)} {hz : D (point x 0) = 0}
    {τ : ℝ → ℝ} (u : Growth r hz β τ) (v : Branch D x β) (hp : p.admissible)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    deriv (fun y => m.S p (point y (β y))) x < 0 := by
  have w : Regular m p D (x,0) := r
  have dw := w.slope v hp hd h₂
  have df := w.final_rate v hd h₂
  have hm := r.final_neutral hz hd
  obtain ⟨g,hg,dg⟩ := u.rate
  rw [dw.deriv]
  apply u.base.falling hp (by simpa using hp) hm dw dg hg df
  · rw [v.start,r.path_S hz]
  · rw [v.start]
    rfl
  · rw [v.start]
    exact hm
  have ht : Tendsto (fun y => point y (β y)) (𝓝[>] x) (𝓝 (x,0)) := by
    have hi := v.velocity.continuousAt.tendsto
    rw [v.start,point_zero] at hi
    exact hi.mono_left nhdsWithin_le_nhds
  have hp' := ((continuous_snd.tendsto (x,(0:Plane))).comp ht).eventually (p.vary_eventually hp)
  filter_upwards [ht.eventually w.eventually,v.roots.filter_mono nhdsWithin_le_nhds,
    hp',u.nested] with y k he ha hw
  obtain ⟨hk,hs,hf⟩ := hw k he
  change (p.vary (0,β y)).admissible at ha
  rw [vary_shift] at ha
  exact ⟨β y,k.path he,τ y,ha,hk,hs,hf,(k.path_S he).symm,rfl,rfl⟩

/-- Physical excursion data for the comparison. No displacement
variations, projected densities or singular integrals occur here. -/
structure Comparison (D : Family) (p : Params) (L R : ℝ) : Prop where
  charts : ∀ x, Neutral (slice D 0) L R x → ∃ m : Maps, Regular m p D (x,0)
  pairs : ∀ x y, ∀ (hx : Neutral (slice D 0) L R x) (hy : Neutral (slice D 0) L R y), x < y →
    ∃ (m n : Maps) (r : Regular m p D (point x 0)) (s : Regular n p D (point y 0)) (a b : ℝ),
      Passages (r.path hx.1.2) a ∧ Passages (s.path hy.1.2) b ∧ Nonempty (Turns (s.path hy.1.2) b) ∧
      Faster (r.path hx.1.2) (s.path hy.1.2) ∧ (s.path hy.1.2).w b ≤ (r.path hx.1.2).w a
  triples : ∀ x, ∀ hx : Triple (slice D 0) L R x, 0 < iteratedDeriv 3 (slice D 0) x →
    ∃ (m : Maps) (r : Regular m p D (point x 0)) (β τ : ℝ → ℝ),
      Branch D x β ∧ Growth r hx.1.1.2 β τ

theorem Comparison.moments {L R : ℝ} (v : Comparison D p L R) (hp : p.admissible) :
    Moments D p L R := by
  refine ⟨v.charts,?_,?_⟩
  · intro x y hx hy hxy
    obtain ⟨m,n,r,s,a,b,hr,hs,⟨ht⟩,hf,hw⟩ := v.pairs x y hx hy hxy
    refine ⟨m,n,r,s,?_⟩
    have hk : (shift p 0).admissible := by simpa using hp
    have hh := hr.order hs hk hk hp ht hf (r.final_neutral _ hx.2) (s.final_neutral _ hy.2) hw
    exact (s.path_S hy.1.2).symm.trans_lt (hh.trans_le (r.path_S hx.1.2).le)
  · intro x hx h₃
    obtain ⟨m,r,β,τ,hb,hu⟩ := v.triples x hx h₃
    exact ⟨m,β,r,hb,hu.falling hb hp hx.1.2 hx.2⟩

theorem Comparison.splittingData {L R : ℝ} (v : Comparison D p L R) (hp : p.admissible)
    (hc : ∀ r ∈ Icc L R, ContDiffAt ℝ 3 D (r, 0))
    (hl : slice D 0 L < 0) (hr : slice D 0 R ≠ 0)
    (hm : FourCountingMultiplicity (slice D 0) L R) : SplittingData D L R :=
  (v.moments hp).splittingData hp hc hl hr hm

end
end FourCycles.Variation
