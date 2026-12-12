module

public import FourCycles.JacobiDouble

@[expose] public section

/-!
# Folded oblique charts on both sides of the section

The inverse is defined on a band extending slightly beyond the
physical turn. This gives two-sided height derivatives at that
turn. The height, section, and time remain in the scale of the
physical traversal.
-/

noncomputable section
namespace FourCycles.Jacobi

open Set Filter Response
open scoped Topology

namespace Angular

variable (a : Angular)

def row (ε x : ℝ) := a.scale*a.j*x/(a.m*a.N (ε*x))

theorem row_origin (ε : ℝ) : a.row ε 0 = 0 := by simp [row]

theorem row_pos {ε x : ℝ} (hx : 0 < x) (hn : 0 < a.N (ε*x)) : 0 < a.row ε x :=
  div_pos (mul_pos (mul_pos a.scale_pos a.jPos) hx) (mul_pos a.mPos hn)

theorem row_deriv {ε x : ℝ} (hn : 0 < a.N (ε*x)) :
    HasDerivAt (a.row ε) (a.scale*a.j/(a.N (ε*x))^2) x := by
  have hm := a.mPos
  have hi := hasDerivAt_id' x
  have hv := ((((hi.const_mul ε).const_mul a.j).const_sub a.m).const_mul a.m)
  apply ((hi.const_mul (a.scale*a.j)).div hv (mul_ne_zero hm.ne' hn.ne')).congr_deriv
  change (_*(a.m*a.N (ε*x))-_)/(a.m*a.N (ε*x))^2 = _
  field_simp
  unfold N
  ring

theorem row_ordinate {ε x : ℝ} (hn : 0 < a.N (ε*x)) :
    a.ordinate (ε*x) = a.middle-a.σ*ε*a.row ε x := by
  have hm := a.mPos
  unfold ordinate middle row
  field_simp
  unfold N Z
  rw [a.mEq]
  ring

end Angular

/-- `ε=1` is the exterior, `ε=-1` the marked interior. -/
structure Band {p : DoubleParams} (a : Angular) (s : Side p.chart) (ε B : ℝ) where
  frame : Frame a p
  side : ε^2 = 1
  mark : s.m = a.middle
  sign : s.e = -a.σ*ε
  scale : s.k = -a.σ
  width : 0 < B
  small : ∀ x ∈ Icc 0 B, ε*x < 1
  high : ∀ x ∈ Icc 0 B, 0 < a.N (ε*x)

namespace Band

variable {p : DoubleParams} {a : Angular} {s : Side p.chart} {ε B : ℝ}
  (q : Band a s ε B) {x u : ℝ}

def ω (_ : Band a s ε B) (x : ℝ) := a.height p (ε*x)
def y (_ : Band a s ε B) (x : ℝ) := -a.σ*(p.F (s.y x)-p.F s.m)

include q

theorem origin : q.ω 0 = 0 := by simp [ω,a.origin]
theorem start : q.y 0 = 0 := by simp [y,Side.y]

theorem position (hx : x ∈ Icc 0 B) : s.y (a.row ε x) = a.ordinate (ε*x) := by
  rw [a.row_ordinate (q.high _ hx),Side.y,q.mark,q.sign]
  ring

theorem chart (hx : x ∈ Icc 0 B) : q.y (a.row ε x) = q.ω x := by
  rw [y,q.position hx,q.mark]
  rfl

theorem row_cont : ContinuousOn (a.row ε) (Icc 0 B) :=
  fun _ hx => (a.row_deriv (q.high _ hx)).continuousAt.continuousWithinAt

theorem row_mono : StrictMonoOn (a.row ε) (Icc 0 B) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) q.row_cont
  rw [interior_Icc]
  intro x hx
  have hn := q.high _ (Ioo_subset_Icc_self hx)
  rw [(a.row_deriv hn).deriv]
  exact div_pos (mul_pos a.scale_pos a.jPos) (sq_pos_of_pos hn)

theorem row_interval (hx : x ∈ Icc 0 (a.row ε B)) : ∃ u ∈ Icc 0 B, a.row ε u = x := by
  have h := intermediate_value_Icc q.width.le q.row_cont
  rw [a.row_origin] at h
  exact h hx

theorem row_open (hx : x ∈ Ioo 0 (a.row ε B)) : ∃ u ∈ Ioo 0 B, a.row ε u = x := by
  obtain ⟨u,hu,he⟩ := q.row_interval (Ioo_subset_Icc_self hx)
  refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl; rw [a.row_origin] at he; exact hx.1.ne he
  · rintro rfl; exact hx.2.ne' he

theorem side_pos (hx : x ∈ Icc 0 (a.row ε B)) : 0 < s.y x := by
  obtain ⟨u,hu,rfl⟩ := q.row_interval hx
  rw [q.position hu]
  exact a.ordinate_pos (q.small _ hu) (q.high _ hu)

theorem hy (hx : x ∈ Icc 0 (a.row ε B)) : HasDerivAt q.y (s.a x) x := by
  have hh := q.side_pos hx
  have he : HasDerivAt s.y s.e x :=
    (((hasDerivAt_id' x).const_mul s.e).const_add s.m).congr_deriv (mul_one _)
  apply ((((p.F_deriv q.frame.regular hh).comp x he).sub_const (p.F s.m)).const_mul (-a.σ)).congr_deriv
  rw [p.drag_eq s q.frame.regular hh,q.scale]
  ring

theorem hd (hx : x ∈ Icc 0 B) :
    HasDerivAt q.ω (ε*a.density p (ε*x)/(1-ε*x)) x := by
  apply ((q.frame.height_deriv (q.small _ hx) (q.high _ hx)).comp x
    ((hasDerivAt_id' x).const_mul ε)).congr_deriv
  ring

theorem habs (hx : x ∈ Ioc 0 B) : 0 < ε*a.density p (ε*x) := by
  have hn := q.high _ (Ioc_subset_Icc_self hx)
  have hz := sub_pos.mpr (q.small _ (Ioc_subset_Icc_self hx))
  have hs := p.S_pos (a.ordinate_pos (sub_pos.mp hz) hn)
  have hm := a.mPos
  have hj := a.jPos
  have hp := hx.1
  rw [Angular.density,←mul_div_assoc,←mul_assoc,←mul_assoc,←pow_two,q.side,one_mul]
  positivity

theorem cont : ContinuousOn q.ω (Icc 0 B) := fun _ hx => (q.hd hx).continuousAt.continuousWithinAt

theorem mono : StrictMonoOn q.ω (Icc 0 B) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) q.cont
  rw [interior_Icc]
  intro x hx
  rw [(q.hd (Ioo_subset_Icc_self hx)).deriv]
  exact div_pos (q.habs (Ioo_subset_Ioc_self hx)) (sub_pos.mpr (q.small _ (Ioo_subset_Icc_self hx)))

def rev : DoubleParams.Pullback q.ω 0 B 0 (q.ω B) :=
  (DoubleParams.Pullback.of_mono q.width.le q.cont q.mono q.origin rfl).some

def w (y : ℝ) := ε*q.rev.x y
def A (y : ℝ) := a.density p (q.w y)
def W (y : ℝ) := a.σ*p.D (a.ordinate (q.w y))
def l (y : ℝ) := a.slope (q.w y)

theorem data (hx : x ∈ Ioo 0 (q.ω B)) :
    q.w x < 1 ∧ 0 < a.N (q.w x) ∧ q.w x ≠ 0 ∧ q.A x ≠ 0 := by
  have ht := q.rev.interior hx
  have hm := Ioo_subset_Icc_self ht
  have hd := (q.habs (Ioo_subset_Ioc_self ht)).ne'
  exact ⟨q.small _ hm,q.high _ hm,mul_ne_zero (left_ne_zero_of_mul hd) ht.1.ne',right_ne_zero_of_mul hd⟩

theorem wd (hx : x ∈ Ioo 0 (q.ω B)) : HasDerivAt q.w ((1-q.w x)/q.A x) x := by
  have ht := q.rev.interior hx
  have hm := Ioo_subset_Icc_self ht
  have hz := sub_pos.mpr (q.small _ hm)
  have hd := q.habs (Ioo_subset_Ioc_self ht)
  have he := left_ne_zero_of_mul hd.ne'
  have hA := right_ne_zero_of_mul hd.ne'
  apply ((q.rev.deriv hx (q.hd hm) (div_pos hd hz).ne').const_mul ε).congr_deriv
  unfold A w
  field_simp

theorem Ad (hx : x ∈ Ioo 0 (q.ω B)) : HasDerivAt q.A (2+1/q.w x+a.D/a.N (q.w x)) x := by
  obtain ⟨hw,hn,h₀,hA⟩ := q.data hx
  have hz := sub_pos.mpr hw
  apply ((q.frame.density_deriv hw hn h₀).comp x (q.wd hx)).congr_deriv
  change q.A x / (1-q.w x)*_ * _ = _
  field_simp

theorem ratio (hx : x ∈ Ioo 0 (q.ω B)) : q.W x/q.A x = a.Y (q.w x) := by
  obtain ⟨hw,hn,h₀,hA⟩ := q.data hx
  exact q.frame.force_ratio hw hn h₀

theorem force (hx : x ∈ Ioo 0 (q.ω B)) : HasDerivAt q.W (q.l x) x := by
  obtain ⟨hw,hn,h₀,hA⟩ := q.data hx
  have hy := a.ordinate_pos hw hn
  have ht := q.frame.density hw hn
  have hfd : p.Fd (a.ordinate (q.w x)) ≠ 0 := by intro he; rw [he,zero_mul,zero_div] at ht; exact hA ht
  have ha : p.A (a.ordinate (q.w x)) ≠ 0 := by
    intro he; unfold DoubleParams.Fd at hfd; rw [he,zero_mul,zero_div] at hfd; contradiction
  obtain ⟨h₁,h₂⟩ := p.away ha
  have hh := ((p.D_deriv q.frame.regular hy h₁ h₂).comp (q.w x) (a.ordinate_deriv hn.ne')).const_mul a.σ
  apply (hh.comp x (q.wd hx)).congr_deriv
  change _ = a.slope (q.w x)
  rw [A,ht,q.frame.slope h₀ hn.ne']
  field_simp
  rw [a.unit,Angular.ordinate,Angular.Z]
  field_simp

theorem slope (hx : x ∈ Ioo 0 (q.ω B)) : DifferentiableAt ℝ q.l x := by
  have h₀ := (q.data hx).2.2.1
  have hj := a.jPos
  have he : DifferentiableAt ℝ a.slope (q.w x) := by
    unfold Angular.slope Angular.loss Angular.N Angular.Z
    fun_prop (disch := positivity)
  exact he.comp x (q.wd hx).differentiableAt

variable {M τ : ℝ → ℝ} {E T d H : ℝ} (v : s.Data M τ E H) (ht : v.v.h < a.row ε B)

def fold : Motion.Fold v.v where
  f := q.y
  start := q.start
  cont := fun x hx => (q.hy ⟨hx.1,hx.2.trans ht.le⟩).continuousAt.continuousWithinAt
  derivative x hx := by rw [v.drag]; exact q.hy ⟨hx.1.le,hx.2.trans ht.le⟩

theorem lifted (hx : x ∈ Ioc 0 (q.fold v ht).H) : x ∈ Ioo 0 (q.ω B) := by
  obtain ⟨u,hu,hv⟩ := q.row_open ⟨v.v.pos,ht⟩
  have hh : (q.fold v ht).H = q.ω u := by
    change q.y v.v.h = _
    rw [←hv,q.chart (Ioo_subset_Icc_self hu)]
  exact ⟨hx.1,(hx.2.trans_eq hh).trans_lt
    (q.mono (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr q.width.le) hu.2)⟩

theorem at_height (hx : x ∈ Ioo 0 (a.row ε B)) : s.y x = a.ordinate (q.w (q.y x)) := by
  obtain ⟨u,hu,rfl⟩ := q.row_open hx
  have hm := Ioo_subset_Icc_self hu
  rw [q.chart hm,w,q.rev.left _ hm,q.position hm]

include ht in
theorem along (hx : x ∈ Ioc 0 v.v.h) : v.v.force x = q.W (q.y x) := by
  have hz : x ∈ Ioo 0 (a.row ε B) := ⟨hx.1,hx.2.trans_lt ht⟩
  have hy := q.side_pos (Ioo_subset_Icc_self hz)
  have ha : s.a x ≠ 0 := v.drag ▸ (v.v.damping _ hx).ne'
  have hf := p.drag_eq s q.frame.regular hy
  have hd : p.A (s.y x) ≠ 0 := by
    intro he; simp only [DoubleParams.Fd,he,zero_mul,zero_div,mul_zero] at hf; contradiction
  obtain ⟨h₁,h₂⟩ := p.away hd
  rw [W,←q.at_height hz,Traversal.force,v.drag,v.force,p.restoring_eq s hy,p.force_eq h₁ h₂]
  rw [div_eq_iff ha,hf,q.scale]
  ring

def law (u : Motion.Leg v.v T d) (h : u.fold = q.fold v ht) : u.Law where
  W := q.W
  l := q.l
  matchForce := by
    rw [h]
    intro x hx
    let f := q.fold v ht
    have hm : f.X x ∈ Icc 0 v.v.h := f.X_mem (Ioc_subset_Icc_self hx)
    have hf : q.y (f.X x) = x := f.f_X (Ioc_subset_Icc_self hx)
    have hi : 0 < f.X x := hm.1.lt_of_ne (by intro he; rw [←he,q.start] at hf; exact hx.1.ne hf)
    exact (q.along v ht ⟨hi,hm.2⟩).trans (congrArg q.W hf)
  force := by rw [h]; exact fun _ hx => q.force (q.lifted v ht hx)
  slope := by rw [h]; exact fun _ hx => q.slope (q.lifted v ht hx)

theorem primary : s.m = 1 ∨ s.m = p.K := by
  have hj := a.jPos
  have hm := a.mPos
  rcases a.sign with h|h
  · left
    rw [q.mark,Angular.middle,Angular.scale,ite_eq_left h]
    field_simp
  · right
    rw [q.mark,Angular.middle,Angular.scale,ite_eq_right (by linarith only [h]),one_mul,(q.frame.upper h).1]

theorem simple : s.a 0 = 0 ∧ deriv s.a 0 ≠ 0 := by
  have hK := q.frame.regular.1
  have h₀ : s.y 0 = s.m := by simp [Side.y]
  have hm : 0 < s.m := by rcases q.primary with h|h <;> linarith
  have hh : p.A s.m = 0 := by rcases q.primary with h|h <;> simp [DoubleParams.A,h]
  have hd : 2*s.m-1-p.K ≠ 0 := by rcases q.primary with h|h <;> linarith
  have hs := p.S_pos hm
  have hy : HasDerivAt s.y s.e 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_mul s.e).const_add s.m).congr_deriv (mul_one _)
  have hg : s.a =ᶠ[𝓝 0] (fun x => s.e*s.k*p.Fd (s.y x)) := by
    filter_upwards [hy.continuousAt.eventually_const_lt (h₀.symm ▸ hm)] with z hz
    exact p.drag_eq s q.frame.regular hz
  have he : HasDerivAt p.Fd ((2*s.m-1-p.K)*p.S s.m/s.m^3) s.m := by
    have hx := hasDerivAt_id' s.m
    have hA : HasDerivAt p.A (2*s.m-1-p.K) s.m := by
      convert! (hx.sub_const 1).mul (hx.sub_const p.K) using 1
      ring
    apply (((hA.mul (p.S_deriv hm)).div (hx.pow 3) (pow_ne_zero 3 hm.ne'))).congr_deriv
    simp only [Pi.mul_apply,Pi.pow_apply,hh,zero_mul,sub_zero,add_zero]
    field_simp
  have he' := (((he.comp_of_eq 0 hy h₀.symm).const_mul (s.e*s.k)).congr_of_eventuallyEq hg).deriv
  have hr : s.e ≠ 0 := by intro he; have hu := s.unit; rw [he] at hu; norm_num at hu
  have hk := s.nz
  constructor
  · rw [hg.eq_of_nhds,h₀,DoubleParams.Fd,hh,zero_mul,zero_div,mul_zero]
  · rw [he']
    positivity

def leg (time : τ E = T) (variation : deriv τ E = d) (positive : 0 < d) : Motion.Leg v.v T d where
  time := time
  variation := variation
  simple := v.simple
  zero := by rw [v.drag]; exact q.simple.1
  derivative := by rw [v.drag]; exact q.simple.2
  positive := positive
  fold := q.fold v ht

end Band

namespace Angular.Regular

variable {p : DoubleParams} {a : Angular} (g : a.Regular) (f : Frame a p) (s : Side p.chart)
  (mark : s.m = a.middle) (scale : s.k = -a.σ)

def outer (he : s.e = -a.σ) : Band a s 1 a.cap where
  frame := f
  side := by norm_num
  mark := mark
  sign := by rw [he,mul_one]
  scale := scale
  width := g.domain.wPos
  small := by intro x hx; rw [one_mul]; linarith only [hx.2,g.domain.wBound]
  high := by
    intro x hx
    rw [one_mul,N]
    have hm := a.mPos
    have hh := a.hPos
    have hp := a.pPos
    have hj := a.jPos
    have hc : a.j*a.cap < a.m := by
      unfold cap
      split
      · field_simp
        linarith only [hp]
      · field_simp
        linarith only [hm,g.j]
    linarith only [hc,mul_le_mul_of_nonneg_left hx.2 hj.le]

include g in
theorem outer_row : a.row 1 a.cap = if a.σ = 1 then 2/a.P else a.j/(a.m*(a.H-1)) := by
  have hm := a.mPos
  have hh := a.hPos
  have hp := a.pPos
  have hj := a.jPos
  have hh' := sub_pos.mpr g.H
  unfold row Angular.scale cap N
  rcases a.sign with h|h
  · simp only [ite_eq_left h,one_mul]
    rw [show a.m-a.j*(2*a.m/(a.P+2*a.j)) = a.m*a.P/(a.P+2*a.j) by field_simp; ring]
    field_simp
  · simp only [ite_eq_right (show a.σ ≠ 1 by linarith),one_mul]
    rw [show a.m-a.j*(a.m/(a.H+a.m)) = a.m*(a.H-1)/(a.H+a.m) by
      field_simp; linarith only [h,a.mEq]]
    field_simp

def inner (he : s.e = a.σ) {B : ℝ} (hB : 0 < B) : Band a s (-1) B where
  frame := f
  side := by norm_num
  mark := mark
  sign := by rw [he]; ring
  scale := scale
  width := hB
  small := by intro x hx; linarith only [hx.1]
  high := by
    intro x hx
    unfold N
    linarith only [a.mPos,mul_nonneg a.jPos.le hx.1]

include f in
theorem inner_width : p.K-1 = a.scale/a.m := by
  have hm := a.mPos
  have hj := a.jPos
  rcases a.sign with h|h
  · rw [(f.lower h).1,Angular.scale,ite_eq_left h]
    field_simp
    linarith only [h,a.mEq]
  · rw [(f.upper h).1,Angular.scale,ite_eq_right (by linarith only [h])]
    field_simp
    linarith only [h,a.mEq]

include f in
theorem inner_row {b : ℝ} (hb : 0 < b) (h : b < p.K-1) :
    ∃ B : ℝ, 0 < B ∧ b < a.row (-1) B := by
  have hj := a.jPos
  have hm := a.mPos
  have ht := a.scale_pos
  rw [inner_width f,lt_div_iff₀ hm] at h
  have hh : 0 < a.scale - b*a.m := sub_pos.mpr h
  let B := (1+b*a.m^2)/(a.j*(a.scale-b*a.m))
  have hB : 0 < B := by unfold B; positivity
  have he : B*(a.j*(a.scale-b*a.m)) = 1+b*a.m^2 := div_mul_cancel₀ _ (mul_pos hj hh).ne'
  refine ⟨B,hB,?_⟩
  unfold row N
  simp only [neg_one_mul,mul_neg,sub_neg_eq_add]
  rw [lt_div_iff₀ (by positivity)]
  linarith only [he]

end Angular.Regular


end FourCycles.Jacobi
