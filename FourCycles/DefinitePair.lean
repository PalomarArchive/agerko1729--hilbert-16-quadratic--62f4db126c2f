module

public import FourCycles.DefiniteSink
public import FourCycles.CorrectedRoots

@[expose] public section

/-!
# Damping polynomials in the three positive directions

Parametrize the divergence line by the original ordinate y. The
damping numerator after the change, divided by 1+2Q, is the
quadratic N(y−A)(y+1)−α(y+1)−β(y−A). At either of its roots
the restoring term in the new direction is proportional to
−(y−A)(y+1).
-/

namespace FourCycles.Definite
open Set Filter Oblique
open scoped Topology
noncomputable section

structure Direction (p : Params) where
  r : ℝ
  A : 0 < p.A
  q : 0 < p.q
  k : 0 < p.k
  root : p.k*r^2-r=p.C
  det : 0 < c p r
  index : 0 < Q p r
  tilt : mixed p r ≠ 0

namespace Direction
variable {p : Params} (d : Direction p)
abbrev v := raw p d.r
def P := 1+2*Q p d.r
def H := p.t*c p d.r*d.P
def N := p.t^2*d.P*d.v.B*c p d.r^2
def Y := ordinate p d.r
def X (y : ℝ) := (y-d.Y 0)/d.H
def change := rawChange p d.r d.root d.det.ne'

theorem σ_eq : σ p d.r = 1 := ite_eq_right d.det.not_gt
theorem B_eq : d.v.B = 2*p.q*d.v.q-1-p.q := by
  change mixed p d.r = _
  rw [mixed,d.σ_eq,one_mul]; rfl
include d in
theorem den : 0 < 1+2*p.q := by linarith only [d.q]
include d in
theorem tpos : 0 < p.t := inv_pos.mpr d.den
theorem Ppos : 0 < d.P := by unfold P; linarith only [d.index]
theorem Hpos : 0 < d.H := mul_pos (mul_pos d.tpos d.det) d.Ppos
theorem eqN : d.v.B * d.H^2 = d.P*d.N := by unfold H N; ring
theorem Nsign : 0 < d.N ↔ 0 < d.v.B := by
  rw [N,mul_pos_iff_of_pos_right (sq_pos_of_pos d.det),
    mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos d.tpos) d.Ppos)]
theorem Nnz : d.N ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ d.tpos.ne') d.Ppos.ne') d.tilt)
    (pow_ne_zero _ d.det.ne')
theorem detQ : c p d.r*(1+(1-2*p.q)*d.v.q) = 1 := by
  change c p d.r*(1+(1-2*p.q)*Q p d.r) = 1
  unfold Q
  have := d.det.ne'
  field_simp
  unfold c
  ring

theorem Y_diff (x y : ℝ) : d.Y x - d.Y y = d.H*(x-y) := by
  unfold Y H P
  rw [ordinate_sub _ _ d.den.ne' d.det.ne',abs_of_pos d.det]

theorem Y_eq (y : ℝ) : d.Y y = d.H*y + p.t*(1-p.A) + Oblique.f p d.r := by
  have h := d.Y_diff y 0
  have he : d.Y 0 = p.t*(1-p.A) + Oblique.f p d.r := by
    simp [Y,ordinate,chart,zeroTraceLine,d.σ_eq]
  rw [he] at h
  linarith only [h]

theorem YX (y : ℝ) : d.Y (d.X y) = y := by
  have h := d.Y_diff (d.X y) 0
  rw [sub_zero,show d.H*d.X y = y-d.Y 0 from mul_div_cancel₀ _ d.Hpos.ne'] at h
  linarith only [h]

theorem X_mono : StrictMono d.X := fun _ _ h =>
  div_lt_div_of_pos_right (sub_lt_sub_right h _) d.Hpos

theorem upper {m : Plane} (hm : m ∈ p.field.good) (hy : 0 < m.2) : 0 < (d.change.map m).2 := by
  rw [change,raw_apply]; exact ordinate_mark_pos p d.r d.root d.det.ne' hm hy

theorem trace (z : Plane) : d.v.field.trace (d.change.map z) = p.field.trace z := by
  rw [change,raw_apply]; exact raw_trace _ _ d.det.ne' _

theorem many (m : Plane) (h : 4 ≤ (p.field.hyperbolicNest m).encard) :
    4 ≤ (d.v.field.hyperbolicNest (d.change.map m)).encard :=
  h.trans (d.change.hyperbolic_le m ((matrix p d.r).linear.contDiff.add contDiff_const))

theorem four (h : p.field.upperFour) : d.v.field.upperFour := by
  obtain ⟨m,hy,ht,hn⟩ := h
  exact ⟨_,d.upper ((disk_marks p.field).subset_good (Perko.Chart.strong_mark hn)) hy,
    (d.trace _).trans_ne ht,d.many m hn⟩

def poly (y : ℝ) := d.v.B*y^2+d.v.d*y-d.P*d.v.g

theorem projected (y : ℝ) : d.poly (d.Y y) = dampingNumerator p d.r (zeroTraceLine p y) :=
  (damping_eq p d.r d.root d.det.ne' _).symm

theorem old {y : ℝ} (hy : y = -1 ∨ y = p.A) : d.poly (d.Y y) = d.P * p.R y := by
  rw [d.projected,old_zeros _ _ d.A d.den.ne' hy,d.σ_eq,mul_one]
  rfl

def divpoly (y : ℝ) := d.N*(y-p.A)*(y+1)-p.α*(y+1)-p.β*(y-p.A)

theorem along (y : ℝ) : d.poly (d.Y y) = d.P*d.divpoly y := by
  have h₁ := d.old (.inr rfl)
  have h₂ := d.old (.inl rfl)
  have ha := d.A
  have he : p.R p.A = -(1+p.A)*p.α := by unfold Params.α; field_simp
  have hf : p.R (-1) = (1+p.A)*p.β := by unfold Params.β; field_simp
  rw [he,d.Y_eq,poly] at h₁
  rw [hf,d.Y_eq,poly] at h₂
  rw [poly,divpoly,d.Y_eq]
  apply mul_left_cancel₀ (show 1+p.A ≠ 0 by positivity)
  linear_combination (y+1)*h₁ + (p.A-y)*h₂ + (1+p.A)*(y-p.A)*(y+1)*d.eqN

theorem stiffness (y : ℝ) (hy : d.poly y = 0) (hne : y ≠ 0) :
    d.v.R y = -c p d.r*p.t*(d.X y-p.A)*(1+d.X y) := by
  let z := zeroTraceLine p (d.X y)
  have h₁ : (chart p d.r z).2 = y := d.YX y
  have hd : dampingNumerator p d.r z = 0 := by rw [← d.projected,d.YX]; exact hy
  have hQ : Q p d.r ≠ -(1/2) := by linarith [d.index]
  have hv := (raw_velocity p d.r d.root d.det.ne' z).trans (velocity_at_zero p d.r d.den.ne' hQ _ hd)
  have he := congrArg Prod.snd hv
  have hu : (chart p d.r z).1 = -d.v.g/y := by
    apply (eq_div_iff hne).mpr
    dsimp only [Field.eval,Perko.Chart.field,Poly.eval] at he
    rw [h₁] at he
    dsimp only [v]; linarith only [he]
  have hj : (-d.v.g/y,y) = chart p d.r z := Prod.ext hu.symm h₁.symm
  rw [Perko.Chart.R,hj]
  exact congrArg Prod.fst hv

theorem coeff : p.k*p.θ = (d.v.q-p.q)*p.t^2*d.v.B*c p d.r^2 := by
  have hk := d.k
  have hq := d.den.ne'
  have hc := d.det
  rw [d.B_eq]
  change p.k*p.θ = (Q p d.r-p.q)*p.t^2*(2*p.q*Q p d.r-1-p.q)*c p d.r^2
  unfold Params.θ Params.t Q
  rw [← d.root]
  field_simp [hq,mul_comm p.q 2]
  unfold c Params.k; ring

theorem L_eq :
    d.v.q*(1+d.v.q)/(1+2*d.v.q)^2 + (1-d.v.q)*d.v.C/d.v.B^2 =
      (d.v.q-p.q)*(1+(1-2*p.q)*d.v.q)/(d.P^2*d.v.B^2) := by
  have hb : d.v.B ≠ 0 := d.tilt
  have hP : d.P ≠ 0 := d.Ppos.ne'
  rw [show 1+2*d.v.q = d.P from rfl]
  field_simp
  rw [d.B_eq]
  simp only [P,v,raw]
  ring

theorem damping_roots {s t : ℝ} (hd : d.v.d = -d.v.B*(s+t))
    (hg : d.P*d.v.g = -d.v.B*s*t) (y : ℝ) : d.poly y = d.v.B*(y-s)*(y-t) := by
  rw [poly,hd,hg]
  ring

theorem divpoly_roots {s t : ℝ} (hd : d.v.d = -d.v.B*(s+t))
    (hg : d.P*d.v.g = -d.v.B*s*t) (y : ℝ) : d.divpoly y = d.N*(y-d.X s)*(y-d.X t) := by
  have hs := d.Y_diff y (d.X s)
  have ht := d.Y_diff y (d.X t)
  rw [d.YX] at hs ht
  apply mul_left_cancel₀ d.Ppos.ne'
  rw [← d.along,d.damping_roots hd hg,hs,ht]
  linear_combination (y-d.X s)*(y-d.X t)*d.eqN

theorem sum {s t : ℝ} (hd : d.v.d = -d.v.B*(s+t))
    (hg : d.P*d.v.g = -d.v.B*s*t) :
    d.N*(d.X s+d.X t-(p.A-1)) = p.α+p.β := by
  have h₁ := d.divpoly_roots hd hg 1
  have h₀ := d.divpoly_roots hd hg 0
  unfold divpoly at h₁ h₀
  linarith only [h₀,h₁]

theorem shift {s t : ℝ} (hd : d.v.d = -d.v.B*(s+t)) (y : ℝ) :
    d.Y y = d.H*(y + p.t*(d.v.q-p.q)*(p.A-1) + p.t*d.v.B*(d.X s+d.X t-(p.A-1))) := by
  have hf := d.Y_eq (d.X s)
  have hg := d.Y_eq (d.X t)
  rw [d.YX] at hf hg
  have he : d.v.d = 1-p.A-d.P*(1-p.A+p.q*Oblique.f p d.r)-d.v.B*Oblique.f p d.r := by
    change Oblique.offset p d.r = _
    simp only [Oblique.offset,d.σ_eq,mul_one]; rfl
  have hu : d.P*p.q-d.v.B = 1+2*p.q := by
    rw [d.B_eq]; change (1+2*d.v.q)*_ - _ = _; ring
  have hv : c p d.r*(d.v.q-p.q-d.v.B) = 1 := by rw [d.B_eq]; linarith only [d.detQ]
  rw [he] at hd
  rw [d.Y_eq]
  have h₁ : p.t*(1-p.A)+Oblique.f p d.r =
      -d.P*p.t^2*(1-p.A)+p.t*d.v.B*d.H*(d.X s+d.X t) := by
    linear_combination -p.t*hd + p.t*d.v.B*(hf+hg) - p.t*(1-p.A)*hu -
      (p.t*(1-p.A)+Oblique.f p d.r)*p.t_mul d.den.ne' +
      p.t*(1-p.A)*d.P*p.t_mul d.den.ne' - p.t*Oblique.f p d.r*hu +
      (1-p.A)*p.t*((1-2*p.t)*hu - p.t_mul d.den.ne')
  unfold H at *
  linear_combination h₁ - (p.A-1)*d.P*p.t^2*hv

theorem wpos : 0 < 1+(1-2*p.q)*d.v.q :=
  pos_of_mul_pos_right (d.detQ.symm ▸ zero_lt_one) d.det.le

theorem double_L (w : d.v.BothRoots) : w.params.L =
    (d.v.q-p.q)*(1+(1-2*p.q)*d.v.q)/(d.P^2*d.v.B^2) := by
  rw [← d.L_eq]
  unfold DoubleParams.L Perko.Chart.BothRoots.params
  dsimp
  ring

theorem opposite_θ (w : d.v.Roots) (hq : d.v.q ≠ 1) :
    (1-d.v.q)*w.params.θ =
      (d.v.q-p.q)*(1+(1-2*p.q)*d.v.q)/(d.P^2*d.v.B^2) := by
  rw [← d.L_eq]
  unfold Params.θ Params.k Perko.Chart.Roots.params
  dsimp
  have h := sub_ne_zero.mpr hq.symm
  field_simp
  ring

theorem opposite_reg (w : d.v.Roots) (hq : d.v.q ≠ 1) : w.params.saddleRange :=
  ⟨div_pos w.hr w.hs,sub_ne_zero.mpr hq.symm,d.index.ne',d.Ppos.ne'⟩

theorem double_reg (w : d.v.BothRoots) (hq : d.v.q ≠ 1) : w.params.regular :=
  ⟨(one_lt_div w.hr).mpr w.hrs,d.index.ne',hq,ne_of_gt ((by norm_num : (-1:ℝ)<0).trans d.index),d.Ppos.ne'⟩

theorem opposite_poly (w : d.v.Roots) (y : ℝ) :
    d.divpoly y = d.N*(y-d.X (-w.s))*(y-d.X w.r) := by
  exact d.divpoly_roots (by linarith only [w.sum]) (by
    change (1+2*d.v.q)*_ = _
    linarith only [w.prod]) y

theorem opposite_zero (w : d.v.Roots) : d.poly (-w.s) = 0 ∧ d.poly w.r = 0 := by
  have h : ∀ y, d.poly y = d.v.B*(y-(-w.s))*(y-w.r) :=
    d.damping_roots (by linarith only [w.sum]) (by change (1+2*d.v.q)*_ = _; linarith only [w.prod])
  simp only [h,sub_self,mul_zero,zero_mul,and_self]

theorem double_zero (w : d.v.BothRoots) : d.poly w.r = 0 ∧ d.poly w.s = 0 := by
  simp only [d.damping_roots w.sum w.prod,sub_self,mul_zero,zero_mul,and_self]

theorem opposite_force (w : d.v.Roots) (y : ℝ) (hy : y ≠ 0) :
    w.params.R (y/w.s) = d.v.R y/(d.v.B*w.s)^2 := by
  let z : Plane := (-d.v.g/y,y)
  have hx : w.matrix.apply z = (w.params.xNull (y/w.s),y/w.s) := by
    have hb := w.B_ne
    have hs := w.hs.ne'
    have hp := w.P_ne
    apply Prod.ext
    · dsimp [Perko.Chart.Roots.matrix,Perko.Chart.Roots.params,Perko.Mat.apply,Params.xNull,z]
      field_simp
      linear_combination -w.prod
    · simp [Perko.Chart.Roots.matrix,Perko.Mat.apply,z,div_eq_mul_inv,mul_comm]
  have he := congrArg Prod.fst (w.velocity z)
  rw [hx,w.params.field_nullcline (div_ne_zero hy w.hs.ne')] at he
  change w.params.R _ = _ at he
  rw [he]
  change (d.v.B*w.s)⁻¹*((d.v.B*w.s)⁻¹*d.v.R y+0*_) = _
  ring

theorem double_force (w : d.v.BothRoots) (y : ℝ) (hy : y ≠ 0) :
    w.params.R (y/w.r) = d.v.R y/(d.v.B*w.r)^2 := by
  let z : Plane := (-d.v.g/y,y)
  have hx : w.matrix.apply z = (-w.params.chart.g/(y/w.r),y/w.r) := by
    have hb := w.B_ne
    have hs := w.hr.ne'
    have hp := w.P_ne
    apply Prod.ext
    · dsimp [Perko.Chart.BothRoots.matrix,Perko.Chart.BothRoots.params,DoubleParams.chart,Perko.Mat.apply,z]
      field_simp
      linear_combination w.prod
    · simp [Perko.Chart.BothRoots.matrix,Perko.Mat.apply,z,div_eq_mul_inv,mul_comm]
  have he := congrArg Prod.fst (w.velocity z)
  rw [hx] at he
  change w.params.R _ = _ at he
  rw [he]
  change (-d.v.B*w.r)⁻¹*((-d.v.B*w.r)⁻¹*d.v.R y+0*_) = _
  ring

theorem positive {y : ℝ} (hz : d.poly y = 0) (hne : y ≠ 0) :
    0 < d.v.R y ↔ d.X y ∈ Ioo (-1) p.A := by
  rw [d.stiffness y hz hne]
  have ha := d.A
  have hp := mul_pos d.det d.tpos
  rw [show -c p d.r*p.t*(d.X y-p.A)*(1+d.X y) =
      (c p d.r*p.t)*((p.A-d.X y)*(1+d.X y)) by ring,mul_pos_iff_of_pos_left hp,mul_pos_iff]
  constructor
  · rintro (⟨hu,hv⟩ | ⟨hu,hv⟩) <;> constructor <;> linarith
  · intro hy; exact .inl ⟨sub_pos.mpr hy.2,by linarith [hy.1]⟩

theorem negative {y : ℝ} (hz : d.poly y = 0) (hne : y ≠ 0) (hl : -1 < d.X y) :
    d.v.R y < 0 ↔ p.A < d.X y := by
  rw [d.stiffness y hz hne]
  have hp := mul_pos (mul_pos d.det d.tpos) (show 0 < 1+d.X y by linarith)
  rw [show -c p d.r*p.t*(d.X y-p.A)*(1+d.X y) =
      -(c p d.r*p.t*(1+d.X y)*(d.X y-p.A)) by ring,neg_neg_iff_pos,mul_pos_iff_of_pos_left hp,sub_pos]

theorem initial_order {s t : ℝ} (hs : s < t) (hN : 0 < d.N) (hb : 0 ≤ p.β) (hsum : 0 < p.α+p.β)
    (hf : ∀ x, d.divpoly x = d.N*(x-d.X s)*(x-d.X t)) : -1 ≤ d.X s := by
  have h₁ := hf 1
  have h₀ := hf 0
  have h₂ := hf (-1)
  unfold divpoly at h₀ h₁ h₂
  have hu : 0 < d.N*(d.X s+d.X t-(p.A-1)) := by linarith only [h₀,h₁,hsum]
  have hd : -1 < d.X t := by
    linarith only [pos_of_mul_pos_right hu hN.le,d.X_mono hs,d.A]
  by_contra! he
  linarith only [h₂,mul_nonneg hb (show 0 ≤ 1+p.A by linarith [d.A]),
    mul_neg_of_pos_of_neg (mul_pos hN (sub_pos.mpr he)) (sub_neg.mpr hd)]

theorem opposite_values (w : d.v.Roots) :
    ∃ k : ℝ, 0 < k ∧ k*w.params.α = -d.v.R w.r ∧ k*w.params.β = d.v.R (-w.s) := by
  have h₁ : w.params.R w.params.A = d.v.R w.r/(d.v.B*w.s)^2 :=
    d.opposite_force w w.r w.hr.ne'
  have h₂ := d.opposite_force w (-w.s) (neg_ne_zero.mpr w.hs.ne')
  rw [neg_div,div_self w.hs.ne'] at h₂
  have hn : 0 < (d.v.B*w.s)^2 := sq_pos_of_ne_zero (mul_ne_zero d.tilt w.hs.ne')
  have hbn : d.v.B ≠ 0 := d.tilt
  have hs := w.hs.ne'
  have ha : 0 < 1+w.params.A := add_pos zero_lt_one (div_pos w.hr w.hs)
  refine ⟨(d.v.B*w.s)^2*(1+w.params.A),mul_pos hn ha,?_,?_⟩
  · rw [Params.α,h₁]
    field_simp
  · rw [Params.β,h₂]
    field_simp

theorem double_values (w : d.v.BothRoots) :
    ∃ k : ℝ, 0 < k ∧ k*w.params.U = d.v.R w.r ∧ k*w.params.V = -d.v.R w.s := by
  have h₁ := d.double_force w w.r w.hr.ne'
  rw [div_self w.hr.ne'] at h₁
  have h₂ : w.params.R w.params.K = d.v.R w.s/(d.v.B*w.r)^2 :=
    d.double_force w _ (w.hr.trans w.hrs).ne'
  have hn : 0 < (d.v.B*w.r)^2 := sq_pos_of_ne_zero (mul_ne_zero d.tilt w.hr.ne')
  have hbn : d.v.B ≠ 0 := d.tilt
  have hs := w.hr.ne'
  have ha : 0 < w.params.K-1 := sub_pos.mpr ((one_lt_div w.hr).mpr w.hrs)
  refine ⟨(d.v.B*w.r)^2*(w.params.K-1),mul_pos hn ha,?_,?_⟩
  · rw [DoubleParams.U,h₁]
    field_simp
  · rw [DoubleParams.V,h₂]
    field_simp

end Direction

namespace Small
variable {p : Params} (h : Small p)

def larger : Direction p :=
  ⟨minus p,h.A,h.q,h.k,h.roots.1,h.cminus,h.direction_low.1,h.direction_low.2.2.ne⟩

def node : Direction p :=
  ⟨plus p,h.A,h.q,h.k,h.roots.2,h.cplus,zero_lt_one.trans h.direction_high.1,h.direction_high.2.ne'⟩

end Small

end
end FourCycles.Definite
