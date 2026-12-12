module

public import FourCycles.CubicNeutral

@[expose] public section

/-!
# A uniform estimate at the neutral turn

Write the symmetric product of the two scaled section polynomials
as D. The numerator of the closure integral vanishes at x² = y.
Subtracting D there from D(x) gives an exact identity for the
coefficient defect H − A, with weights of controlled size even
when A goes to zero. It avoids inversion at the neutral slope.
-/

noncomputable section
namespace FourCycles.Cubic.Moment

open Set MeasureTheory Closure
open scoped Interval

structure Data where
  A : ℝ
  H : ℝ
  b : ℝ
  y : ℝ
  pos : 0 < A
  top : 0 < H
  middle : y ∈ Icc 0 1

namespace Data

variable (q : Data)

def S (u : ℝ) := q.A*(1-u)+q.H*u
def D (x : ℝ) := q.S (x^2)^2 - q.b^2*x^2*(x^2-q.y)^2
def j (x : ℝ) := x^2*(x^2-q.y)/q.D x
def u (x : ℝ) := x^2*(x^2-q.y)^2*(q.S (x^2)+q.S q.y)/q.D x
def v (x : ℝ) := x^4*(x^2-q.y)^3/q.D x

def U := ∫ x in (0:ℝ)..1, q.u x
def V := ∫ x in (0:ℝ)..1, q.v x

structure Closed : Prop where
  valid : ∀ x ∈ Icc 0 1, 0 < q.D x
  zero : (∫ x in (0:ℝ)..1, q.j x) = 0

variable {q} (h : q.Closed)

include h in
theorem Closed.int : IntervalIntegrable q.j volume 0 1 ∧
    IntervalIntegrable q.u volume 0 1 ∧ IntervalIntegrable q.v volume 0 1 := by
  have hd : Continuous q.D := by unfold D S; fun_prop
  have hi {f : ℝ → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun x => f x / q.D x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf.continuousOn.div hd.continuousOn (fun x hx => (h.valid x hx).ne')
  exact ⟨hi (by fun_prop),hi (by unfold S; fun_prop),hi (by fun_prop)⟩

private theorem moment (y : ℝ) : (∫ x in (0:ℝ)..1, x^2*(x^2-y)) = (3-5*y)/15 := by
  let f := fun x : ℝ => x^5/5-y*x^3/3
  have hd (x : ℝ) : HasDerivAt f (x^2*(x^2-y)) x := by
    apply ((((hasDerivAt_id' x).pow 5).div_const 5).sub
      ((((hasDerivAt_id' x).pow 3).const_mul y).div_const 3)).congr_deriv
    norm_num; ring
  have hc : Continuous (fun x : ℝ => x^2*(x^2-y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  unfold f; ring

private theorem variance (y : ℝ) : 1/120 ≤ ∫ x in (0:ℝ)..1, x^4*(x^2-y)^2 := by
  let f := fun x : ℝ => x^9/9-2*y*x^7/7+y^2*x^5/5
  have hd (x : ℝ) : HasDerivAt f (x^4*(x^2-y)^2) x := by
    have hh := hasDerivAt_id' x
    apply ((((hh.pow 9).div_const 9).sub (((hh.pow 7).const_mul (2*y)).div_const 7)).add
      (((hh.pow 5).const_mul (y^2)).div_const 5)).congr_deriv
    norm_num; ring
  have hc : Continuous (fun x : ℝ => x^4*(x^2-y)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  unfold f
  nlinarith only [sq_nonneg (7*y-5)]

include h in
theorem Closed.balance : 3-5*q.y = 15*((q.H-q.A)*q.U-q.b^2*q.V) := by
  obtain ⟨hj,hu,hv⟩ := h.int
  have he : (∫ x in (0:ℝ)..1, x^2*(x^2-q.y)) =
      ∫ x in (0:ℝ)..1, q.S q.y^2*q.j x + ((q.H-q.A)*q.u x-q.b^2*q.v x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hn := h.valid x hx
    dsimp only [j,u,v]
    field_simp
    unfold D S
    ring
  rw [moment,intervalIntegral.integral_add (hj.const_mul _) ((hu.const_mul _).sub (hv.const_mul _)),
    intervalIntegral.integral_sub (hu.const_mul _) (hv.const_mul _)] at he
  simp only [intervalIntegral.integral_const_mul,h.zero,mul_zero,zero_add] at he
  unfold U V
  linarith only [he]

variable (q)
structure Range : Prop extends Closed q where
  below : q.A ≤ 2
  high : 1/2 ≤ q.H
  above : q.H ≤ 2
  small : |q.b| ≤ 1/4

variable {q} (g : q.Range) {x : ℝ}

include g in
theorem Range.bounds (hx : x ∈ Icc 0 1) : x/2 ≤ q.S x ∧ q.S x ≤ 2 := by
  have hl := sub_nonneg.mpr hx.2
  unfold S
  constructor
  · linarith only [mul_nonneg q.pos.le hl, mul_le_mul_of_nonneg_right g.high hx.1]
  · linarith only [mul_le_mul_of_nonneg_right g.below hl,mul_le_mul_of_nonneg_right g.above hx.1]

include g in
theorem Range.bound (hx : x ∈ Icc 0 1) :
    x^4*(x^2-q.y)^2 ≤ 8*q.u x ∧ |q.v x| ≤ 2*q.u x ∧ (1/2 ≤ q.A → q.u x ≤ 32) := by
  have h₂ : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg x,by nlinarith only [hx.1,hx.2]⟩
  let c := x^2-q.y
  have hc : |c| ≤ 1 := abs_le.mpr (by unfold c; constructor <;> linarith [q.middle.1,q.middle.2,h₂.1,h₂.2])
  have hc' : c^2 ≤ 1 := by nlinarith only [hc,sq_abs c,abs_nonneg c]
  let f := x^2*c^2
  have hf : 0 ≤ f := by unfold f; positivity
  have hf' : f ≤ 1 := by simpa only [one_mul] using mul_le_mul h₂.2 hc' (sq_nonneg c) zero_le_one
  obtain ⟨hs,hs'⟩ := g.bounds h₂
  obtain ⟨hy,hy'⟩ := g.bounds q.middle
  have hv : x^2/2 ≤ q.S (x^2)+q.S q.y := by linarith only [hs,hy,q.middle.1]
  have hd := g.valid x hx
  have he : q.D x = q.S (x^2)^2-q.b^2*f := by unfold D f c; ring
  have hd' : q.D x ≤ 4 := by
    rw [he]
    nlinarith only [hs,hs',h₂.1,mul_nonneg (sq_nonneg q.b) hf]
  have hu : q.u x*q.D x = f*(q.S (x^2)+q.S q.y) := div_mul_cancel₀ _ hd.ne'
  have hp := mul_le_mul_of_nonneg_left hv hf
  have hpos : 0 ≤ q.u x := (mul_nonneg_iff_of_pos_right hd).mp (by
    rw [hu]
    exact mul_nonneg hf (le_trans (by positivity) hv))
  have he' : x^4*(x^2-q.y)^2 = f*x^2 := by unfold f c; ring
  refine ⟨?_,?_,?_⟩
  · rw [he']
    linarith only [hu,hp,mul_le_mul_of_nonneg_left hd' hpos]
  · apply (mul_le_mul_iff_of_pos_right hd).mp
    have he : |q.v x| * q.D x = (f*x^2)*|c| := by
      rw [←abs_of_pos hd,←abs_mul, v,div_mul_cancel₀ _ hd.ne']
      rw [show x^4*(x^2-q.y)^3 = (f*x^2)*c by unfold f c; ring,abs_mul,
        abs_of_nonneg (mul_nonneg hf h₂.1)]
    rw [he]
    linarith only [hu,hp,mul_le_mul_of_nonneg_left hc (mul_nonneg hf h₂.1)]
  intro ha
  have hg : 1/2 ≤ q.S (x^2) := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₂.2),
      mul_le_mul_of_nonneg_right g.high h₂.1]
  have h₃ : q.b^2 ≤ 1/16 := by nlinarith only [g.small,sq_abs q.b,abs_nonneg q.b]
  have hupp : 1/8 ≤ q.D x := by
    rw [he]
    nlinarith only [hg,h₃,mul_le_mul_of_nonneg_left hf' (sq_nonneg q.b)]
  linarith only [hu,mul_le_mul_of_nonneg_left hupp hpos,hf',
    mul_le_mul_of_nonneg_left (show q.S (x^2)+q.S q.y ≤ 4 by linarith) hf]

include g in
theorem Range.integrals : 1/1000 ≤ q.U ∧ |q.V| ≤ 2*q.U ∧ (1/2 ≤ q.A → q.U ≤ 32) := by
  obtain ⟨_,hu,hv⟩ := g.toClosed.int
  have hc : Continuous (fun x : ℝ => x^4*(x^2-q.y)^2) := by fun_prop
  have h := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _) (hu.const_mul 8)
    (fun x hx => (g.bound hx).1)
  rw [intervalIntegral.integral_const_mul] at h
  have h₁ := (variance q.y).trans h
  have h₂ := intervalIntegral.integral_mono_on zero_le_one hv (hu.const_mul 2)
    (fun x hx => (abs_le.mp (g.bound hx).2.1).2)
  have h₃ := intervalIntegral.integral_mono_on zero_le_one (hu.const_mul (-2)) hv
    (fun x hx => by simpa only [neg_mul] using (abs_le.mp (g.bound hx).2.1).1)
  rw [intervalIntegral.integral_const_mul] at h₂ h₃
  unfold U V
  refine ⟨by linarith only [h₁],abs_le.mpr ⟨by linarith only [h₃],h₂⟩,?_⟩
  intro ha
  simpa using intervalIntegral.integral_mono_on zero_le_one hu intervalIntegrable_const
    (fun x hx => (g.bound hx).2.2 ha)

include g in
theorem Range.estimate : |q.H-q.A| ≤ 100*|3-5*q.y| + 2*q.b^2 ∧
    (2*q.b^2 ≤ q.H-q.A → 0 ≤ 3-5*q.y) ∧
    (1/2 ≤ q.A → |3-5*q.y| ≤ 480*(|q.H-q.A|+2*q.b^2)) := by
  obtain ⟨hu,hv,hh⟩ := g.integrals
  have hpos : 0 < q.U := by linarith
  have hb := g.toClosed.balance
  have h₁ := (abs_le.mp hv).1
  have h₂ := (abs_le.mp hv).2
  have hl := mul_le_mul_of_nonneg_left h₁ (sq_nonneg q.b)
  have hr := mul_le_mul_of_nonneg_left h₂ (sq_nonneg q.b)
  have ha := le_abs_self (3-5*q.y)
  have he := neg_le_abs (3-5*q.y)
  have hc := mul_le_mul_of_nonneg_left hu (abs_nonneg (3-5*q.y))
  refine ⟨?_,?_,?_⟩
  · apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_of_pos_right hpos).mp <;>
      linarith only [hb,hl,hr,ha,he,hc,abs_nonneg (3-5*q.y)]
  · intro hs
    linarith only [hb,hr,mul_le_mul_of_nonneg_right hs hpos.le]
  intro hs
  have h₃ := mul_le_mul_of_nonneg_left (hh hs) (by positivity : 0 ≤ |q.H-q.A|+2*q.b^2)
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self (q.H-q.A)) hpos.le
  have h₅ := mul_le_mul_of_nonneg_right (neg_le_abs (q.H-q.A)) hpos.le
  apply abs_le.mpr
  constructor <;> linarith only [h₃,h₄,h₅,hb,hl,hr]

end Data

variable {E M z T : ℝ} (m : Chart.Match E M z T)

def sectionData : Data where
  A := m.c.a₀
  H := Chart.H E M z
  b := Chart.K E M z T+Chart.J E M z
  y := 1/(1+m.c.w.r)
  pos := m.c.a₀_pos
  top := m.H_pos
  middle := by
    have h := m.c.w.r_pos
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem b_ne : (sectionData m).b ≠ 0 := by
  have h := m.c.w.r_pos
  change Chart.K E M z T+Chart.J E M z ≠ 0
  rw [m.data.2.1,m.data.2.2]
  rw [show m.c.a₀*m.c.b+m.c.a₀*m.c.b*m.c.w.r = m.c.a₀*m.c.b*(1+m.c.w.r) by ring]
  exact mul_ne_zero (mul_ne_zero m.c.a₀_pos.ne' m.c.b_ne) (by positivity)

theorem b_eq : (sectionData m).b*(sectionData m).y = Chart.K E M z T := by
  have h := m.c.w.r_pos
  dsimp only [sectionData]
  rw [m.data.2.1,m.data.2.2]
  field_simp

theorem slack : (sectionData m).b*(3-5*(sectionData m).y) =
    3*Chart.J E M z - 2*Chart.K E M z T := by
  have h := b_eq m
  dsimp only [sectionData] at h ⊢
  linarith only [h]

theorem closed : (sectionData m).Closed := by
  let q := sectionData m
  let P := Root.P m.c.w.a (m.c.b*m.c.w.r) m.c.b
  have hr := (Root.coordinates_iff m.c).mpr ⟨m.positive,m.closed⟩
  have hh (x : ℝ) : q.A*P x = q.S (x^2)+q.b*x*(x^2-q.y) := by
    have he : q.b*q.y = Chart.K E M z T := b_eq m
    rw [m.data.2.2] at he
    unfold Data.S P Root.P Root.k
    have hA : q.A = m.c.a₀ := rfl
    have hH : q.H = m.c.a₀*m.c.w.a := m.data.1
    have hb : q.b = m.c.a₀*m.c.b+m.c.a₀*m.c.b*m.c.w.r := congrArg₂ (· + ·) m.data.2.2 m.data.2.1
    rw [hA,hH,hb]
    rw [hb] at he
    linear_combination x*he
  have hs (x : ℝ) : q.D x = q.A^2*P x*P (-x) := by
    rw [show q.A^2*P x*P (-x) = (q.A*P x)*(q.A*P (-x)) by ring,hh,hh,neg_sq]
    unfold Data.D
    ring
  have hp (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < P x ∧ 0 < P (-x) :=
    ⟨hr.admissible _ ⟨by linarith only [hx.1],hx.2⟩,
      hr.admissible _ ⟨by linarith only [hx.2],by linarith only [hx.1]⟩⟩
  have hq := q.pos
  have he : Root.F m.c.w.a (m.c.b*m.c.w.r) m.c.b =
      ∫ x in (0:ℝ)..1, (-2*q.A*q.b)*q.j x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    obtain ⟨h₁,h₂⟩ := hp x hx
    change x/P x+(-x)/P (-x) = _*q.j x
    rw [Data.j,hs x]
    have ha := hh x
    have hb := hh (-x)
    rw [neg_sq] at hb
    field_simp
    linear_combination x*(hb-ha)
  constructor
  · intro x hx
    change 0 < q.D x
    rw [hs]
    obtain ⟨h₁,h₂⟩ := hp x hx
    positivity
  rw [hr.zero,intervalIntegral.integral_const_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by positivity) (b_ne m))

theorem estimate (ha : m.c.a₀ ≤ 2) (hlo : 1/2 ≤ Chart.H E M z) (hhi : Chart.H E M z ≤ 2)
    (hb : |Chart.K E M z T+Chart.J E M z| ≤ 1/4) :
    let b := Chart.K E M z T+Chart.J E M z
    let δ := Chart.H E M z - m.c.a₀
    let s := 3*Chart.J E M z-2*Chart.K E M z T
    |b*δ| ≤ 100*|s|+2*|b|^3 ∧
    (0 ≤ b → 2*b^2 ≤ δ → 0 ≤ s) ∧
    (1/2 ≤ m.c.a₀ → |s| ≤ 480*|b| * (|δ|+2*b^2)) := by
  let q := sectionData m
  have h : q.Range := ⟨closed m,ha,hlo,hhi,hb⟩
  dsimp only
  rw [←slack m]
  change |q.b*(q.H-q.A)| ≤ 100*|q.b*(3-5*q.y)|+2*|q.b|^3 ∧
    (0 ≤ q.b → 2*q.b^2 ≤ q.H-q.A → 0 ≤ q.b*(3-5*q.y)) ∧
    (1/2 ≤ q.A → |q.b*(3-5*q.y)| ≤ 480*|q.b| * (|q.H-q.A|+2*q.b^2))
  obtain ⟨h₁,h₂,h₃⟩ := h.estimate
  have hv := abs_nonneg q.b
  rw [abs_mul,abs_mul]
  refine ⟨?_,fun hpos hδ => mul_nonneg hpos (h₂ hδ),?_⟩
  · rw [←sq_abs q.b] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hv]
  intro hu
  linarith only [mul_le_mul_of_nonneg_left (h₃ hu) hv]

theorem compact_response {t z T A : ℝ} (hz : 0 < z) (hu : z < 1) :
    let H := Strip.H t z
    let J := Strip.K t z
    let B := Chart.K (Motion.E t) (Motion.M t) z T
    Strip.responseAt (t,z,T) A = 16*z^2/(1-z^2)^4 *
      (4*A*(3*J+2*B) - 6*(H^2*z + H*J*(1+z^2) + J^2*z)/(1-z^2)^2) := by
  let H := Strip.H t z
  let J := Strip.K t z
  let B := Chart.K (Motion.E t) (Motion.M t) z T
  have h : 0 < 1-z^2 := by nlinarith only [hz,hu]
  have h' := sub_pos.mpr hu
  have he : Motion.E t = (H+J)/(1-z)^3 := by
    unfold H J Strip.H Strip.K Chart.H Chart.J
    field_simp
    ring
  have hm : Motion.M t = (H-J)/(1+z)^3 := by
    unfold H J Strip.H Strip.K Chart.H Chart.J
    field_simp
    ring
  let p := 3*z*A-B
  let q := (3*z^2-1)*A-2*B*z+H
  let r := (z^3-z)*A+B*(1-z^2)+H*z+J
  let D := fun v : ℝ => p*v+2*q+3*r/v
  let DD := fun v : ℝ => -p*v^3+3*r*v
  have hv : Motion.E t*DD (1-z) - Motion.M t*DD (-(1+z)) -
      (D (1-z)^2 - D (-(1+z))^2)/2 =
      4*A*(3*J+2*B)-6*(H^2*z+H*J*(1+z^2)+J^2*z)/(1-z^2)^2 := by
    rw [he,hm,show 1-z^2 = (1-z)*(1+z) by ring]
    dsimp only [DD,D]
    field_simp
    dsimp only [p,q,r]
    ring
  dsimp only
  change (4*z/(1-z^2)^2)^2 * (Motion.E t*DD (1-z)-Motion.M t*DD (-(1+z)) -
    (D (1-z)^2-D (-(1+z))^2)/2) = _
  rw [hv,show (4*z/(1-z^2)^2)^2 = 16*z^2/(1-z^2)^4 by field_simp; ring]

end FourCycles.Cubic.Moment
