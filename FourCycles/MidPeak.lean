module

public import FourCycles.Secant

@[expose] public section

/-!
# Equal-value pairs through a local maximum

Extending the derivative by its endpoint values reduces the
restricted maximum in the middle chart to the ordinary peak
pairing. The extension is never used on a tested ordinate.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Peak

theorem localized {U D : ℝ → ℝ} {l n b : ℝ} (hl : 0 < l) (hb : b ∈ Ioo l n)
    (hc : ∀ y ∈ Icc l n, ContinuousAt D y) (hd : ∀ y ∈ Icc l n, HasDerivAt U (D y) y)
    (h₁ : ∀ y ∈ Ico l b, 0 < D y) (h₂ : ∀ y ∈ Ioc b n, D y < 0) :
    ∃ v : Peak, v.b = b ∧ EqOn v.U U (Icc l n) ∧ EqOn v.D D (Icc l n) := by
  let f := fun y => max l (min n y)
  have hln := hb.1.trans hb.2
  have hall (y : ℝ) : f y ∈ Icc l n := ⟨le_max_left _ _,max_le hln.le (min_le_left _ _)⟩
  have heq (y : ℝ) (hy : y ∈ Icc l n) : f y = y := by rw [show f y=max l (min n y) from rfl,
    min_eq_right hy.2,max_eq_right hy.1]
  have hf : Continuous f := continuous_const.max (continuous_const.min continuous_id)
  let g := D ∘ f
  have hg : Continuous g := continuous_iff_continuousAt.mpr (fun y => (hc _ (hall y)).comp hf.continuousAt)
  let v : Peak :=
    { b := b
      pos := hl.trans hb.1
      U := fun x => U l + ∫ t in l..x, g t
      D := g
      smooth := fun y _ => (hg.integral_hasStrictDerivAt l y).const_add (U l)
      rises := fun y hy => h₁ _ ⟨(hall y).1,max_lt hb.1 ((min_le_right n y).trans_lt hy.2)⟩
      falls := fun y hy => h₂ _ ⟨(lt_min hb.2 hy).trans_le (le_max_right _ _),(hall y).2⟩ }
  have hder : EqOn v.D D (Icc l n) := fun y hy => congrArg D (heq y hy)
  refine ⟨v,rfl,?_,hder⟩
  intro x hx
  have h₁ : ∫ t in l..x, g t = U x-U l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hg.intervalIntegrable _ _)
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    have h := (Icc_subset_Icc_right hx.2) ht
    exact (hd t h).congr_deriv (hder h).symm
  change U l + (∫ t in l..x, g t) = U x
  rw [h₁]
  ring

end FourCycles.Peak

namespace FourCycles.Saddle.Middle

/-- Secant data at two positions of equal height. -/
structure Pair (p : Params) where
  reg : p.saddleRange
  high : 1 < p.q
  l : ℝ
  r : ℝ
  pos : 0 < l
  lhs : l < p.A
  rhs : p.A < r
  eqn : height p l = height p r

namespace Pair
variable {p : Params} (s : Pair p)
def level := D p s.l s.r
def U (y : ℝ) := J p y-s.level*S p y
def UD (y : ℝ) := Jd p y-s.level*Sd p y
def poly (x : ℝ) := (1-x)*(p.k-x)-p.k*s.level
def lo := z s.l
def hi := z s.r
include s
theorem neg : p.k < 0 := sub_neg.mpr s.high
theorem rpos : 0 < s.r := s.reg.1.trans s.rhs
theorem lt : s.l < s.r := s.lhs.trans s.rhs
theorem zl : s.lo < p.p := z_order s.pos s.lhs
theorem zr : p.p < s.hi := z_order s.reg.1 s.rhs
theorem slt : S p s.r < S p s.l := Real.rpow_lt_rpow_of_neg s.pos s.lt s.neg
theorem jlt : J p s.r < J p s.l := by
  have ha : 0 < 1+s.l := by linarith only [s.pos]
  exact (div_lt_div_of_pos_left (S_pos p s.rpos) ha (by linarith only [s.lt])).trans
    (div_lt_div_of_pos_right s.slt ha)
theorem level_pos : 0 < s.level := div_pos_of_neg_of_neg (sub_neg.mpr s.jlt) (sub_neg.mpr s.slt)
theorem equal : s.U s.l = s.U s.r := by
  have h : s.level*(S p s.r-S p s.l) = J p s.r-J p s.l := div_mul_cancel₀ _ (sub_neg.mpr s.slt).ne
  unfold U
  linarith only [h]
theorem Ud {y : ℝ} (hy : 0 < y) : HasDerivAt s.U (s.UD y) y :=
  (J_deriv p hy).sub ((S_deriv p hy).const_mul _)
theorem UD_eq {y : ℝ} (hy : 0 < y) : s.UD y = s.poly (z y)*S p y/y := by
  unfold UD Jd Sd poly z
  field_simp
  unfold Params.k
  ring

theorem neg_poly : ∃ x ∈ Ioo s.lo s.hi, s.poly x < 0 := by
  by_contra! h
  have he : MonotoneOn s.U (Icc s.l s.r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (s.Ud (s.pos.trans_le hy.1)).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun y hy => (s.Ud (s.pos.trans hy.1)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    have hy' := s.pos.trans hy.1
    rw [(s.Ud hy').deriv,s.UD_eq hy']
    exact div_nonneg (mul_nonneg (h _ ⟨z_order s.pos hy.1,z_order hy' hy.2⟩) (S_pos p hy').le) hy'.le
  have hz (y : ℝ) (hy : y ∈ Ioo s.l s.r) : s.poly (z y) = 0 := by
    have hj : s.U =ᶠ[𝓝 y] fun _ => s.U s.l := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
      exact le_antisymm ((he (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr s.lt.le) hx.2.le).trans_eq s.equal.symm)
        (he (left_mem_Icc.mpr s.lt.le) (Ioo_subset_Icc_self hx) hx.1.le)
    have hy' := s.pos.trans hy.1
    have hv := hj.deriv_eq
    rw [(s.Ud hy').deriv,s.UD_eq hy',deriv_const,div_eq_zero_iff] at hv
    exact (mul_eq_zero.mp (hv.resolve_right hy'.ne')).resolve_right (S_pos p hy').ne'
  have hh {x y : ℝ} (hx : x ∈ Ioo s.l s.r) (hy : y ∈ Ioo s.l s.r) (hxy : x<y) :
      z x+z y = 1+p.k := by
    have h₁ := hz x hx
    have h₂ := hz y hy
    unfold poly at h₁ h₂
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (z x-z y)*(z x+z y-(1+p.k))=0 by linarith only [h₁,h₂])).resolve_left
    exact sub_ne_zero.mpr (z_order (s.pos.trans hx.1) hxy).ne
  obtain ⟨a,ha,ha'⟩ := exists_between s.lhs
  obtain ⟨b,hb,hb'⟩ := exists_between s.rhs
  have h₁ := hh ⟨ha,ha'.trans s.rhs⟩ ⟨s.lhs,s.rhs⟩ ha'
  have h₂ := hh ⟨s.lhs,s.rhs⟩ ⟨s.lhs.trans hb,hb'⟩ hb
  linarith only [h₁,h₂,z_order (s.pos.trans ha) (ha'.trans hb)]

structure Split (s : Pair p) where
  b : ℝ
  c : ℝ
  lt : b < c
  cpos : 0 < c
  cone : c < 1
  sum : b+c = 1+p.k
  mul : b*c = p.k*(1-s.level)
  low : s.lo < c
  high : b < s.hi

theorem split : Nonempty s.Split := by
  obtain ⟨x,hx,hneg⟩ := s.neg_poly
  have hp : 0 < s.poly 1 := by unfold poly;linarith only [mul_neg_of_neg_of_pos s.neg s.level_pos]
  have hc : Continuous s.poly := by unfold poly;fun_prop
  obtain ⟨c,⟨hxc,hc'⟩,he⟩ := intermediate_value_Ioo
    (hx.2.trans (z_mem s.rpos).2).le hc.continuousOn ⟨hneg,hp⟩
  let b := 1+p.k-c
  have hb : b < x := by
    apply sub_neg.mp
    apply neg_of_mul_neg_left _ (sub_pos.mpr hxc).le
    unfold poly at hneg he
    unfold b
    linarith only [hneg,he]
  refine ⟨⟨b,c,hb.trans hxc,(z_mem s.pos).1.trans (hx.1.trans hxc),hc',?_,?_,hx.1.trans hxc,hb.trans hx.2⟩⟩
  · unfold b;ring
  unfold b
  unfold poly at he
  linarith only [he]

end Pair
namespace Pair.Split
variable {p : Params} {s : Pair p} (w : Split s)
include w

theorem poly (x : ℝ) : s.poly x = (x-w.b)*(x-w.c) := by
  unfold Pair.poly
  linarith only [w.mul,congrArg (x*·) w.sum]

theorem edge : s.lo < w.b ∨ w.c < s.hi := by
  by_contra! h
  have hdec : StrictAntiOn s.U (Icc s.l s.r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y hy => (s.Ud (s.pos.trans_le hy.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    have hy' := s.pos.trans hy.1
    rw [(s.Ud hy').deriv,s.UD_eq hy',w.poly]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr (h.1.trans_lt (z_order s.pos hy.1)))
        (sub_neg.mpr ((z_order hy' hy.2).trans_le h.2))) (S_pos p hy')) hy'
  exact (hdec (left_mem_Icc.mpr s.lt.le) (right_mem_Icc.mpr s.lt.le) s.lt).ne s.equal.symm

def weight (p : Params) (y : ℝ) := S p y/(z y^2*y)

omit w in
theorem weight_pos {y : ℝ} (hy : 0 < y) : 0 < weight p y :=
  div_pos (S_pos p hy) (mul_pos (sq_pos_of_pos (z_mem hy).1) hy)

theorem velocities {y : ℝ} (hy : 0 < y) :
    s.UD y = (z y)^2*(z y-w.b)*(z y-w.c)*weight p y ∧
    heightD p y = (1+p.A)*(z y-p.p)*weight p y := by
  have hA := s.reg.1
  constructor
  · rw [s.UD_eq hy,w.poly]
    unfold weight
    have hn := (z_mem hy).1.ne'
    field_simp
  unfold weight heightD z Params.p
  field_simp
  ring

def speed (x : ℝ) := x^2*(x-w.b)*(x-w.c)/(x-p.p)

theorem speed_eq {y : ℝ} (hy : 0 < y) :
    s.UD y / heightD p y = w.speed (z y)/(1+p.A) := by
  obtain ⟨h₁,h₂⟩ := w.velocities hy
  rw [h₁,h₂,mul_div_mul_right _ _ (weight_pos (p := p) hy).ne']
  unfold speed
  rw [div_div,mul_comm (z y-p.p)]

theorem test_of_speed (h : w.speed s.lo < w.speed s.hi) :
    0 < test p (Jd p) s.l s.r s.level := by
  change 0 < s.UD s.r / heightD p s.r - s.UD s.l / heightD p s.l
  rw [w.speed_eq s.rpos,w.speed_eq s.pos]
  exact sub_pos.mpr (div_lt_div_of_pos_right h (add_pos zero_lt_one s.reg.1))

theorem between (hl : s.lo ≤ w.b) (hr : w.c ≤ s.hi) : w.speed s.lo < w.speed s.hi := by
  have h₁ := sq_pos_of_pos (z_mem s.pos).1
  have h₂ := sq_pos_of_pos (z_mem s.rpos).1
  unfold speed
  rcases w.edge with h|h
  · exact (div_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₁ (sub_neg.mpr h)) (sub_neg.mpr w.low))
      (sub_neg.mpr s.zl)).trans_le
      (div_nonneg (mul_nonneg (mul_pos h₂ (sub_pos.mpr w.high)).le (sub_nonneg.mpr hr)) (sub_pos.mpr s.zr).le)
  exact (div_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos h₁.le (sub_nonpos.mpr hl)) (sub_neg.mpr w.low).le)
    (sub_neg.mpr s.zl).le).trans_lt
    (div_pos (mul_pos (mul_pos h₂ (sub_pos.mpr w.high)) (sub_pos.mpr h)) (sub_pos.mpr s.zr))

end Pair.Split
end FourCycles.Saddle.Middle
