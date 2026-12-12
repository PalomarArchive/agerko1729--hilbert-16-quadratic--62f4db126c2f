module

public import FourCycles.MidRise

@[expose] public section

/-! # Local pairing at the smaller secant root in the middle chart -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Pair.Split
variable {p : Params} {s : Pair p} (w : Split s)

structure Fold where
  lo : s.lo < w.b
  hi : s.hi < w.c
  v : Peak
  center : z v.b = w.b
  val : EqOn v.U s.U (Icc s.l s.r)
  der : EqOn v.D s.UD (Icc s.l s.r)
  pair : v.Pair s.r
  eqn : v.partner s.r = s.l

theorem fold (hl : s.lo < w.b) (hr : s.hi < w.c) : Nonempty w.Fold := by
  have hz : ContinuousOn z (Icc s.l s.r) := fun t ht =>
    (z_deriv (s.pos.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hm'⟩ := intermediate_value_Ioo s.lt.le hz ⟨hl,w.high⟩
  obtain ⟨v,hv,hU,hD⟩ := Peak.localized (U := s.U) (D := s.UD) s.pos hm (by
    intro y hy
    have hy' := s.pos.trans_le hy.1
    have hu := (S_deriv p hy').continuousAt
    unfold Pair.UD Jd Sd
    fun_prop (disch := positivity)) (fun y hy => s.Ud (s.pos.trans_le hy.1)) (by
    intro y hy
    have hy' := s.pos.trans_le hy.1
    have hb := (z_order hy' hy.2).trans_eq hm'
    rw [s.UD_eq hy',w.poly]
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hb) (sub_neg.mpr (hb.trans w.lt)))
      (S_pos p hy')) hy') (by
    intro y hy
    have hy' := (s.pos.trans hm.1).trans hy.1
    have hb := hm'.symm.trans_lt (z_order (s.pos.trans hm.1) hy.1)
    have hc : z y < w.c := by
      rcases hy.2.eq_or_lt with rfl|hh
      · exact hr
      exact (z_order hy' hh).trans hr
    rw [s.UD_eq hy',w.poly]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hc)) (S_pos p hy')) hy')
  have he : v.U s.l = v.U s.r := by
    rw [hU (left_mem_Icc.mpr s.lt.le),hU (right_mem_Icc.mpr s.lt.le),s.equal]
  obtain ⟨a,ha⟩ := v.pair_of_eq s.pos s.lt he
  exact ⟨⟨hl,hr,v,hv ▸ hm',hU,hD,a,ha⟩⟩

def H (y : ℝ) := z y^2*(w.c-z y)
def ρ (x : ℝ) := (2*w.c-3*x)/(w.b-x)
def κ (x : ℝ) := ((1-x)/(w.c-x))*((x+s.level-1)/(w.c-x))
def ν (x : ℝ) := w.ρ x*w.κ x

theorem HD {y : ℝ} (hy : 0 < y) :
    HasDerivAt w.H (z y ^ 2 * (1-z y)*(2*w.c-3*z y) / y) y := by
  have he : 1/(1+y)^2 = z y*(1-z y)/y := by unfold z; field_simp; ring
  have hd := z_deriv hy
  rw [he] at hd
  convert! (hd.pow 2).mul (hd.const_sub w.c) using 1
  simp; ring

namespace Fold
variable {w} (d : w.Fold) {x y t : ℝ}

def R (t : ℝ) := w.H (d.v.partner t)/w.H t
def term (t : ℝ) := w.ν (z t)-w.ν (z (d.v.partner t))
include d

theorem level : 1 < s.level := by
  have hb := (z_mem s.pos).1.trans d.lo
  exact (sub_neg.mp (neg_of_mul_pos_right (w.mul ▸ mul_pos hb w.cpos) s.neg.le))

theorem mid : s.l < d.v.b := d.eqn ▸ d.pair.left.2

theorem valid (ht : t ∈ Ioc d.v.b s.r) :
    d.v.partner t ∈ Icc s.l s.r ∧ t ∈ Icc s.l s.r := by
  have hm := d.pair.shrink ht
  have hl : s.l ≤ d.v.partner t := by
    rcases ht.2.eq_or_lt with rfl|h
    · exact d.eqn.ge
    exact ((d.eqn.symm.trans_lt (d.pair.left_lt ⟨ht.1,h⟩))).le
  exact ⟨⟨hl,(hm.left.2.trans d.pair.right).le⟩,⟨(d.mid.trans ht.1).le,ht.2⟩⟩

theorem bounds (hy : y ∈ Icc s.l s.r) : 0 < z y ∧ z y < w.c := by
  have hy' := s.pos.trans_le hy.1
  refine ⟨(z_mem hy').1,?_⟩
  rcases hy.2.eq_or_lt with rfl|h
  · exact d.hi
  exact (z_order hy' h).trans d.hi

theorem split (ht : t ∈ Ioc d.v.b s.r) : z (d.v.partner t) < w.b ∧ w.b < z t :=
  ⟨(z_order (d.pair.shrink ht).left.1 (d.pair.shrink ht).left.2).trans_eq d.center,
    d.center.symm.trans_lt (z_order d.v.pos ht.1)⟩

theorem Hpos (hy : y ∈ Icc s.l s.r) : 0 < w.H y :=
  mul_pos (sq_pos_of_pos (d.bounds hy).1) (sub_pos.mpr (d.bounds hy).2)

theorem value (hy : y ∈ Icc s.l s.r) : d.v.U y = -(z y+s.level-1)*S p y := by
  rw [d.val hy]
  have := s.pos.trans_le hy.1
  unfold Pair.U z J
  field_simp
  ring

theorem Uneg (hy : y ∈ Icc s.l s.r) : d.v.U y < 0 := by
  rw [d.value hy]
  exact mul_neg_of_neg_of_pos (by linarith only [d.level,(d.bounds hy).1]) (S_pos _ (s.pos.trans_le hy.1))

theorem relative (hy : y ∈ Icc s.l s.r) (he : z y ≠ w.b) :
    HasDerivAt w.H (-(w.H y*(d.v.D y/d.v.U y)*w.ν (z y))) y := by
  have hy' := s.pos.trans_le hy.1
  have he' := sub_ne_zero.mpr he.symm
  have hh := (sub_pos.mpr (d.bounds hy).2).ne'
  have hd : z y+s.level-1 ≠ 0 := by linarith only [d.level,(d.bounds hy).1]
  have hu := (S_pos p hy').ne'
  convert! w.HD hy' using 1
  rw [d.der hy,d.value hy,s.UD_eq hy',w.poly]
  unfold H ν ρ κ
  field_simp
  ring

theorem Rp (ht : t ∈ Ioc d.v.b s.r) : 0 < d.R t :=
  div_pos (d.Hpos (d.valid ht).1) (d.Hpos (d.valid ht).2)

def factor (t : ℝ) := d.R t*(d.v.D t/d.v.U t)

theorem positive (ht : t ∈ Ioc d.v.b s.r) : 0 < d.factor t :=
  mul_pos (d.Rp ht) (div_pos_of_neg_of_neg (d.v.falls t ht.1) (d.Uneg (d.valid ht).2))

theorem derivative (ht : t ∈ Ioc d.v.b s.r) : HasDerivAt d.R (d.factor t*d.term t) t := by
  obtain ⟨hl,hr⟩ := d.valid ht
  obtain ⟨hl',hr'⟩ := d.split ht
  have b := d.pair.shrink ht
  have hH := (d.Hpos hr).ne'
  have hD := (d.v.rises _ b.left).ne'
  have hU := (d.Uneg hr).ne
  convert! ((d.relative hl hl'.ne).comp t b.dpartner).div (d.relative hr hr'.ne') hH using 1
  simp only [Function.comp_apply,b.eqn]
  unfold factor R term
  field_simp
  ring

theorem Rcont : ContinuousOn d.R (Icc d.v.b s.r) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl|h
  · have he := (w.HD d.v.pos).continuousAt
    exact (he.comp_continuousWithinAt_of_eq (d.pair.cont _ ht) d.v.partner_b).div he.continuousWithinAt
      (d.Hpos ⟨d.mid.le,d.pair.right.le⟩).ne'
  exact (d.derivative ⟨h,ht.2⟩).continuousAt.continuousWithinAt

theorem origin : d.R d.v.b = 1 := by
  rw [R,Peak.partner_b,div_self (d.Hpos ⟨d.mid.le,d.pair.right.le⟩).ne']

end Fold
end FourCycles.Saddle.Middle.Pair.Split
