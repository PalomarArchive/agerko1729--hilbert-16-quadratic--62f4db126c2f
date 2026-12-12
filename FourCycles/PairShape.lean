module

public import FourCycles.Peak
public import FourCycles.SaddleGap

@[expose] public section

/-! # The family of comparison functions in Lemmas 5.1 and 5.2 -/

namespace FourCycles.Saddle
open Set Filter
open scoped Topology
noncomputable section

/-- The endpoint b = k is included for the positivity test on J. -/
structure Shape (p : Params) where
  b : ℝ
  pos : 0 < b
  one : b < 1
  kin : b ≤ p.k

theorem z_mem {y : ℝ} (hy : 0 < y) : z y ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold z; positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem z_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt z (1/(1+y)^2) y := by
  convert! (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by simp; linarith) using 1
  simp

namespace Shape
variable {p : Params} (w : Shape p)

def c := 1+p.k-w.b
def P := 1-p.f w.b
def B := w.b/(1-w.b)
def U (y : ℝ) := J p y - p.f w.b * S p y
def UD (y : ℝ) := (w.b-z y)*(w.c-z y)*S p y / y
def H (y : ℝ) := z y ^ 2 * (w.c - z y)
def ν (u : ℝ) := (2*w.c-3*u)/(w.b-u) * ((1-u)/(w.c-u)) * ((w.P-u)/(w.c-u))

theorem c_ge : 1 ≤ w.c := by unfold c; linarith [w.kin]

theorem P_eq : w.P = w.b*w.c/p.k := by
  have hk := (w.pos.trans_le w.kin).ne'
  unfold P Params.f c
  field_simp
  ring

theorem P_gt : w.b < w.P := by
  rw [w.P_eq,lt_div_iff₀ (w.pos.trans_le w.kin)]
  exact mul_lt_mul_of_pos_left (by unfold c; linarith [w.one]) w.pos

theorem P_le : w.P ≤ 1 := by
  have := w.kin
  have := w.one
  have := w.pos.trans_le w.kin
  exact sub_le_self _ (show 0 ≤ p.f w.b by unfold Params.f; positivity)

theorem B_pos : 0 < w.B := div_pos w.pos (sub_pos.mpr w.one)
@[simp] theorem z_B : z w.B = w.b := by
  have := (sub_pos.mpr w.one).ne'
  unfold z B
  field_simp
  ring

theorem value {y : ℝ} (hy : 0 < y) : w.U y = (w.P-z y)*S p y := by
  unfold U P z J
  field_simp
  ring

theorem derivative {y : ℝ} (hy : 0 < y) : HasDerivAt w.U (w.UD y) y := by
  have hd := (J_deriv p hy).sub ((S_deriv p hy).const_mul (p.f w.b))
  have hk := (w.pos.trans_le w.kin).ne'
  have he : Jd p y - p.f w.b * Sd p y = w.UD y := by
    unfold Jd Sd Params.f UD z c
    field_simp
    unfold Params.k
    ring
  rw [he] at hd
  exact hd

theorem H_pos {y : ℝ} (hy : 0 < y) : 0 < w.H y :=
  mul_pos (sq_pos_of_pos (z_mem hy).1) (sub_pos.mpr ((z_mem hy).2.trans_le w.c_ge))

def peak : Peak where
  b := w.B
  pos := w.B_pos
  U := w.U
  D := w.UD
  smooth y hy := by
    apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    · filter_upwards [eventually_gt_nhds hy] with x hx
      exact w.derivative hx
    have hz := (z_deriv hy).continuousAt
    exact (((continuousAt_const.sub hz).mul (continuousAt_const.sub hz)).mul
      (S_deriv p hy).continuousAt).div continuousAt_id hy.ne'
  rises y hy := by
    have hz := (z_order hy.1 hy.2).trans_eq w.z_B
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hz)
      (sub_pos.mpr ((z_mem hy.1).2.trans_le w.c_ge))) (S_pos _ hy.1)) hy.1
  falls y hy := by
    have hz := w.z_B.symm.trans_lt (z_order w.B_pos hy)
    have hy' := w.B_pos.trans hy
    unfold UD
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr hz) (sub_pos.mpr ((z_mem hy').2.trans_le w.c_ge))) (S_pos _ hy')) hy'

theorem HD {y : ℝ} (hy : 0 < y) :
    HasDerivAt w.H (z y ^ 2 * (1-z y)*(2*w.c-3*z y) / y) y := by
  have he : 1/(1+y)^2 = z y*(1-z y)/y := by unfold z; field_simp; ring
  have hd := z_deriv hy
  rw [he] at hd
  convert! (hd.pow 2).mul (hd.const_sub w.c) using 1
  simp; ring

theorem relative {y : ℝ} (hy : 0 < y) (hb : z y ≠ w.b) (hu : z y < w.P) :
    HasDerivAt w.H (w.H y * (w.UD y / w.U y) * w.ν (z y)) y := by
  have hc := (sub_pos.mpr ((z_mem hy).2.trans_le w.c_ge)).ne'
  have hb' := sub_ne_zero.mpr hb.symm
  have hP := (sub_pos.mpr hu).ne'
  have hs := (S_pos p hy).ne'
  convert! w.HD hy using 1
  rw [w.value hy]
  unfold H UD ν
  field_simp

theorem positions {n : ℝ} (s : w.peak.Pair n) :
    z (w.peak.partner n) < w.b ∧ w.b < z n ∧ z n < w.P := by
  have hl := (z_order s.left.1 s.left.2).trans_eq w.z_B
  have hu := w.z_B.symm.trans_lt (z_order w.B_pos s.right)
  have he : w.U (w.peak.partner n) = w.U n := s.eqn
  have hn := w.B_pos.trans s.right
  rw [w.value s.left.1,w.value hn] at he
  exact ⟨hl,hu,sub_pos.mp (pos_of_mul_pos_left
    ((mul_pos (sub_pos.mpr (hl.trans w.P_gt)) (S_pos p s.left.1)).trans_eq he) (S_pos p hn).le)⟩

def ratio (n : ℝ) := w.H n / w.H (w.peak.partner n)
def factor (n : ℝ) := w.ratio n * (-w.UD n / w.U n)
def dif (n : ℝ) := w.ν (z (w.peak.partner n)) - w.ν (z n)

theorem factor_pos {n : ℝ} (s : w.peak.Pair n) : 0 < w.factor n := by
  have hn := w.B_pos.trans s.right
  have hu : 0 < w.U n := by rw [w.value hn]; exact mul_pos (sub_pos.mpr (w.positions s).2.2) (S_pos _ hn)
  exact mul_pos (div_pos (w.H_pos hn) (w.H_pos s.left.1)) (div_pos (neg_pos.mpr (w.peak.falls n s.right)) hu)

theorem ratio_deriv {n : ℝ} (s : w.peak.Pair n) : HasDerivAt w.ratio (w.factor n * w.dif n) n := by
  obtain ⟨hl,hu,hP⟩ := w.positions s
  have hn := w.B_pos.trans s.right
  have h₁ := w.relative hn hu.ne' hP
  have h₂ := w.relative s.left.1 hl.ne (hl.trans w.P_gt)
  have hL := (w.H_pos s.left.1).ne'
  have hD : w.UD (w.peak.partner n) ≠ 0 := (w.peak.rises _ s.left).ne'
  have hU : w.U (w.peak.partner n) = w.U n := s.eqn
  have hB : w.U n ≠ 0 := by rw [w.value hn]; exact (mul_pos (sub_pos.mpr hP) (S_pos p hn)).ne'
  have hA : HasDerivAt w.peak.partner (w.UD n / w.UD (w.peak.partner n)) n := s.dpartner
  convert! h₁.div (h₂.comp n hA) hL using 1
  unfold factor ratio dif
  simp only [Function.comp_apply,hU]
  field_simp
  ring

theorem ratio_b : w.ratio w.peak.b = 1 := by
  rw [ratio,Peak.partner_b,div_self (w.H_pos w.peak.pos).ne']

theorem ratio_cont {n : ℝ} (s : w.peak.Pair n) : ContinuousOn w.ratio (Icc w.peak.b n) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h
  · have he := (w.HD w.peak.pos).continuousAt
    exact he.continuousWithinAt.div (he.comp_continuousWithinAt_of_eq (s.cont _ ht) w.peak.partner_b)
      (by simp only [Peak.partner_b];exact (w.H_pos w.peak.pos).ne')
  exact (w.ratio_deriv (s.shrink ⟨h,ht.2⟩)).continuousAt.continuousWithinAt

end Shape
end
end FourCycles.Saddle
