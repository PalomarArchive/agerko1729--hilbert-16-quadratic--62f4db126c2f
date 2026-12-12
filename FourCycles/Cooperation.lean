module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import FourCycles.SinhPair
public import FourCycles.Response

@[expose] public section

/-!
# Off-diagonal signs for the response ODE (Lemma 3.5)

With a = −σ−j(z), the two off-diagonal derivatives are positive.
The discriminant estimate includes the rational certificate from
the proof of Lemma 3.5, checked here by polynomial identities.
-/

namespace FourCycles.Response.Order

open Real Set
noncomputable section

def j (z : ℝ) := z/4-z*log z/6
def u (z : ℝ) := 1/12-log z/6
def V (z a : ℝ) := -a-j z
def F (z a : ℝ) := (1-z^2)*(1/2-2*z*V z a)
def M (z a : ℝ) := (1+3*z^2)*(V z a)^2-z*V z a-u z*F z a

theorem jd {z : ℝ} (hz : 0 < z) : HasDerivAt j (u z) z := by
  convert! ((hasDerivAt_id z).div_const 4).sub
    (((hasDerivAt_id z).mul (hasDerivAt_log hz.ne')).div_const 6) using 1
  simp only [u,id_eq,one_mul,mul_inv_cancel₀ hz.ne']
  ring

theorem ud {z : ℝ} (hz : 0 < z) : HasDerivAt u (-1/(6*z)) z := by
  convert! ((hasDerivAt_log hz.ne').div_const 6).const_sub (1/12) using 1
  ring

def upper (z : ℝ) := 1/12 + (1-z)/(6*sqrt z)

theorem u_bounds {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 1/12 < u z ∧ u z < upper z := by
  have hl := log_neg hz.1 hz.2
  have hv := sqrt_pos.mpr hz.1
  have hs := sq_sqrt hz.1.le
  have he : exp (log z/2) = sqrt z := by rw [← log_sqrt hz.1.le,exp_log hv]
  have hh := self_lt_sinh_iff.mpr (show 0 < -(log z/2) by linarith)
  rw [sinh_eq,neg_neg,exp_neg,he] at hh
  have ht : -log z * sqrt z < 1-z := by
    have h := mul_lt_mul_of_pos_right hh hv
    nlinarith only [h,hs,inv_mul_cancel₀ hv.ne']
  unfold u upper
  refine ⟨by linarith,?_⟩
  have := (lt_div_iff₀ hv).mpr ht
  rw [show (1-z)/(6*sqrt z) = ((1-z)/sqrt z)/6 by ring]
  linarith

def disc (z U : ℝ) :=
  (1+12*z^2*U+(1-z^2)/3)^2-24*(2*z^2*U-2*z^2*(1-z^2)*U^2+(1-z^2)/12)

theorem disc_base {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : disc z (1/12) < 0 := by
  have ht : z^2 < 1 := by nlinarith [hz.1,hz.2]
  rw [show disc z (1/12) = (z^2-1)*(z^2+2)/9 by unfold disc; ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (by positivity)) (by norm_num)

theorem disc_top {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : disc z (upper z) < 0 := by
  have hv := sqrt_pos.mpr hz.1
  have he := sq_sqrt hz.1.le
  have hm : sqrt z < 1 := by nlinarith [hz.2]
  let y := sqrt z/(1-sqrt z)
  have hy : 0 < y := div_pos hv (sub_pos.mpr hm)
  have hr : sqrt z = y/(1+y) := by
    have ht := (sub_pos.mpr hm).ne'
    unfold y; field_simp; ring
  have hv' : z = (y/(1+y))^2 := he.symm.trans (congrArg (·^2) hr)
  let P := 6*y^8+10*y^7+81*y^6+84*y^5+63*y^4+64*y^3+46*y^2+16*y+2
  have hP : 0 < P := by unfold P; positivity
  have heq : disc z (upper z) = -(2*y+1)*P/(9*(1+y)^10) := by
    unfold disc upper P
    rw [hr,hv']
    field_simp
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hP) (by positivity)

theorem discriminant {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : disc z (u z) < 0 := by
  obtain ⟨hl,hu⟩ := u_bounds hz
  have hd := sub_pos.mpr (hl.trans hu)
  have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr hu) (disc_base hz)
  have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr hl) (disc_top hz)
  have h : 0 ≤ (upper z-1/12)*(upper z-u z)*(u z-1/12)*(96*z^4+48*z^2) := by positivity
  apply neg_of_mul_neg_right (a := upper z-1/12) _ hd.le
  unfold disc at h₁ h₂ ⊢
  linarith only [h₁,h₂,h]

def Mz (z a : ℝ) :=
  6*z*(V z a)^2 - (1+12*z^2*u z+(1-z^2)/3)*V z a +
    2*z*u z-2*z*(1-z^2)*(u z)^2+(1-z^2)/(12*z)

theorem Mz_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (a : ℝ) : 0 < Mz z a := by
  have h₀ := hz.1
  have he : 24*z*Mz z a = (12*z*V z a-(1+12*z^2*u z+(1-z^2)/3))^2-disc z (u z) := by
    unfold Mz disc; field_simp; ring
  apply pos_of_mul_pos_right (a := 24*z) _ (by positivity)
  rw [he]
  exact sub_pos.mpr ((discriminant hz).trans_le (sq_nonneg _))

theorem Md {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (fun y => M y a) (Mz z a) z := by
  have di := hasDerivAt_id z
  have dv := (jd hz.1).const_sub (-a)
  have dF := ((di.pow 2).const_sub 1).mul
    (((di.const_mul 2).mul dv).const_sub (1/2))
  have dM := (((((di.pow 2).const_mul 3).const_add 1).mul (dv.pow 2)).sub
    (di.mul dv)).sub ((ud hz.1).mul dF)
  convert! dM using 1
  dsimp [Mz,V]
  have hn := hz.1.ne'
  field_simp
  ring

theorem Mmono (a : ℝ) : StrictMonoOn (fun z => M z a) (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun z hz => (Md hz a).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro z hz
  rw [(Md hz a).deriv]
  exact Mz_pos hz a

theorem jmono : StrictMonoOn j (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun z hz => (jd hz.1).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro z hz
  rw [(jd hz.1).deriv]
  linarith [(u_bounds hz).1]

theorem zu_bounds {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : z*u z ∈ Ioo (0:ℝ) (1/4) := by
  have hi := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hz.1)) hz.1.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hz.1.ne'] at hi
  constructor
  · exact mul_pos hz.1 (by linarith [(u_bounds hz).1])
  · unfold u
    linarith [hz.1]

theorem j_bounds {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : j z ∈ Ioo (0:ℝ) 1 := by
  have hh := zu_bounds hz
  rw [show j z = z*u z+z/6 by unfold j u; ring]
  constructor <;> linarith [hh.1,hh.2,hz.1,hz.2]

/-- This coordinate separates the singular velocity from the scalar feedback. -/
def X (z : ℝ) := log z/2-log (1-z^2)/4
def Xz (z : ℝ) := 1/(2*z*(1-z^2))
def H (z : ℝ) := 1/(4*z)+j z
def Hz (z : ℝ) := u z-1/(4*z^2)

theorem Xd {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt X (Xz z) z := by
  have h := hz.1.ne'
  have hg : 1-z^2 ≠ 0 := by nlinarith [hz.1,hz.2]
  convert! ((hasDerivAt_log h).div_const 2).sub
    (((((hasDerivAt_id z).pow 2).const_sub 1).log hg).div_const 4) using 1
  dsimp [Xz]
  field_simp
  ring

theorem Xz_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < Xz z := by
  have h := hz.1
  have hg : 0 < 1-z^2 := by nlinarith [hz.2]
  unfold Xz; positivity

theorem Xmono : StrictMonoOn X (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun z hz => (Xd hz).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro z hz
  rw [(Xd hz).deriv]
  exact Xz_pos hz

theorem Hd {z : ℝ} (hz : 0 < z) : HasDerivAt H (Hz z) z := by
  convert! ((hasDerivAt_const z (1:ℝ)).div ((hasDerivAt_id z).const_mul 4)
    (show 4*z ≠ 0 by positivity)).add (jd hz) using 1
  dsimp [Hz]
  field_simp
  ring

theorem Hanti : StrictAntiOn H (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun z hz => (Hd hz.1).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro z hz
  rw [(Hd hz.1).deriv,Hz,sub_neg]
  have h := hz.1
  apply (lt_div_iff₀ (by positivity : 0 < 4*z^2)).mpr
  linarith [mul_lt_mul_of_pos_left (zu_bounds hz).2 h,hz.2]

theorem Xz_mul {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (a : ℝ) : Xz z * F z a = H z+a := by
  have h := hz.1.ne'
  have hg : 1-z^2 ≠ 0 := by nlinarith [hz.1,hz.2]
  unfold Xz F H V
  field_simp
  ring

end
end FourCycles.Response.Order
