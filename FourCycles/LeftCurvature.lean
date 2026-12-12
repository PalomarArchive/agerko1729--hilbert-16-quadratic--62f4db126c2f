module

public import FourCycles.LeftDomain
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! # Rational derivatives of the left-wing slope (§7.2) -/

namespace FourCycles.Source
open Set Filter
open scoped Topology
noncomputable section

theorem jets_deriv (M N a b r d e f z : ℝ) :
    let j := jets M N a b r d e f
    HasDerivAt (fun t => (j t).q) (j z).v z ∧ HasDerivAt (fun t => (j t).v) (j z).u z := by
  let k := M+N
  let c := (f-e)*a*b
  let u := b*f+a*e
  let l := a+b
  let L := fun z => b+l*z
  let R := fun z => r+d*z
  let E := fun z => b*f+u*z
  let T := fun z => L z*E z
  let U := fun z => l*E z+L z*u
  let F := fun z => d*T z-c*R z
  let G := fun z => d*(U z-c)
  have h (s t : ℝ) : HasDerivAt (fun z => s+t*z) t z := by
    simpa only [mul_one] using! (((hasDerivAt_id z).const_mul t).const_add s)
  have hL : HasDerivAt L l z := h _ _
  have hR : HasDerivAt R d z := h _ _
  have hE : HasDerivAt E u z := h _ _
  have hT : HasDerivAt T (U z) z := hL.mul hE
  have hU : HasDerivAt U (2*l*u) z := by
    convert! (hE.const_mul l).add (hL.mul_const u) using 1; ring
  have hF : HasDerivAt F (G z) z := by
    convert! (hT.const_mul d).sub (hR.const_mul c) using 1
    unfold G; ring
  have hG : HasDerivAt G (d*(2*l*u)) z := (hU.sub_const c).const_mul d
  have hz := hasDerivAt_id z
  have ha := (hR.const_mul M).mul hT
  have hb := (((hz.const_mul k).mul (hz.const_add 1)).mul hF)
  have hc := ((hT.const_mul d).add (hR.mul hU)).const_mul M
  have hd := (((h 1 2).mul hF).add ((hz.mul (hz.const_add 1)).mul hG)).const_mul k
  dsimp only
  constructor
  · change HasDerivAt _ (M*(d*T z+R z*U z)+k*((1+2*z)*F z+z*(1+z)*G z)) z
    convert! ha.add hb using 1
    simp only [id_eq,Pi.mul_apply]; ring
  change HasDerivAt _ (2*(M*(d*U z+R z*(l*u))+k*(F z+(1+2*z)*G z+z*(1+z)*d*(l*u)))) z
  convert! hc.add hd using 1
  simp only [id_eq,Pi.mul_apply]; ring

structure Slope where
  m : ℝ
  A : ℝ
  r : ℝ
  η : ℝ
  hm : 0 < m
  ha : 0 < A
  hr : 0 < r
  hg : good m A r η

namespace Slope
variable (a : Slope) {z : ℝ}

def k := a.m+1
def l := a.A+1
def L (z : ℝ) := 1+a.l*z
def jet := jets a.m 1 a.A 1 a.r (a.r-1) a.η 1
def Q (z : ℝ) := (a.jet z).q
def v (z : ℝ) := (a.jet z).v
def u (z : ℝ) := (a.jet z).u
def H (z : ℝ) := (2*a.Q z+z*a.v z)*a.L z-3*a.l*z*a.Q z
def Hd (z : ℝ) := (3*a.v z+z*a.u z)*a.L z-a.l*(a.Q z+2*z*a.v z)
def J (z : ℝ) := (a.m+2)*(1+z)*a.L z+(2*a.m+1)*z*a.L z-a.k*(1+z)*a.l*z
def g (z : ℝ) := z^2*a.Q z/(a.L z)^3
def gd (z : ℝ) := z*a.H z/(a.L z)^4
def gdd (z : ℝ) := ((a.H z+z*a.Hd z)*a.L z-4*a.l*z*a.H z)/(a.L z)^5
def logRate (z : ℝ) := (1+a.J z/(a.k*(1+z)*a.L z))/z

theorem k_pos : 0 < a.k := by unfold k; linarith only [a.hm]
theorem l_pos : 0 < a.l := by unfold l; linarith only [a.ha]
theorem L_pos (h : 0 ≤ z) : 0 < a.L z := by unfold L; have := a.l_pos; positivity
theorem Q_pos (h : 0 ≤ z) : 0 < a.Q z := a.hg.q_pos a.hm a.hr h
theorem g_pos (h : 0 < z) : 0 < a.g z := by
  unfold g
  have := a.L_pos h.le
  have := a.Q_pos h.le
  positivity

theorem L_deriv (z : ℝ) : HasDerivAt a.L a.l z := by
  simpa only [mul_one] using! (((hasDerivAt_id z).const_mul a.l).const_add 1)
theorem Q_deriv (z : ℝ) : HasDerivAt a.Q (a.v z) z :=
  (jets_deriv a.m 1 a.A 1 a.r (a.r-1) a.η 1 z).1
theorem v_deriv (z : ℝ) : HasDerivAt a.v (a.u z) z :=
  (jets_deriv a.m 1 a.A 1 a.r (a.r-1) a.η 1 z).2

theorem H_deriv (z : ℝ) : HasDerivAt a.H (a.Hd z) z := by
  have hz := hasDerivAt_id z
  have hQ := a.Q_deriv z
  have h₁ := ((hQ.const_mul 2).add (hz.mul (a.v_deriv z))).mul (a.L_deriv z)
  convert! h₁.sub ((hz.const_mul (3*a.l)).mul hQ) using 1
  simp only [Hd,id_eq,Pi.add_apply,Pi.mul_apply]; ring

theorem g_deriv (h : 0 < z) : HasDerivAt a.g (a.gd z) z := by
  have hl := a.L_pos h.le
  convert! (((hasDerivAt_id z).pow 2).mul (a.Q_deriv z)).div
    ((a.L_deriv z).pow 3) (pow_ne_zero _ hl.ne') using 1
  simp only [gd,H,id_eq,Pi.mul_apply,Pi.pow_apply,pow_one,Nat.cast_ofNat,Nat.reduceSub]
  field_simp

theorem gd_deriv (h : 0 < z) : HasDerivAt a.gd (a.gdd z) z := by
  have hl := a.L_pos h.le
  convert! ((hasDerivAt_id z).mul (a.H_deriv z)).div
    ((a.L_deriv z).pow 4) (pow_ne_zero _ hl.ne') using 1
  simp only [gdd,id_eq,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp

theorem signal_eq (h : 0 < z) :
    a.k*(1+z)*(a.L z)^8*(3*a.g z*(a.gdd z+a.gd z*a.logRate z)-5*(a.gd z)^2) =
      z^2*signal a.m 1 a.A 1 z (a.jet z) := by
  have hl := a.L_pos h.le
  have hk := a.k_pos
  have he : signal a.m 1 a.A 1 z (a.jet z) =
      3*a.J z*a.Q z*a.H z-2*a.k*(1+z)*(a.H z)^2+
        3*a.k*(1+z)*z*((a.Q z*a.v z+z*(a.Q z*a.u z-(a.v z)^2))*(a.L z)^2-
          3*a.l*(a.Q z)^2) := by
    simp only [signal,J,H,L,Q,v,u,k,l,mul_one]
  rw [he]
  unfold g gd gdd logRate
  field_simp
  unfold H Hd L
  ring

theorem power_test (h : 0 < z) :
    5*(a.gd z)^2 < 3*a.g z*(a.gdd z+a.gd z*a.logRate z) := by
  have hv := a.hg z h.le
  have hk := a.k_pos
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ a.k*(1+z)*(a.L z)^8 by positivity)
  rw [a.signal_eq h]
  exact mul_pos (sq_pos_of_pos h) hv

theorem H_pos (h : 0 < z) : 0 < a.H z := by
  have h₀ : 0 < a.H 0 := by
    have := a.Q_pos (z := 0) le_rfl
    simp only [H,L,mul_zero,zero_mul,add_zero,mul_one,sub_zero]
    positivity
  apply Excursion.upcross h (fun t _ => (a.H_deriv t).differentiableAt) _ h₀.le
  intro t ht he
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact h₀.ne' he)
  have hl := a.L_pos ht'.le
  have hv : a.gd t=0 := by rw [gd,he,mul_zero,zero_div]
  have hp := a.power_test ht'
  rw [hv,zero_pow (by norm_num),mul_zero,zero_mul,add_zero] at hp
  have hh := pos_of_mul_pos_right hp (mul_nonneg (by norm_num) (a.g_pos ht').le)
  rw [gdd,he,zero_add,mul_zero,sub_zero,div_pos_iff_of_pos_right (pow_pos hl _)] at hh
  rw [(a.H_deriv t).deriv]
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hh hl.le) ht'.le

theorem gd_pos (h : 0 < z) : 0 < a.gd z :=
  div_pos (mul_pos h (a.H_pos h)) (pow_pos (a.L_pos h.le) _)

end Slope

end
end FourCycles.Source
