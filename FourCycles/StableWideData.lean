module

public import FourCycles.StableWidePacked

@[expose] public section

/-! # Work estimates in terms of logarithmic slope and curvature -/

namespace FourCycles.One.Stable.Wide
open Set
noncomputable section
set_option maxHeartbeats 4000000

structure Data where
  m : ℝ
  a : ℝ
  l : ℝ
  p : ℝ
  c : ℝ

namespace Data
variable (d : Data)

def q := 1/(d.m+1)
def k := d.m/(d.m+1)
def ML := d.k+d.a-d.p-d.l+d.c
def MR := d.q+d.a-d.p-d.l-d.c
def K := d.a*(1+d.a)-d.p*(1+d.p)-d.l*(1-d.l)+d.c*(1-d.c)
def TL := 2+2*d.a-d.p-2*d.l+d.c+d.K/d.ML
def TR := 1+2*d.a-d.p-2*d.l-d.c+d.K/d.MR
def JL := (1+d.p)*(1-d.c)/(2*d.q)+(d.p-d.c-2*d.p*d.c)/(1-2*d.q)+d.p*d.c/(2*d.k)
def JR := d.p*(1-d.c)/(2*d.q)+((1+d.p)*(1-d.c)-d.p*d.c)/(1-2*d.q)+(1+d.p)*d.c/(2*d.k)
def BL := (1+d.a)*(1-d.l)/(1+d.q)+((1+d.a)*d.l-d.a*(1-d.l))/d.q+d.a*d.l/d.k
def BR := (1+d.a)*(1-d.l)/d.k+(d.a*(1-d.l)-(1+d.a)*d.l)/d.q+d.a*d.l/(1+d.q)

def beta (m : ℝ) := (m+2)*(3*m+1)/(2*(m-1)*(2*m+1))
def top (m : ℝ) := m+1+2*beta m*(m+1)/(m+2)
def bot (m : ℝ) := (m+1)/(m-1)

variable {D A C S : ℝ}

theorem homL :
    lnR (d.m*D) D (d.a*A) A (d.l*C) C (d.p*A) (d.c*S) S =
      D^7*(A*C*S)^3*lnR d.m 1 d.a 1 d.l 1 d.p d.c 1 := by
  unfold lnR
  ring

theorem homR :
    rnR (d.m*D) D (d.a*A) A (d.l*C) C (d.p*A) (d.c*S) S =
      D^4*A^3*C^2*S^3*rnR d.m 1 d.a 1 d.l 1 d.p d.c 1 := by
  unfold rnR
  ring

theorem nq (hm : 1 < d.m) : 1-2*d.q = (d.m-1)/(d.m+1) := by
  have h : 0 < d.m := by linarith
  unfold q;field_simp;ring

theorem ud (hm : 1 < d.m) : 1+d.q = (d.m+2)/(d.m+1) := by
  have h : 0 < d.m := by linarith
  unfold q;field_simp;ring

theorem ML_eq (hm : 1 < d.m) : d.m+(d.m+1)*(d.a-d.p-d.l+d.c) = (d.m+1)*d.ML := by
  have h : 0 < d.m := by linarith
  unfold ML k;field_simp;ring

theorem MR_eq (hm : 1 < d.m) : 1+(d.m+1)*(d.a-d.p-d.l-d.c) = (d.m+1)*d.MR := by
  have h : 0 < d.m := by linarith
  unfold MR q;field_simp;ring

theorem left_est (hm : 1 < d.m) (hM : 0 < d.ML) (he : 0 < lnR d.m 1 d.a 1 d.l 1 d.p d.c 1) :
    (d.JL+beta d.m*d.BL)*d.TL < top d.m+50*d.c := by
  have hi : 0 < d.m := by linarith
  have hg := sub_pos.mpr hm
  let L := 2*(2*(d.m-1)*(2*d.m+1))*(d.m+2)*d.m*(d.m-1)*d.ML*(d.m+1)
  have hL : 0 < L := by unfold L;positivity
  have hb : lnR d.m 1 d.a 1 d.l 1 d.p d.c 1 =
      L*(top d.m+50*d.c-(d.JL+beta d.m*d.BL)*d.TL) := by
    simp only [lnR,mul_one,one_pow,d.ML_eq hm]
    unfold L top beta JL BL TL K
    rw [d.nq hm,d.ud hm]
    unfold q k
    field_simp;ring
  rw [hb] at he
  exact sub_pos.mp (pos_of_mul_pos_right he hL.le)

theorem right_est (hm : 1 < d.m) (hM : 0 < d.MR) (he : 0 < rnR d.m 1 d.a 1 d.l 1 d.p d.c 1) :
    bot d.m+d.c < d.JR*d.TR := by
  have hi : 0 < d.m := by linarith
  have hg := sub_pos.mpr hm
  let L := 2*d.m*(d.m-1)*d.MR*(d.m+1)
  have hL : 0 < L := by unfold L;positivity
  have hb : rnR d.m 1 d.a 1 d.l 1 d.p d.c 1 =
      L*(d.JR*d.TR-(bot d.m+d.c)) := by
    simp only [rnR,mul_one,one_pow,d.MR_eq hm]
    unfold L bot JR TR K
    rw [d.nq hm]
    unfold q k
    field_simp;ring
  rw [hb] at he
  exact sub_pos.mp (pos_of_mul_pos_right he hL.le)

end Data

end
end FourCycles.One.Stable.Wide
