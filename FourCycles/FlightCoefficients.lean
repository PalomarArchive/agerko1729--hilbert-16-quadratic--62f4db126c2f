module

public import FourCycles.ResponseTaylor

@[expose] public section

/-!
# The first three terms and the contribution of the third force derivative

This file solves the coefficient recurrences through degree seven
for asymmetry, eight for the first response and nine for the
second. Odd and even symmetry remove the two resonant terms.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Taylor.Motion

variable (a : Motion)

attribute [local simp] V0 z0 F0 q0 T3 G6 derivative scalar plus minus const reflected

@[local simp] theorem slope0 : coeff (a.F 1) 0 = a.slope := zero _
@[local simp] theorem bend0 : coeff (a.F 2) 0 = a.bend := zero _
@[local simp] theorem third0 : coeff (a.F 3) 0 = a.third := zero _

theorem odd_zero {n : ℕ} (hn : (-1:ℝ)^n ≠ -1) :
    coeff a.V n = 0 ∧ coeff a.z n = 0 ∧ coeff a.G n = 0 :=
  ⟨parity (a.symm.mono fun _ h => by simpa using h.1) hn,
   parity (a.symm.mono fun _ h => by simpa using h.2.1) hn,
   parity (a.symm.mono fun _ h => by simpa using h.2.2.2) hn⟩

theorem even_zero {n : ℕ} (hn : (-1:ℝ)^n ≠ 1) : coeff a.T n = 0 :=
  parity (a.symm.mono fun _ h => by simpa using h.2.2.1) hn

@[local simp] theorem even0 : coeff a.V 0 = 0 ∧ coeff a.z 0 = 0 ∧ coeff a.G 0 = 0 :=
  a.odd_zero (by norm_num)

@[local simp] theorem even2 : coeff a.V 2 = 0 ∧ coeff a.z 2 = 0 ∧ coeff a.G 2 = 0 :=
  a.odd_zero (by norm_num)

@[local simp] theorem even4 : coeff a.V 4 = 0 ∧ coeff a.z 4 = 0 ∧ coeff a.G 4 = 0 :=
  a.odd_zero (by norm_num)

@[local simp] theorem even6 : coeff a.V 6 = 0 ∧ coeff a.z 6 = 0 ∧ coeff a.G 6 = 0 :=
  a.odd_zero (by norm_num)

@[local simp] theorem even8 : coeff a.V 8 = 0 ∧ coeff a.z 8 = 0 ∧ coeff a.G 8 = 0 :=
  a.odd_zero (by norm_num)

@[local simp] theorem T1 : coeff a.T 1 = 0 := a.even_zero (by norm_num)
@[local simp] theorem T5 : coeff a.T 5 = 0 := a.even_zero (by norm_num)
@[local simp] theorem T7 : coeff a.T 7 = 0 := a.even_zero (by norm_num)
@[local simp] theorem T9 : coeff a.T 9 = 0 := a.even_zero (by norm_num)

@[local simp] private lemma velocity0 : coeff a.velocity 0 = 0 := by
  norm_num [velocity,product,Finset.sum_range_succ]

@[local simp] private lemma W0 : coeff a.W 0 = 1 := by
  norm_num [W,product,Finset.sum_range_succ]

@[local simp] private lemma V1 : coeff a.V 1 = 1 := by
  have h := a.Vlaw 0
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma velocity1 : coeff a.velocity 1 = 1 := by
  norm_num [velocity,product,Finset.sum_range_succ]

@[local simp] theorem z1 : coeff a.z 1 = 1/6 := by
  have h := a.zlaw 1
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 3

@[local simp] private lemma W1 : coeff a.W 1 = 0 := by
  norm_num [W,product,Finset.sum_range_succ]

@[local simp] private lemma F0_1 : coeff (a.F 0) 1 = 0 := by
  have h := a.Flaw 0 0
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma F1_1 : coeff (a.F 1) 1 = 0 := by
  have h := a.Flaw 1 0
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma F2_1 : coeff (a.F 2) 1 = 0 := by
  have h := a.Flaw 2 0
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma velocity2 : coeff a.velocity 2 = 0 := by
  norm_num [velocity,product,Finset.sum_range_succ]

@[local simp] private lemma W2 : coeff a.W 2 = -1/36 := by
  norm_num [W,product,Finset.sum_range_succ]

@[local simp] private lemma F0_2 : coeff (a.F 0) 2 = -a.slope/8 := by
  have h := a.Flaw 0 1
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 2

@[local simp] private lemma F1_2 : coeff (a.F 1) 2 = -a.bend/8 := by
  have h := a.Flaw 1 1
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 2

@[local simp] private lemma F2_2 : coeff (a.F 2) 2 = -a.third/8 := by
  have h := a.Flaw 2 1
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 2

@[local simp] private lemma V3 : coeff a.V 3 = -a.slope/24 := by
  have h := a.Vlaw 2
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 3

@[local simp] private lemma velocity3 : coeff a.velocity 3 = -a.slope/24 - 1/36 := by
  norm_num [velocity,product,Finset.sum_range_succ]
  ring

@[local simp] theorem z3 : coeff a.z 3 = a.slope/180 - 1/360 := by
  have h := a.zlaw 3
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 5

@[local simp] private lemma W3 : coeff a.W 3 = 0 := by
  norm_num [W,product,Finset.sum_range_succ]

@[local simp] private lemma F0_3 : coeff (a.F 0) 3 = 0 := by
  have h := a.Flaw 0 2
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma F1_3 : coeff (a.F 1) 3 = 0 := by
  have h := a.Flaw 1 2
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma velocity4 : coeff a.velocity 4 = 0 := by
  norm_num [velocity,product,Finset.sum_range_succ]

@[local simp] private lemma W4 : coeff a.W 4 = 1/1080 - a.slope/540 := by
  norm_num [W,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma F0_4 : coeff (a.F 0) 4 = a.slope^2/384 + a.slope/576 + a.bend/128 := by
  have h := a.Flaw 0 3
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 4

@[local simp] private lemma F1_4 : coeff (a.F 1) 4 =
    a.slope*a.bend/384 + a.bend/576 +
      a.third/128 := by
  have h := a.Flaw 1 3
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 4

@[local simp] private lemma V5 : coeff a.V 5 =
    a.slope^2/1920 + a.slope/2880 + a.bend/640 := by
  have h := a.Vlaw 4
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 5

@[local simp] private lemma velocity5 : coeff a.velocity 5 =
    a.slope^2/1920 - a.slope/2880 + a.bend/640 + 1/1080 := by
  norm_num [velocity,product,Finset.sum_range_succ]
  ring

@[local simp] theorem z5 : coeff a.z 5 =
    a.slope^2/5040 - a.slope/3780 - a.bend/3360 + 1/15120 := by
  have h := a.zlaw 5
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 7

@[local simp] private lemma W5 : coeff a.W 5 = 0 := by
  norm_num [W,product,Finset.sum_range_succ]

@[local simp] private lemma F0_5 : coeff (a.F 0) 5 = 0 := by
  have h := a.Flaw 0 4
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma velocity6 : coeff a.velocity 6 = 0 := by
  norm_num [velocity,product,Finset.sum_range_succ]

@[local simp] private lemma W6 : coeff a.W 6 =
    -11*a.slope^2/113400 + a.slope/8400 + a.bend/10080 - 1/33600 := by
  norm_num [W,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma F0_6 : coeff (a.F 0) 6 =
    -a.slope^3/46080 + a.slope^2/69120 - a.slope*a.bend/2560 - a.slope/25920 - a.bend/4608 -
      a.third/3072 := by
  have h := a.Flaw 0 5
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 6

@[local simp] private lemma V7 : coeff a.V 7 =
    -a.slope^3/322560 + a.slope^2/483840 - a.slope*a.bend/17920 - a.slope/181440 - a.bend/32256 -
      a.third/21504 := by
  have h := a.Vlaw 6
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 7

@[local simp] private lemma velocity7 : coeff a.velocity 7 =
    -a.slope^3/322560 - 13*a.slope^2/403200 - a.slope*a.bend/17920 + 79*a.slope/1209600 + a.bend/40320 -
      a.third/21504 - 1/33600 := by
  norm_num [velocity,product,Finset.sum_range_succ]
  ring

@[local simp] theorem z7 : coeff a.z 7 =
    a.slope^3/151200 - a.slope^2/60480 - 37*a.slope*a.bend/2419200 + a.slope/100800 + 59*a.bend/3628800 +
      a.third/96768 - 1/604800 := by
  have h := a.zlaw 7
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 9

@[local simp] private lemma A0 : coeff a.A 0 = 1 := by
  norm_num [A,product,Finset.sum_range_succ]

@[local simp] private lemma B0 : coeff a.B 0 = 1 := by
  norm_num [B,product,Finset.sum_range_succ]

@[local simp] private lemma Z2_0 : coeff a.Z2 0 = 0 := by
  norm_num [Z2,product,Finset.sum_range_succ]

@[local simp] private lemma Z3_0 : coeff a.Z3 0 = 0 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem T0 : coeff a.T 0 = 0 := by
  have h := a.Tlaw 0
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (0/3-1)

@[local simp] private lemma q1 : coeff a.q 1 = 1/6 := by
  have h := a.Qlaw 0
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 1

@[local simp] private lemma A1 : coeff a.A 1 = 0 := by
  norm_num [A,product,Finset.sum_range_succ]

@[local simp] private lemma Z2_1 : coeff a.Z2 1 = 0 := by
  norm_num [Z2,product,Finset.sum_range_succ]

@[local simp] private lemma Z3_1 : coeff a.Z3 1 = 0 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem G1 : coeff a.G 1 = 0 := by
  have h := a.Glaw 1
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (1/6-1)

@[local simp] private lemma q2 : coeff a.q 2 = 1/24 := by
  have h := a.Qlaw 1
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 2

@[local simp] private lemma A2 : coeff a.A 2 = 1/72 := by
  norm_num [A,product,Finset.sum_range_succ]

@[local simp] private lemma B2 : coeff a.B 2 = 1/18 := by
  norm_num [B,product,Finset.sum_range_succ]

@[local simp] private lemma Z2_2 : coeff a.Z2 2 = 1/36 := by
  norm_num [Z2,product,Finset.sum_range_succ]

@[local simp] private lemma Z3_2 : coeff a.Z3 2 = 0 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem T2 : coeff a.T 2 = 2/3 := by
  have h := a.Tlaw 2
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (2/3-1)

@[local simp] private lemma q3 : coeff a.q 3 = 17/2160 - a.slope/90 := by
  have h := a.Qlaw 2
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 3

@[local simp] private lemma A3 : coeff a.A 3 = 1/270 - a.slope/60 := by
  norm_num [A,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z2_3 : coeff a.Z2 3 = 0 := by
  norm_num [Z2,product,Finset.sum_range_succ]

@[local simp] private lemma Z3_3 : coeff a.Z3 3 = 1/216 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem G3 : coeff a.G 3 = -4/9 := by
  have h := a.Glaw 3
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (3/6-1)

@[local simp] private lemma q4 : coeff a.q 4 = 7/10368 := by
  have h := a.Qlaw 3
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 4

@[local simp] private lemma A4 : coeff a.A 4 = a.slope/1080 - 1/5760 := by
  norm_num [A,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma B4 : coeff a.B 4 = 11/6480 - a.slope/540 := by
  norm_num [B,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z2_4 : coeff a.Z2 4 = a.slope/540 - 1/1080 := by
  norm_num [Z2,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z3_4 : coeff a.Z3 4 = 0 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem T4 : coeff a.T 4 = 19/540 - 4*a.slope/45 := by
  have h := a.Tlaw 4
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (4/3-1)

@[local simp] private lemma q5 : coeff a.q 5 =
    -a.slope^2/2520 + a.slope/15120 + a.bend/1680 + 17/241920 := by
  have h := a.Qlaw 4
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 5

@[local simp] private lemma A5 : coeff a.A 5 =
    -a.slope^2/1680 + a.slope/10080 + a.bend/1120 + 1/136080 := by
  norm_num [A,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z2_5 : coeff a.Z2 5 = 0 := by
  norm_num [Z2,product,Finset.sum_range_succ]

@[local simp] private lemma Z3_5 : coeff a.Z3 5 = a.slope/2160 - 1/4320 := by
  norm_num [Z3,product,Finset.sum_range_succ]
  ring

@[local simp] theorem G5 : coeff a.G 5 = 2/135 - 8*a.slope/45 := by
  have h := a.Glaw 5
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (5/6-1)

@[local simp] private lemma q6 : coeff a.q 6 =
    a.slope^2/10800 - a.slope/24300 + 187/18662400 := by
  have h := a.Qlaw 5
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / 6

@[local simp] private lemma A6 : coeff a.A 6 =
    17*a.slope^2/90720 - a.slope/12096 - a.bend/20160 + 239/26127360 := by
  norm_num [A,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma B6 : coeff a.B 6 =
    83*a.slope^2/226800 - 41*a.slope/170100 + a.bend/10080 + 211/4082400 := by
  norm_num [B,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z2_6 : coeff a.Z2 6 =
    11*a.slope^2/113400 - a.slope/8400 - a.bend/10080 + 1/33600 := by
  norm_num [Z2,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z3_6 : coeff a.Z3 6 = 0 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem T6 : coeff a.T 6 =
    a.slope^2/378 - 13*a.slope/5670 + a.bend/630 + 277/544320 := by
  have h := a.Tlaw 6
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (6/3-1)

@[local simp] private lemma Z2_7 : coeff a.Z2 7 = 0 := by
  norm_num [Z2,product,Finset.sum_range_succ]

@[local simp] private lemma Z3_7 : coeff a.Z3 7 =
    29*a.slope^2/907200 - 17*a.slope/453600 - a.bend/40320 + 17/1814400 := by
  norm_num [Z3,product,Finset.sum_range_succ]
  ring

@[local simp] theorem G7 : coeff a.G 7 =
    191*a.slope^2/4725 - 358*a.slope/14175 - a.bend/105 + 257/85050 := by
  have h := a.Glaw 7
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (7/6-1)

@[local simp] private lemma Z2_8 : coeff a.Z2 8 =
    a.slope^3/226800 - 13*a.slope^2/1360800 - 61*a.slope*a.bend/7257600 + a.slope/181440 + 11*a.bend/1555200 +
      a.third/290304 - 1/1088640 := by
  norm_num [Z2,product,Finset.sum_range_succ]
  ring

@[local simp] private lemma Z3_8 : coeff a.Z3 8 = 0 := by
  norm_num [Z3,product,Finset.sum_range_succ]

@[local simp] theorem T8 : coeff a.T 8 =
    -a.slope^3/18900 + a.slope^2/32400 - 19*a.slope*a.bend/151200 - a.slope/90720 + a.bend/28350 -
      a.third/30240 + 409/195955200 := by
  have h := a.Tlaw 8
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (8/3-1)

@[local simp] private lemma Z3_9 : coeff a.Z3 9 =
    149*a.slope^3/81648000 - 199*a.slope^2/54432000 - 17*a.slope*a.bend/5806080 + a.slope/486000 + 19*a.bend/8709120 +
      a.third/1161216 - 1/2916000 := by
  norm_num [Z3,product,Finset.sum_range_succ]
  ring

@[local simp] theorem G9 : coeff a.G 9 =
    -221*a.slope^3/85050 + 41*a.slope^2/14175 - a.slope*a.bend/9072 - 131*a.slope/127575 - 11*a.bend/68040 +
      a.third/9072 + 97/918540 := by
  have h := a.Glaw 9
  norm_num [product,Finset.sum_range_succ] at h
  linear_combination h / (9/6-1)

def data := (a.slope,a.bend)

def Ztop (k : Plane) := k.1^3/151200 - k.1^2/60480 - 37*k.1*k.2/2419200 + k.1/100800 +
  59*k.2/3628800 - 1/604800
def Ttop (k : Plane) := -k.1^3/18900 + k.1^2/32400 - 19*k.1*k.2/151200 - k.1/90720 +
  k.2/28350 + 409/195955200
def Gtop (k : Plane) := -221*k.1^3/85050 + 41*k.1^2/14175 - k.1*k.2/9072 - 131*k.1/127575 -
  11*k.2/68040 + 97/918540

/-- The Taylor polynomial up to the first term containing the
third force derivative. -/
def terms (j : Jet) (f : Series) (l : ℝ) :=
  ∀ t, ∑ i ∈ Finset.range (j.n+7), t^i*coeff f i = j.value (t,a.data) (l+j.sζ*a.third)

theorem z_terms : a.terms Jet.z a.z (Ztop a.data) := by
  intro t
  norm_num [Jet.z,Jet.value,Jet.shape,Finset.sum_range_succ,Ztop,data]
  ring

theorem T_terms : a.terms Jet.T a.T (Ttop a.data) := by
  intro t
  norm_num [Jet.T,Jet.value,Jet.shape,Finset.sum_range_succ,Ttop,data]
  ring

theorem G_terms : a.terms Jet.G a.G (Gtop a.data) := by
  intro t
  norm_num [Jet.G,Jet.value,Jet.shape,Finset.sum_range_succ,Gtop,data]
  ring

theorem remainder {j : Jet} {f : Series} {l : ℝ} (h : a.terms j f l) :
    ∃ W : ℝ → ℝ, ContDiffAt ℝ ω W 0 ∧ W 0 = l+j.sζ*a.third ∧
      ∀ᶠ t in 𝓝 0, f t = j.value (t,a.data) (W t) := by
  obtain ⟨F,hF,he⟩ := f.smooth.analyticAt.exists_eventuallyEq_sum_add_pow_mul (j.n+7)
  refine ⟨fun t => l+j.sζ*a.third+t*F t,contDiffAt_const.add (contDiffAt_id.mul hF.contDiffAt),
    by simp,?_⟩
  filter_upwards [he] with t ht
  have hh (i : ℕ) : (t^i / i.factorial) • iteratedDeriv i f.f 0 = t^i*coeff f i := by
    rw [smul_eq_mul,coeff]; ring
  simp_rw [hh] at ht
  rw [h t,smul_eq_mul] at ht
  rw [ht,Jet.value,Jet.value,pow_add]
  ring

end Taylor.Motion

namespace Jet

open Taylor

variable {a : Motion} {s : Series} {j : Jet} {l : ℝ} {f : Data → ℝ} {g : ℝ → ℝ}
    {k : Plane} (F : j.Expansion f k)

theorem leading (hd : a.data = k) (hz : a.third = 0) (h : a.terms j s l)
    (hf : s.f =ᶠ[𝓝[>] 0] fun t => f (t,k)) : F.R (0,k) = l := by
  obtain ⟨W,hW,h₀,he⟩ := a.remainder h
  have hlin : Continuous (fun t : ℝ => (t,k)) := continuous_id.prodMk continuous_const
  have hh : (fun t => F.R (t,k)) =ᶠ[𝓝[>] 0] W := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hf,self_mem_nhdsWithin,
      ((hlin.tendsto 0).eventually F.near).filter_mono nhdsWithin_le_nhds] with t he hf hp hm
    rw [hf,hm hp,hd,value,value] at he
    have hn := (show 0 < t from hp).ne'
    simp only [mul_right_inj' (pow_ne_zero j.n hn),mul_right_inj' (pow_ne_zero 2 hn),
      mul_right_inj' (pow_ne_zero 4 hn),add_right_inj] at he
    exact he
  have hr : Tendsto (fun t => F.R (t,k)) (𝓝[>] 0) (𝓝 (F.R (0,k))) :=
    (F.smooth.continuousAt.tendsto.comp (hlin.tendsto 0)).mono_left nhdsWithin_le_nhds
  simpa only [h₀,hz,mul_zero,add_zero] using
    tendsto_nhds_unique (hr.congr' hh) (hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem measured (hd : a.data = k) (h : a.terms j s l) (hl : F.R (0,k) = l)
    (hg : s.f =ᶠ[𝓝[>] 0] g) : Nonempty (Measured F g a.third) := by
  obtain ⟨W,hW,h₀,he⟩ := a.remainder h
  rw [hd] at he
  exact ⟨⟨W,hW.of_le le_top,hl.symm ▸ h₀,hg.symm.trans (he.filter_mono nhdsWithin_le_nhds)⟩⟩

end Jet

namespace Models

open Taylor Taylor.Physical

variable {m : Models} {k : Plane} {M τ : ℝ → ℝ} {E : ℝ}

/-- Compatibility with normalized quadratic motion. Only a short
positive arc is needed. -/
structure Reference (m : Models) (k : Plane) where
  a : Motion
  shape : a.data = k
  quadratic : a.third = 0
  actual : ∀ᶠ t in 𝓝[>] 0, a.z t = m.z (t,k) ∧ a.T t = m.T (t,k) ∧ a.G t = m.G (t,k)

theorem tested (q : m.Germs k) (s : m.Reference k)
    (v : Response.Traversal M τ E) (c : v.Continuation)
    (hd : (v.slope v.h,row v 2 v.h) = k) : Nonempty (Tested q v (row v 3 v.h)) := by
  obtain ⟨r⟩ := v.analyticResponses c
  let b := motion r (height v c)
  have hb : b.data = k := by
    change (row v 1 (r.X 0),row v 2 (r.X 0)) = _
    rw [r.start.1,one v c,hd]
  have ht : b.third = row v 3 v.h := by change row v 3 (r.X 0) = _; rw [r.start.1]
  have hz := Jet.leading q.z s.shape s.quadratic s.a.z_terms (s.actual.mono fun _ h => h.1)
  have hT := Jet.leading q.T s.shape s.quadratic s.a.T_terms (s.actual.mono fun _ h => h.2.1)
  have hG := Jet.leading q.G s.shape s.quadratic s.a.G_terms (s.actual.mono fun _ h => h.2.2)
  rw [s.shape.trans hb.symm] at hz hT hG
  have he := r.actual
  obtain ⟨z⟩ := Jet.measured q.z hb b.z_terms hz (he.mono fun _ h => h.2.2.1)
  obtain ⟨T⟩ := Jet.measured q.T hb b.T_terms hT (he.mono fun _ h => h.2.2.2.1)
  obtain ⟨G⟩ := Jet.measured q.G hb b.G_terms hG (he.mono fun _ h => h.2.2.2.2)
  rw [←ht]
  exact ⟨⟨z,T,G⟩⟩

end Models

end
end FourCycles.Quarter
