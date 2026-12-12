module

public import FourCycles.StableSign

@[expose] public section

/-! # Rational rate and shift inequalities for the larger indices (§9) -/

namespace FourCycles.One.Stable.Cert.Large
open Set FourCycles.Packing Poly
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

abbrev P4 := Poly 4

def pb (M D A B T Z : P4) :=
  (T-2*Z)*((M+2*D)*D*B*T^2+M*(M+2*D)*(A-B)*T*Z+A*M*D*Z^2)
def pd (M D A B T Z : P4) :=
  M*(M+2*D)*(B*T-A*Z)*(Z+T)^2
def ps (M D A B T Z : P4) :=
  100*(M+D)^4*(M-2*D)*(T-2*Z)*T^3*B^2-
    (2*M-D)^2*(57*pd M D A B T Z-100*pb M D A B T Z)*(D*B*T+M*A*Z)

def pair (s u v r : P4) :=
  let M := 2+s
  let B := 1+u
  let A := M+(1+2*M)*u
  let X := 2*v
  let Z := 1+v
  let Y := (1+2*M)*B+A*r
  let W := (1+r)*B
  pb M 1 A B X Z*pd M 1 A B Y W - pb M 1 A B Y W*pd M 1 A B X Z

def lower (s u v : P4) :=
  let M := 2+s
  let X := 2*v
  let Z := 1+v
  100*pb M 1 (M+u) 1 X Z-57*pd M 1 (M+u) 1 X Z

def shift (big : Bool) (s u v : P4) :=
  let M := 15+7*s
  if big then
    let A := 7+2*M+7*u
    ps M 7 A 7 (A+7*v) 7
  else ps M 7 (M+(7+2*M)*u) (7*(1+u)) (7+2*M+7*v) 7

theorem pair_check : Test 64 (pair (var 0) (var 1) (var 2) (var 3)-var 1) := by
  decide +kernel

theorem lower_check : Test 370 ((1+8*var 2)^100*lower (var 0) (var 1) (var 2)-1) := by
  decide +kernel

theorem shift_check (big : Bool) : Test 100 (shift big (var 0) (var 1) (var 2)-1) := by
  cases big <;> decide +kernel

noncomputable section

def pbR (M D A B T Z : ℝ) :=
  (T-2*Z)*((M+2*D)*D*B*T^2+M*(M+2*D)*(A-B)*T*Z+A*M*D*Z^2)
def pdR (M D A B T Z : ℝ) :=
  M*(M+2*D)*(B*T-A*Z)*(Z+T)^2
def psR (M D A B T Z : ℝ) :=
  100*(M+D)^4*(M-2*D)*(T-2*Z)*T^3*B^2-
    (2*M-D)^2*(57*pdR M D A B T Z-100*pbR M D A B T Z)*(D*B*T+M*A*Z)

def pairR (s u v r : ℝ) :=
  let M := 2+s
  let B := 1+u
  let A := M+(1+2*M)*u
  let X := 2*v
  let Z := 1+v
  let Y := (1+2*M)*B+A*r
  let W := (1+r)*B
  pbR M 1 A B X Z*pdR M 1 A B Y W - pbR M 1 A B Y W*pdR M 1 A B X Z

def lowerR (s u v : ℝ) :=
  let M := 2+s
  let X := 2*v
  let Z := 1+v
  100*pbR M 1 (M+u) 1 X Z-57*pdR M 1 (M+u) 1 X Z

def shiftR (big : Bool) (s u v : ℝ) :=
  let M := 15+7*s
  if big then
    let A := 7+2*M+7*u
    psR M 7 A 7 (A+7*v) 7
  else psR M 7 (M+(7+2*M)*u) (7*(1+u)) (7+2*M+7*v) 7

variable {s u v r M D A B T Z m a t x y : ℝ}

private theorem pair_pos (hs : 0 ≤ s) (hu : 0 < u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    0 < pairR s u v r := by
  have he := sound pair_check (x := ![s,u,v,r]) (by intro i;fin_cases i <;> simp [hs,hu.le,hv,hr])
  rw [eval_sub,sub_nonneg,eval_var] at he
  have hh := hu.trans_le he
  simpa [pair,pairR,pb,pbR,pd,pdR] using hh

private theorem lower_pos (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < lowerR s u v := by
  have he := sound lower_check (x := ![s,u,v,0]) (by intro i;fin_cases i <;> simp [hs,hu,hv])
  rw [eval_sub,sub_nonneg,eval_one,eval_mul] at he
  have hh := pos_of_mul_pos_right (zero_lt_one.trans_le he)
    (by simp only [eval_pow,eval_add,eval_mul,eval_one,eval_ofNat,eval_var];positivity)
  simpa [lower,lowerR,pb,pbR,pd,pdR] using hh

private theorem shift_pos (big : Bool) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < shiftR big s u v := by
  have he := sound (shift_check big) (x := ![s,u,v,0]) (by intro i;fin_cases i <;> simp [hs,hu,hv])
  rw [eval_sub,sub_nonneg,eval_one] at he
  have hh := zero_lt_one.trans_le he
  cases big <;> simpa [shift,shiftR,ps,psR,pb,pbR,pd,pdR] using hh

def bn (m a t : ℝ) := (t-2)*num m a t
def bd (m a t : ℝ) := m*(m+2)*(t-a)*(1+t)^2
def sc (m a t : ℝ) :=
  100*(m+1)^4*(m-2)*(t-2)*t^3-(2*m-1)^2*(57*bd m a t-100*bn m a t)*(t+m*a)

private theorem pb_eq (hM : M = m*D) (hA : A = a*B) (hT : T = t*Z) :
    pbR M D A B T Z = D^2*B*Z^3*bn m a t := by
  rw [hM,hA,hT];unfold pbR bn num;ring

private theorem pd_eq (hM : M = m*D) (hA : A = a*B) (hT : T = t*Z) :
    pdR M D A B T Z = D^2*B*Z^3*bd m a t := by
  rw [hM,hA,hT];unfold pdR bd;ring

private theorem ps_eq (hM : M = m*D) (hA : A = a*B) (hT : T = t*Z) :
    psR M D A B T Z = D^5*B^2*Z^4*sc m a t := by
  unfold psR sc
  rw [pb_eq hM hA hT,pd_eq hM hA hT,hM,hA,hT];ring

def ratio (m a t : ℝ) := bn m a t/bd m a t

theorem bd_neg (hm : 0 < m) (ht : t ∈ Ioo 0 a) : bd m a t < 0 := by
  have := ht.1
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht.2)) (by positivity)

theorem bd_pos (hm : 0 < m) (ha : 0 < a) (ht : a < t) : 0 < bd m a t := by
  have := ha.trans ht
  have := sub_pos.mpr ht
  unfold bd;positivity

private theorem var_exists {a t b : ℝ} (ha : a < t) (hb : t < b) :
    ∃ s > 0, a+b*s=t*(1+s) := by
  have := sub_pos.mpr hb
  refine ⟨(t-a)/(b-t),div_pos (sub_pos.mpr ha) this,?_⟩
  field_simp;ring

theorem initial (hm : 2 ≤ m) (ha : m < a) (hx : x ∈ Ioo 0 2)
    (hy : y ∈ Ioc a (1+2*m)) : ratio m a x < ratio m a y := by
  obtain ⟨u,hu,hB⟩ := var_exists ha (hy.1.trans_le hy.2)
  obtain ⟨v,hv,hX⟩ := var_exists hx.1 hx.2
  rw [zero_add] at hX
  let r := (1+2*m-y)/(y-a)
  have hz := sub_pos.mpr hy.1
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hy.2) hz.le
  have hh : 1+2*m+a*r = y*(1+r) := by unfold r;field_simp;ring
  let M := 2+(m-2)
  let B := 1+u
  let A := M+(1+2*M)*u
  let X := 2*v
  let Z := 1+v
  let Y := (1+2*M)*B+A*r
  let W := (1+r)*B
  have hM : M = m*1 := by unfold M;ring
  have hA : A = a*B := by unfold A;rw [hM,mul_one];exact hB
  have hY : Y = y*W := by unfold Y W;rw [hA,hM];linear_combination B*hh
  have h : 0 < pbR M 1 A B X Z*pdR M 1 A B Y W-pbR M 1 A B Y W*pdR M 1 A B X Z :=
    pair_pos (sub_nonneg.mpr hm) hu hv.le hr
  change X = x*Z at hX
  rw [pb_eq hM hA hX,pd_eq hM hA hY,pb_eq hM hA hY,pd_eq hM hA hX] at h
  have h' : 0 < (B^2*Z^3*W^3)*(bn m a x*bd m a y-bn m a y*bd m a x) := by
    convert! h using 1;ring
  have hp := pos_of_mul_pos_right h' (by unfold W B Z;positivity)
  have hd := bd_neg (by linarith : 0 < m) ⟨hx.1,(hx.2.trans_le hm).trans ha⟩
  have he := bd_pos (by linarith : 0 < m) (by linarith : 0 < a) hy.1
  unfold ratio
  rw [←neg_div_neg_eq (bn m a x), div_lt_div_iff₀ (neg_pos.mpr hd) he]
  linarith only [hp]

theorem uniform (hm : 2 ≤ m) (ha : m < a) (hx : x ∈ Ioo 0 2) : ratio m a x < 57/100 := by
  obtain ⟨v,hv,hX⟩ := var_exists hx.1 hx.2
  rw [zero_add] at hX
  have hM : 2+(m-2) = m*1 := by ring
  have hA : 2+(m-2)+(a-m) = a*1 := by ring
  have h := lower_pos (sub_nonneg.mpr hm) (sub_pos.mpr ha).le hv.le
  simp only [lowerR,pb_eq hM hA hX,pd_eq hM hA hX,one_pow,one_mul] at h
  have h' : 0 < (1+v)^3*(100*bn m a x-57*bd m a x) := by convert! h using 1;ring
  have hp := pos_of_mul_pos_right h' (by positivity)
  have hd := bd_neg (by linarith : 0 < m) ⟨hx.1,(hx.2.trans_le hm).trans ha⟩
  rw [ratio,div_lt_iff_of_neg hd]
  linarith only [hp]

theorem shift_bound (hm : 15/7 ≤ m) (ha : m < a) (hy : a < y) (h₁ : 1+2*m < y) :
    0 < sc m a y := by
  let s := m-15/7
  let M := 15+7*s
  have hs : 0 ≤ s := sub_nonneg.mpr hm
  have hM : M = m*7 := by unfold M s;ring
  rcases lt_or_ge a (1+2*m) with h | h
  · obtain ⟨u,hu,hB⟩ := var_exists ha h
    let v := y-(1+2*m)
    let A := M+(7+2*M)*u
    let B := 7*(1+u)
    let T := 7+2*M+7*v
    have hA : A = a*B := by unfold A B;rw [hM];linear_combination 7*hB
    have hT : T = y*7 := by unfold T v;rw [hM];ring
    have hh : 0 < psR M 7 A B T 7 := shift_pos false hs hu.le (sub_pos.mpr h₁).le
    rw [ps_eq hM hA hT] at hh
    exact pos_of_mul_pos_right hh (by positivity)
  let u := a-(1+2*m)
  let v := y-a
  let A := 7+2*M+7*u
  let T := A+7*v
  have hA : A = a*7 := by unfold A u;rw [hM];ring
  have hT : T = y*7 := by unfold T v;rw [hA];ring
  have hh : 0 < psR M 7 A 7 T 7 := shift_pos true hs (sub_nonneg.mpr h) (sub_pos.mpr hy).le
  rw [ps_eq hM hA hT] at hh
  exact pos_of_mul_pos_right hh (by positivity)

end
end FourCycles.One.Stable.Cert.Large
