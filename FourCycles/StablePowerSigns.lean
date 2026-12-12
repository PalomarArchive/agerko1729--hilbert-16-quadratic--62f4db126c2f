module

public import FourCycles.StablePowerPacked

@[expose] public section

/-! # Logarithmic derivatives of the regular slope deficit -/

namespace FourCycles.One.Stable.Power
open Set Cert
noncomputable section
set_option maxHeartbeats 1000000

def ξ (c : ℝ) := 2*c/(3+c)

structure Shape (m a b c : ℝ) : Prop where
  mpos : 0 < m
  small : m < 2
  apos : 0 < a
  rad : a < Cert.rad m
  roots : b*c = 1 + m*(b + c + 2)
  bot : m < b
  top : b < 2*m+1
  sorted : a ≤ b

def power (m b : ℝ) := m/(1+m) * (1-max 0 (b-Cert.rad m)/8)

def Z (x y : ℝ) := x/(x-y)
def J (a b c x : ℝ) := 2-3*Z x (-1)+Z x b+Z x c-Z x a
def V (x y : ℝ) := Z x y*(1-Z x y)
def N (a b c x : ℝ) := -3*V x (-1)+V x b+V x c-V x a
def testSign (a b c x q e : ℝ) :=
  e*(J a b c x)^2 - (1+q-Z x (-1)-Z x a)*J a b c x - N a b c x

variable {m a b c x s j u v : ℝ}

theorem Shape.cpos (h : Shape m a b c) : 2*m+1 < c := by
  have := mul_pos (show 0 < 1+m by linarith [h.mpos]) (sub_pos.mpr h.top)
  apply lt_of_mul_lt_mul_left (a := b-m) _ (sub_nonneg.mpr h.bot.le)
  nlinarith only [this,h.roots]

theorem Shape.exponent (h : Shape m a b c) : 0 < power m b := by
  have hm := h.mpos
  have ht : max 0 (b-Cert.rad m) < 8 :=
    max_lt (by norm_num) (by linarith [h.apos,h.rad,h.top,h.small])
  exact mul_pos (by positivity) (by linarith)

private theorem normalized {e M D H W A L B F C K T R : ℝ} (f : Bool)
    (hm : 0 < m) (hx : 0 < x) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hM : M=m*D) (hA : A=a*L) (hB : B=b*F) (hC : C=c*K)
    (hT : T=x*R) (hH : H=e*W*(M+D)) :
    let P := (T*L-A*R)*(T*F-B*R)*(T*K-C*R)*(T+R)
    testR M D H W A L B F C K T R f =
      if f then P*J a b c x else W*(M+D)*P^2*testSign a b c x (1/(1+m)) e := by
  let h := T*L-A*R
  let k := T*F-B*R
  let i := T*K-C*R
  let d := T+R
  let P := h*k*i*d
  have fact (y l : ℝ) (hy : x ≠ y) : Z x y*(T*l-y*l*R) = T*l := by
    rw [Z,hT]
    field_simp
  have aeq : Z x a*h = T*L := by simpa only [h,hA] using fact a L hxa
  have beq : Z x b*k = T*F := by simpa only [k,hB] using fact b F hxb
  have ceq : Z x c*i = T*K := by simpa only [i,hC] using fact c K hxc
  have leq : Z x (-1)*d = T := by simpa [d] using fact (-1) 1 (by linarith)
  have a' : T*L*k*i*d = Z x a*P := by rw [←aeq];unfold P;ring
  have b' : T*F*h*i*d = Z x b*P := by rw [←beq];unfold P;ring
  have c' : T*K*h*k*d = Z x c*P := by rw [←ceq];unfold P;ring
  have l' : T*h*k*i = Z x (-1)*P := by rw [←leq];unfold P;ring
  let jj := 2*P-3*(T*h*k*i)+T*F*h*i*d+T*K*h*k*d-T*L*k*i*d
  let nn := -3*(T*h*k*i)*(P-T*h*k*i)+(T*F*h*i*d)*(P-T*F*h*i*d)+
    (T*K*h*k*d)*(P-T*K*h*k*d)-(T*L*k*i*d)*(P-T*L*k*i*d)
  have j' : jj = P*J a b c x := by unfold jj J;rw [a',b',c',l'];ring
  have n' : nn = P^2*N a b c x := by unfold nn N V;rw [a',b',c',l'];ring
  have m' : M+2*D = (1+1/(1+m))*(M+D) := by rw [hM];field_simp;ring
  cases f
  · change H*jj^2-W*((M+2*D)*P-(M+D)*(T*h*k*i+T*L*k*i*d))*jj-W*(M+D)*nn = _
    change _ = W*(M+D)*P^2*testSign a b c x (1/(1+m)) e
    rw [j',n',hH,m',l',a',testSign]
    ring
  exact j'

private structure Spec (m a b c : ℝ) (hi : Bool) (s j u : ℝ) : Prop where
  spos : 0 < s
  jpos : 0 ≤ j
  upos : 0 ≤ u
  jplus : hi = false → 0 < j
  M : 2*s = m*(1+s)
  B : (if hi then (2*m+1)*(2+(m+3)*j) else m*(m+3)+2*(2*m+1)*j) =
    b*((m+3)*(1+j))
  C : (if hi then (2*m+1)*(3+(m+3)*j) else (m+1)*(m+3)+3*j*(2*m+1)) =
    c*(if hi then 2-m+(m+3)*j else (2-m)*j)
  A : (if hi then rad m else b) = a*(1+u)
  H : max 0 (b-Cert.rad m) * ((m+3)*(1+j)) = if hi then (2*m+1)*(m+1)*j else 0

private theorem Shape.spec (h : Shape m a b c) :
    ∃ hi s j u, Spec m a b c hi s j u := by
  let s := m/(2-m)
  have hm := h.mpos
  have ha := h.apos
  have hsm := sub_pos.mpr h.small
  have hs : 0 < s := div_pos hm hsm
  have hM : 2*s = m*(1+s) := by unfold s;field_simp;ring
  have hR : Cert.rad m*(m+3) = 4*m+2 := by unfold Cert.rad;field_simp
  by_cases hr : Cert.rad m ≤ b
  · let j := (b-Cert.rad m)/(2*m+1-b)
    let u := (Cert.rad m-a)/a
    have hj : j*(2*m+1-b) = b-Cert.rad m := div_mul_cancel₀ _ (sub_pos.mpr h.top).ne'
    have hb : (2*m+1)*(2+(m+3)*j) = b*((m+3)*(1+j)) := by
      linear_combination (m+3)*hj - hR
    refine ⟨true,s,j,u,hs,div_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h.top.le),
      (div_pos (sub_pos.mpr h.rad) ha).le,by simp,hM,hb,?_,?_,?_⟩
    · change (2*m+1)*(3+(m+3)*j) = c*(2-m+(m+3)*j)
      apply mul_left_cancel₀ (by linarith : m+1 ≠ 0)
      linear_combination (m-c)*hb - (m+3)*(1+j)*h.roots
    · change Cert.rad m = a*(1+u)
      unfold u;field_simp;ring
    change max 0 (b-Cert.rad m)*((m+3)*(1+j)) = (2*m+1)*(m+1)*j
    rw [max_eq_right (sub_nonneg.mpr hr)]
    linear_combination -hb - (1+j)*hR
  let j := (b-m)/(Cert.rad m-b)
  let u := (b-a)/a
  have hj' : 0 < j := div_pos (sub_pos.mpr h.bot) (sub_pos.mpr (lt_of_not_ge hr))
  have hj : j*(Cert.rad m-b) = b-m := div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (lt_of_not_ge hr)))
  have hb : m*(m+3)+2*(2*m+1)*j = b*((m+3)*(1+j)) := by
    linear_combination (m+3)*hj - j*hR
  refine ⟨false,s,j,u,hs,hj'.le,div_nonneg (sub_nonneg.mpr h.sorted) ha.le,
    fun _ => hj',hM,hb,?_,?_,?_⟩
  · change (m+1)*(m+3)+3*j*(2*m+1) = c*((2-m)*j)
    apply mul_left_cancel₀ (by linarith : m+1 ≠ 0)
    linear_combination (m-c)*hb - (m+3)*(1+j)*h.roots
  · change b = a*(1+u)
    unfold u;field_simp;ring
  simp [max_eq_left (sub_nonpos.mpr (le_of_not_ge hr))]

private theorem eval_test (h : Shape m a b c) {hi : Bool} (w : Spec m a b c hi s j u)
    (left first : Bool) (hf : first = true → left = true)
    (hx : if left then x ∈ Ioo 0 a else x ∈ Ioo (max b (ξ c)) c) :
    if first then 0 < J a b c x
    else if left then testSign a b c x (1/(1+m)) (power m b) < 0
    else 0 < testSign a b c x (1/(1+m)) (power m b) := by
  let M := 2*s
  let D := 1+s
  let E := 2*M+D
  let G := M+3*D
  let F := D*G*(1+j)
  let B := if hi then E*(2*D+G*j) else M*G+2*D*E*j
  let C := if hi then E*(3*D+G*j) else (M+D)*G+3*j*D*E
  let K := if hi then D*(2*D-M+G*j) else D*(2*D-M)*j
  let A := if hi then 2*E else B
  let L := (if hi then G else F)*(1+u)
  let W := if hi then 8*F else 1
  let H := if hi then M*(W-E*(M+D)*j) else M
  have hm := h.mpos
  have ha := h.apos
  have hb := hm.trans h.bot
  have hbc := h.top.trans h.cpos
  have hc := hb.trans hbc
  have hs := w.spos
  have hj := w.jpos
  have hu := w.upos
  have hM : M=m*D := w.M
  have hm' : 0 < M := by positivity
  have hd : 0 < D := by positivity
  have hg : 0 < G := by positivity
  have hf' : 0 < F := by positivity
  have hw : 0 < W := by unfold W;split <;> positivity
  have hl : 0 < L := by unfold L;split <;> positivity
  have hk : 0 < K := by
    have hi' : 0 < 2*D-M := by unfold M D;linarith
    cases hi
    · have := w.jplus rfl
      exact mul_pos (mul_pos hd hi') this
    exact mul_pos hd (add_pos_of_pos_of_nonneg hi' (mul_nonneg hg.le hj))
  have hB : B=b*F := by
    have r := w.B
    unfold B F E G
    rw [hM]
    cases hi <;> simp only [Bool.false_eq_true,↓reduceIte] at r ⊢ <;>
      linear_combination D^2*r
  have hC : C=c*K := by
    have r := w.C
    unfold C K E G
    rw [hM]
    cases hi <;> simp only [Bool.false_eq_true,↓reduceIte] at r ⊢ <;>
      linear_combination D^2*r
  have hA : A=a*L := by
    have r := w.A
    cases hi
    · change b = a*(1+u) at r
      change B = a*(F*(1+u))
      rw [hB,r];ring
    change rad m = a*(1+u) at r
    change 2*E = a*(G*(1+u))
    unfold E G
    rw [hM]
    have rz : 4*m+2 = a*(1+u)*(m+3) := (div_eq_iff (by positivity)).mp r
    linear_combination D*rz
  have hH : H = power m b*W*(M+D) := by
    have r := w.H
    have p : power m b*(1+m) = m*(1-max 0 (b-rad m)/8) := by
      unfold power;field_simp
    cases hi
    · change max 0 (b-rad m)*((m+3)*(1+j)) = 0 at r
      have hz : max 0 (b-rad m) = 0 :=
        (mul_eq_zero.mp r).resolve_right (by positivity)
      rw [hz] at p
      change M = power m b*1*(M+D)
      rw [hM]
      linear_combination -D*p
    change max 0 (b-rad m)*((m+3)*(1+j)) = (2*m+1)*(m+1)*j at r
    change M*(8*F-E*(M+D)*j) = power m b*(8*F)*(M+D)
    unfold F E G
    rw [hM]
    linear_combination -8*D^3*(m+3)*(1+j)*p + m*D^3*r
  let t := if left then 0 else if hi then b else ξ c
  let z := if left then a else c
  have hx' : x ∈ Ioo t z := by
    cases left
    · change x ∈ Ioo (max b (ξ c)) c at hx
      cases hi
      · exact ⟨(le_max_right _ _).trans_lt hx.1,hx.2⟩
      exact ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
    exact hx
  let v := (x-t)/(z-x)
  have hv := div_pos (sub_pos.mpr hx'.1) (sub_pos.mpr hx'.2)
  change 0 < v at hv
  have hI : t+z*v = x*(1+v) := by
    have hv' : v*(z-x) = x-t := div_mul_cancel₀ _ (sub_pos.mpr hx'.2).ne'
    linear_combination hv'
  let T := if left then A*v else if hi then B*K+C*F*v else C*(2*K+(3*K+C)*v)
  let R := if left then L*(1+v) else if hi then (1+v)*K*F else (1+v)*K*(3*K+C)
  have hR : 0 < R := by
    have : 0 < C := by rw [hC];positivity
    unfold R;split
    · positivity
    split <;> positivity
  have hT : T=x*R := by
    cases left
    · cases hi
      · change ξ c+c*v = x*(1+v) at hI
        change C*(2*K+(3*K+C)*v) = x*((1+v)*K*(3*K+C))
        rw [hC]
        have : ξ c*(3+c) = 2*c := div_mul_cancel₀ _ (by positivity)
        linear_combination K^2*(3+c)*hI-K^2*this
      change b+c*v = x*(1+v) at hI
      change B*K+C*F*v = x*((1+v)*K*F)
      rw [hB,hC]
      linear_combination F*K*hI
    change 0+a*v = x*(1+v) at hI
    change A*v = x*(L*(1+v))
    rw [hA]
    linear_combination L*hI
  have hr := positive hi first left hs.le hj hu hv w.jplus hf
  change 0 < (if left then -testR M D H W A L B F C K T R first
    else testR M D H W A L B F C K T R first) at hr
  let P := (T*L-A*R)*(T*F-B*R)*(T*K-C*R)*(T+R)
  have hx0 : 0 < x := by
    cases left
    · exact (hb.trans_le (le_max_left _ _)).trans hx.1
    exact hx.1
  have hxc : x < c := by
    cases left
    · exact hx.2
    exact (hx.2.trans_le h.sorted).trans hbc
  have hprod : 0 < (x-a)*(x-b) := by
    cases left
    · have hh := (le_max_left b (ξ c)).trans_lt hx.1
      exact mul_pos (sub_pos.mpr (h.sorted.trans_lt hh)) (sub_pos.mpr hh)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (hx.2.trans_le h.sorted))
  have hP : P < 0 := by
    have he : P = (x-a)*(x-b)*(x-c)*((1+x)*L*F*K*R^4) := by
      unfold P;rw [hT,hA,hB,hC];ring
    rw [he]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hprod (sub_neg.mpr hxc)) (by positivity)
  have hxa : x ≠ a := by intro he;rw [he,sub_self,zero_mul] at hprod;exact hprod.false
  have hxb : x ≠ b := by intro he;rw [he,sub_self,mul_zero] at hprod;exact hprod.false
  have hh := normalized first hm hx0 hxa hxb hxc.ne hM hA hB hC hT hH
  change testR M D H W A L B F C K T R first = if first then P*J a b c x
    else W*(M+D)*P^2*testSign a b c x (1/(1+m)) (power m b) at hh
  rw [hh] at hr
  cases first
  · have : 0 < W*(M+D)*P^2 := mul_pos (by positivity) (sq_pos_of_neg hP)
    cases left
    · exact pos_of_mul_pos_right hr this.le
    exact neg_of_mul_neg_right (neg_pos.mp hr) this.le
  cases left
  · exact Bool.noConfusion (hf rfl)
  exact pos_of_mul_neg_right (neg_pos.mp hr) hP.le

theorem Shape.left (h : Shape m a b c) (hx : x ∈ Ioo 0 a) :
    0 < J a b c x ∧ testSign a b c x (1/(1+m)) (power m b) < 0 := by
  obtain ⟨hi,s,j,u,w⟩ := h.spec
  exact ⟨eval_test h w true true (by simp) hx,eval_test h w true false (by simp) hx⟩

theorem Shape.right (h : Shape m a b c) (hx : x ∈ Ioo (max b (ξ c)) c) :
    0 < testSign a b c x (1/(1+m)) (power m b) := by
  obtain ⟨hi,s,j,u,w⟩ := h.spec
  exact eval_test h w false false (by simp) hx

end
end FourCycles.One.Stable.Power
