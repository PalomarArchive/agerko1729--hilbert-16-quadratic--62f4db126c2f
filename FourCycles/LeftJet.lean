module

public import FourCycles.PackedPolynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# A homogeneous sign polynomial on the left wing (§7.2)

Use z = x / (A - x). The numerator Q, its first derivative,
and its second derivative give a sign test that is quadratic
in these three entries. All coefficient substitutions below
are homogeneous. This permits a separate, small-degree check
that every integer polynomial represents the intended real test.
-/

namespace FourCycles.Source
open Packing
noncomputable section

structure Jet where
  q : ℝ
  v : ℝ
  u : ℝ

def Jet.scale (s : ℝ) (j : Jet) : Jet := ⟨s*j.q,s*j.v,s*j.u⟩
def Jet.mix (s : ℝ) (j k : Jet) : Jet :=
  ⟨(1-s)*j.q+s*k.q,(1-s)*j.v+s*k.v,(1-s)*j.u+s*k.u⟩

def jets (M N a b r d e f z : ℝ) : Jet :=
  let k := M+N
  let L := b+(a+b)*z
  let R := r+d*z
  let E₁ := b*f+a*e
  let E := b*f+E₁*z
  let T := L*E
  let U := (a+b)*E+L*E₁
  let V := (a+b)*E₁
  let C := (f-e)*a*b
  let F := d*T-C*R
  let G := d*(U-C)
  let Q := M*R*T + k*z*(1+z)*F
  let Q₁ := M*(d*T+R*U) + k*((1+2*z)*F+z*(1+z)*G)
  let Q₂ := 2*(M*(d*U+R*V)+k*(F+(1+2*z)*G+z*(1+z)*d*V))
  ⟨Q,Q₁,Q₂⟩

def signal (M N a b z : ℝ) (j : Jet) :=
  let k := M+N
  let L := b+(a+b)*z
  let Q := j.q
  let Q₁ := j.v
  let Q₂ := j.u
  let H := (2*Q+z*Q₁)*L-3*(a+b)*z*Q
  let J := (M+2*N)*(1+z)*L+(2*M+N)*z*L-k*(1+z)*(a+b)*z
  3*J*Q*H - 2*k*(1+z)*H^2 +
    3*k*(1+z)*z*((Q*Q₁+z*(Q*Q₂-Q₁^2))*L^2-3*(a+b)*b*Q^2)

def sign (M N a b r d e f z : ℝ) := signal M N a b z (jets M N a b r d e f z)

/-- The same arithmetic circuit, evaluated at symbolic variables. -/
def polySign (M N a b r d e f z : Poly n) :=
  let k := M+N
  let L := b+(a+b)*z
  let R := r+d*z
  let E₁ := b*f+a*e
  let E := b*f+E₁*z
  let T := L*E
  let U := (a+b)*E+L*E₁
  let V := (a+b)*E₁
  let C := (f-e)*a*b
  let F := d*T-C*R
  let G := d*(U-C)
  let Q := M*R*T + k*z*(1+z)*F
  let Q₁ := M*(d*T+R*U) + k*((1+2*z)*F+z*(1+z)*G)
  let Q₂ := 2*(M*(d*U+R*V)+k*(F+(1+2*z)*G+z*(1+z)*d*V))
  let H := (2*Q+z*Q₁)*L-3*(a+b)*z*Q
  let J := (M+2*N)*(1+z)*L+(2*M+N)*z*L-k*(1+z)*(a+b)*z
  3*J*Q*H - 2*k*(1+z)*H^2 +
    3*k*(1+z)*z*((Q*Q₁+z*(Q*Q₂-Q₁^2))*L^2-3*(a+b)*b*Q^2)

theorem sign_eval (x : Fin n → ℝ) (M N a b r d e f z : Poly n) :
    Poly.eval x (polySign M N a b r d e f z) = sign (Poly.eval x M) (Poly.eval x N)
      (Poly.eval x a) (Poly.eval x b) (Poly.eval x r) (Poly.eval x d)
      (Poly.eval x e) (Poly.eval x f) (Poly.eval x z) := by
  simp only [polySign,sign,signal,jets,Poly.eval_add,Poly.eval_sub,Poly.eval_mul,
    Poly.eval_pow,Poly.eval_ofNat,Poly.eval_one]

theorem jets_scale (m N A b r d U η f z : ℝ) :
    jets (N*m) N (b*A) b (U*r) (U*d) (f*η) f z =
      Jet.scale (N*b^2*U*f) (jets m 1 A 1 r d η 1 z) := by
  unfold jets Jet.scale
  dsimp only
  congr 1 <;> ring

theorem signal_scale (m N A b s z : ℝ) (j : Jet) :
    signal (N*m) N (b*A) b z (j.scale s) = N*b^2*s^2 * signal m 1 A 1 z j := by
  unfold signal Jet.scale
  dsimp only
  ring

theorem sign_scale (m N A b r d U η f z : ℝ) :
    sign (N*m) N (b*A) b (U*r) (U*d) (f*η) f z =
      N*b^2*(N*b^2*U*f)^2 * sign m 1 A 1 r d η 1 z := by
  rw [sign,jets_scale,signal_scale]
  rfl

def good (m A r η : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → 0 < sign m 1 A 1 r (r-1) η 1 z

theorem good_of_sign {M N a b r d e f s : ℝ} (hN : 0 < N) (hb : 0 < b) (hs : 0 < s)
    (hf : 0 < f) (hr : r-s = d) (h : ∀ z, 0 ≤ z → 0 < sign M N a b r d e f z) :
    good (M/N) (a/b) (r/s) (e/f) := by
  intro z hz
  have he := sign_scale (M/N) N (a/b) b (r/s) (r/s-1) s (e/f) f z
  have hd : s*(r/s-1)=d := by rw [mul_sub,mul_div_cancel₀ _ hs.ne',mul_one,hr]
  rw [hd,mul_div_cancel₀ _ hN.ne',mul_div_cancel₀ _ hb.ne',
    mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hf.ne'] at he
  exact pos_of_mul_pos_right ((h z hz).trans_eq he) (by positivity)

theorem signal_zero {m A z : ℝ} (hm : 0 < m) (hz : 0 ≤ z)
    (j : Jet) (he : j.q=0) : signal m 1 A 1 z j ≤ 0 := by
  rw [show signal m 1 A 1 z j = -5*(m+1)*(1+z)*(z*j.v*(1+(A+1)*z))^2 by
    unfold signal; dsimp only; rw [he]; ring]
  exact mul_nonpos_of_nonpos_of_nonneg (by
    have hu : 0 ≤ 5*(m+1)*(1+z) := by positivity
    linarith only [hu]) (sq_nonneg _)

theorem good.q_pos {m A r η : ℝ} (h : good m A r η) (hm : 0 < m) (hr : 0 < r)
    {z : ℝ} (hz : 0 ≤ z) : 0 < (jets m 1 A 1 r (r-1) η 1 z).q := by
  let f := fun z => (jets m 1 A 1 r (r-1) η 1 z).q
  have he : 0 < f 0 := by simp [f,jets]; positivity
  have hv : Continuous f := by unfold f jets; dsimp only; fun_prop
  by_contra! hu
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc' hz hv.continuousOn ⟨hu,he.le⟩
  exact (h _ hy.1).not_ge (signal_zero hm hy.1 _ hzero)

private def quad (u v w t : ℝ) (j : Jet) := j.q*(u*j.q+v*j.v+w*j.u)-t*j.v^2

private theorem signal_quad (m A z : ℝ) :
    ∃ u v w, ∀ j, signal m 1 A 1 z j=quad u v w (5*(m+1)*(1+z)*(z*(1+(A+1)*z))^2) j := by
  let k := m+1
  let L := 1+(A+1)*z
  let J := (m+2)*(1+z)*L+(2*m+1)*z*L-k*(1+z)*(A+1)*z
  let H := 2*L-3*(A+1)*z
  refine ⟨3*J*H-2*k*(1+z)*H^2-9*k*(1+z)*z*(A+1),
    3*J*z*L-4*k*(1+z)*H*z*L+3*k*(1+z)*z*L^2,3*k*(1+z)*z^2*L^2,?_⟩
  intro j
  unfold signal quad J H L k
  dsimp only; ring

private theorem quad_mix (u v w t s : ℝ) (j k : Jet) :
    j.q*k.q*quad u v w t (Jet.mix s j k) =
      (Jet.mix s j k).q*((1-s)*k.q*quad u v w t j+s*j.q*quad u v w t k)+
      t*s*(1-s)*(j.q*k.v-k.q*j.v)^2 := by
  unfold quad Jet.mix; dsimp only; ring

theorem mix_pos {m A z s : ℝ} (hm : 0 < m) (hz : 0 ≤ z) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {j k : Jet} (hj : 0 < j.q) (hk : 0 < k.q)
    (hj' : 0 < signal m 1 A 1 z j) (hk' : 0 < signal m 1 A 1 z k) :
    0 < signal m 1 A 1 z (Jet.mix s j k) := by
  obtain ⟨u,v,w,he⟩ := signal_quad m A z
  let t := 5*(m+1)*(1+z)*(z*(1+(A+1)*z))^2
  have ht : 0 ≤ t := by unfold t; positivity
  rw [he] at hj' hk' ⊢
  have hl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < (1-s)*a+s*b := by
    rcases hs.eq_or_lt with rfl|hs
    · simpa using ha
    positivity
  apply pos_of_mul_pos_right _ (mul_pos hj hk).le
  rw [quad_mix]
  have h₁ : 0 < (Jet.mix s j k).q := hl hj hk
  have h₂ := hl (mul_pos hk hj') (mul_pos hj hk')
  have h₃ : 0 ≤ t*s*(1-s)*(j.q*k.v-k.q*j.v)^2 := by positivity
  rw [← mul_assoc,← mul_assoc] at h₂
  exact add_pos_of_pos_of_nonneg (mul_pos h₁ h₂) h₃

private theorem interpolate {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x=(1-s)*a+s*b := by
  rcases (ha.trans hb).eq_or_lt with rfl|he
  · refine ⟨0,le_rfl,zero_le_one,?_⟩; linarith
  have ht := sub_pos.mpr he
  refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) ht.le,
    (div_le_one ht).mpr (by linarith),?_⟩
  field_simp; ring

theorem good.eta {m A r a b η : ℝ} (ha : good m A r a) (hb : good m A r b)
    (hm : 0 < m) (hr : 0 < r) (h₁ : a ≤ η) (h₂ : η ≤ b) : good m A r η := by
  obtain ⟨s,hs,hs',rfl⟩ := interpolate h₁ h₂
  intro z hz
  have he : jets m 1 A 1 r (r-1) ((1-s)*a+s*b) 1 z =
      Jet.mix s (jets m 1 A 1 r (r-1) a 1 z) (jets m 1 A 1 r (r-1) b 1 z) := by
    unfold jets Jet.mix
    dsimp only
    congr 1 <;> ring
  rw [sign,he]
  exact mix_pos hm hz hs hs' (ha.q_pos hm hr hz) (hb.q_pos hm hr hz) (ha _ hz) (hb _ hz)

theorem good.shift {m A a b r η : ℝ} (ha : good m A a η) (hb : good m A b η)
    (hm : 0 < m) (hr : 0 < a) (h₁ : a ≤ r) (h₂ : r ≤ b) : good m A r η := by
  have hr' := (hr.trans_le h₁).trans_le h₂
  obtain ⟨s,hs,hs',rfl⟩ := interpolate h₁ h₂
  intro z hz
  have he : jets m 1 A 1 ((1-s)*a+s*b) ((1-s)*a+s*b-1) η 1 z =
      Jet.mix s (jets m 1 A 1 a (a-1) η 1 z) (jets m 1 A 1 b (b-1) η 1 z) := by
    unfold jets Jet.mix
    dsimp only
    congr 1 <;> ring
  rw [sign,he]
  exact mix_pos hm hz hs hs' (ha.q_pos hm hr hz) (hb.q_pos hm hr' hz) (ha _ hz) (hb _ hz)

end
end FourCycles.Source
