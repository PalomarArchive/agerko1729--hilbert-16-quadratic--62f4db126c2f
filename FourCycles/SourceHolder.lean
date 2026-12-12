module

public import FourCycles.SourceFraction

@[expose] public section

/-!
# Positive combinations of the three profiles (§11.3)

The supporting-line inequality for the cubic replaces a use
of Hölder's inequality. Its sharp tangent is taken at T/X.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks

abbrev Res := Residues ℝ
def mix (a b c : ℝ) (e f g : Res) : Res :=
  ⟨a*e.t+b*f.t+c*g.t,a*e.c+b*f.c+c*g.c,a*e.r+b*f.r+c*g.r⟩

def Linear (L : Res → ℝ) : Prop :=
  ∀ a b c e f g, L (mix a b c e f g) = a*L e+b*L f+c*L g

def PosSum (v : Row → Res) (e : Res) : Prop :=
  ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ mix a b c (v .basic) (v .centre) (v .pole) = e

theorem PosSum.pos {v : Row → Res} {e : Res} (h : PosSum v e)
    {L : Res → ℝ} (hl : Linear L) (hp : ∀ r, 0 < L (v r)) : 0 < L e := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  rw [←he,hl]
  exact add_pos (add_pos (mul_pos ha (hp _)) (mul_pos hb (hp _))) (mul_pos hc (hp _))

theorem PosSum.cubic {v : Row → Res} {e : Res} (h : PosSum v e)
    {T X P : Res → ℝ} (ht : Linear T) (hx : Linear X) (hp : Linear P)
    (hrow : ∀ r, 0 < T (v r) ∧ 0 < X (v r) ∧ T (v r)^3 < P (v r)*X (v r)^2) :
    T e^3 < P e*X e^2 := by
  let ρ := T e/X e
  have hT := h.pos ht (fun _ => (hrow _).1)
  have hX := h.pos hx (fun _ => (hrow _).2.1)
  have hρ : 0 < ρ := div_pos hT hX
  let f := fun d => P d-3*ρ^2*T d+2*ρ^3*X d
  have hlin : Linear f := by
    intro a b c e f' g
    unfold f
    rw [ht,hx,hp]
    ring
  have hf (r : Row) : 0 < f (v r) := by
    obtain ⟨h₁,h₂,h₃⟩ := hrow r
    apply pos_of_mul_pos_left _ (sq_nonneg (X (v r)))
    unfold f
    linarith only [h₃,mul_nonneg (sq_nonneg (T (v r)-ρ*X (v r)))
      (show 0 ≤ T (v r)+2*ρ*X (v r) by positivity)]
  have hb := h.pos hlin hf
  have he : f e*X e^2 = P e*X e^2-T e^3 := by unfold f ρ;field_simp;ring
  rw [←sub_pos,←he]
  exact mul_pos hb (sq_pos_of_pos hX)

variable (q a y : ℝ) (d : Inputs ℝ)
theorem J_lin : Linear d.J := by intro t u v e f g;unfold Inputs.J mix;dsimp;ring
theorem Jd_lin : Linear d.Jd := by intro t u v e f g;unfold Inputs.Jd mix;dsimp;ring
theorem H_lin : Linear d.H := by
  intro t u v e f g;unfold Inputs.H;rw [J_lin,Jd_lin];ring
theorem f_lin : Linear d.f := by intro t u v e f g;unfold Inputs.f mix;dsimp;ring
theorem E_lin : Linear d.E := by intro t u v e f g;unfold Inputs.E mix;dsimp;ring
theorem P_lin' : Linear d.P := by
  intro t u v e f g;unfold Inputs.P;rw [f_lin,E_lin];ring

theorem T_lin : Linear (T q a y) := by
  intro t u v e f g;unfold T;rw [J_lin];ring
theorem X_lin : Linear (X q a y) := by
  intro t u v e f g;unfold X;rw [H_lin];ring
theorem P_lin : Linear (P q a y) := by
  intro t u v e f g;unfold P;rw [P_lin'];ring
theorem base_lin : Linear (P₀ q a) := by intro t u v e f g;unfold P₀ mix;dsimp;ring

structure Cone (q a : ℝ) (e : Res) : Prop where
  qpos : q ∈ Ioo 0 (1/3)
  apos : 0 < a
  pos : 0 < e.c
  beta : 0 < e.t
  pole : 0 < e.r
  max : e.c*(1-q)*(1+a)^2 < e.t*(1-q-q*a)

namespace Cone
variable {q a y : ℝ} {e : Res} (h : Cone q a e)
include h

theorem sum (side : Side) : PosSum ((inputs q a y).params side) e := by
  by_cases hs : side = .smallR
  · refine ⟨e.t,e.c,e.r,h.beta,h.pos,h.pole,?_⟩
    simp [Inputs.params,hs,mix]
  have hp : 0 < 1-q-q*a := by
    have h' : 0 < 1-q := by linarith [h.qpos.2]
    have := h.apos
    have := h.pos
    exact pos_of_mul_pos_right ((show 0 < e.c*(1-q)*(1+a)^2 by positivity).trans h.max) h.beta.le
  let t := e.c/(1-q-q*a)
  have ht : 0 < t := div_pos h.pos hp
  have he : t*(1-q-q*a)=e.c := div_mul_cancel₀ _ hp.ne'
  have hb : 0 < e.t-t*(1-q)*(1+a)^2 := by
    apply pos_of_mul_pos_left _ hp.le
    linarith only [h.max,congrArg (·*((1-q)*(1+a)^2)) he]
  refine ⟨e.t-t*(1-q)*(1+a)^2,t,e.r,hb,ht,h.pole,?_⟩
  simp only [Inputs.params,ite_eq_right hs,Inputs.k,inputs,mix,one_mul,mul_one,mul_zero,add_zero,zero_add,he]
  rw [add_comm a 1,←mul_assoc,sub_add_cancel]

theorem small_left (ha : a ≤ 1) (hy : y ∈ Ioo 0 a) : T q a y e^3 < P₀ q a e*X q a y e^2 := by
  apply (h.sum (y := y) .smallL).cubic (T_lin _ _ _) (X_lin _ _ _) (base_lin _ _)
  intro r
  obtain ⟨hp,hn,ht⟩ := smallL h.qpos ⟨h.apos,ha⟩ hy r
  obtain ⟨hl,hr⟩ := signs hy hp hn
  exact ⟨hl,hr,left_test hy ht⟩

theorem mid_left (ha : a ∈ Ioo 1 ((1+q)/(1-q))) (hy : y ∈ Ioo 0 a) :
    T q a y e^3 < P q a y e*X q a y e^2 := by
  apply (h.sum (y := y) .midL).cubic (T_lin _ _ _) (X_lin _ _ _) (P_lin _ _ _)
  intro r
  obtain ⟨hp,hn,ht⟩ := midL h.qpos ha hy r
  obtain ⟨hl,hr⟩ := signs hy hp hn
  exact ⟨hl,hr,mid_test hy ht⟩

theorem small_upper_sum (ha : a ≤ 1) (hy : 3-2*q < 2*q*y) (hv : a < y) :
    K q a y e+(2+extra q a y)*Z q a y e < 3*L q a y e := by
  let f := fun e => 3*L q a y e-(K q a y e+(2+extra q a y)*Z q a y e)
  have hf : Linear f := by
    intro t u v e g l
    unfold f L Z K
    rw [T_lin,X_lin]
    unfold mix
    ring
  apply sub_pos.mp
  exact (h.sum (y := y) .smallR).pos hf (fun r =>
    sub_pos.mpr (small_upper h.qpos.1 (h.apos.trans hv) hv (smallR h.qpos ⟨h.apos,ha⟩ hy r)))

theorem mid_upper_sum (ha : a ∈ Ioo 1 ((1+q)/(1-q))) (hy : 2 < y) (hv : a < y) :
    P₁ q a y e < 3*rho q a y^2*T q a y e-2*rho q a y^3*X q a y e := by
  let f := fun e => 3*rho q a y^2*T q a y e-2*rho q a y^3*X q a y e-P₁ q a y e
  have hf : Linear f := by
    intro t u v e g l
    unfold f P₁
    rw [T_lin,X_lin,P_lin]
    unfold mix
    ring
  apply sub_pos.mp
  exact (h.sum (y := y) .midR).pos hf (fun r =>
    sub_pos.mpr (mid_upper h.qpos.1 (h.apos.trans hv) hv (midR h.qpos ha hy r)))

end Cone
end FourCycles.Saddle.SourceChecks
