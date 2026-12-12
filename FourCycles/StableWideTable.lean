module

public import FourCycles.StableWork
public import FourCycles.StableWideData

@[expose] public section

/-! # The logarithmic derivatives of the regular excess (§9) -/

namespace FourCycles.One.Stable.Wide
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {t : ℝ}

def z (c t : ℝ) := t/(t-c)
def rate (c t : ℝ) := z c t*(1-z c t)

def M (p : Params) (b : Positive.Profile) (t : ℝ) :=
  p.k+z b.ρ t+z (-b.S) t-z p.A t-z (-1) t
def K (p : Params) (b : Positive.Profile) (t : ℝ) :=
  rate b.ρ t+rate (-b.S) t-rate p.A t-rate (-1) t
def Q (p : Params) (t : ℝ) := t*heightD p t
def J (p : Params) (t : ℝ) := p.k+z p.A t+z (-1) t-2

theorem z_d {c : ℝ} (ht : 0 < t) (hc : t ≠ c) : HasDerivAt (z c) (rate c t/t) t := by
  apply ((hasDerivAt_id' t).div ((hasDerivAt_id' t).sub_const c) (sub_ne_zero.mpr hc)).congr_deriv
  unfold rate z;field_simp

theorem M_d (ht : 0 < t) (he : t ≠ p.A) (hn : t ≠ b.ρ) :
    HasDerivAt (M p b) (K p b t/t) t := by
  have hs := z_d ht (by linarith [b.S_pos] : t ≠ -b.S)
  have hl := z_d ht (by linarith : t ≠ -1)
  apply (((((z_d ht hn).const_add p.k).add hs).sub (z_d ht he)).sub hl).congr_deriv
  unfold K;ring

theorem Q_d (ht : 0 < t) (he : t ≠ p.A) : HasDerivAt (Q p) (Q p t*J p t/t) t := by
  have hd := hasDerivAt_id' t
  have h := hd.mul ((((hd.sub_const p.A).mul (hd.const_add 1)).mul (S_deriv p ht)).div
    (hd.pow 3) (by positivity : t^3 ≠ 0))
  apply h.congr_deriv
  unfold Q J heightD z Sd
  norm_num;field_simp;ring

variable (w : Mix p) (h : Positive.Represents p b)
include w h

theorem Hval (ht : 0 < t) (he : t ≠ p.A) :
    H p t = S p t*(b.u*(t-b.ρ)*(t+b.S))/((t-p.A)*(1+t)) := by
  unfold H
  rw [Positive.correction_force p w.q (sub_pos.mp w.k) w.A ht he,h.correction_eq]
  ring

theorem H_d (ht : 0 < t) (he : t ≠ p.A) (hn : t ≠ b.ρ) :
    HasDerivAt (H p) (H p t*M p b t/t) t := by
  have hv : H p =ᶠ[𝓝 t] (fun u => S p u*(b.u*(u-b.ρ)*(u+b.S))/((u-p.A)*(1+u))) := by
    filter_upwards [eventually_gt_nhds ht,eventually_ne_nhds he] with x hx he'
    exact Hval w h hx he'
  have hd := hasDerivAt_id' t
  have hS := add_pos ht b.S_pos
  have hd' := ((S_deriv p ht).mul (((hd.sub_const b.ρ).const_mul b.u).mul (hd.add_const b.S))).div
    ((hd.sub_const p.A).mul (hd.const_add 1)) (mul_ne_zero (sub_ne_zero.mpr he) (by positivity : 1+t ≠ 0))
  apply (hd'.congr_of_eventuallyEq hv).congr_deriv
  rw [Hval w h ht he]
  unfold M z Sd
  simp only [Pi.mul_apply,sub_neg_eq_add]
  field_simp;ring

theorem first (ht : 0 < t) (he : t ≠ p.A) (hn : t ≠ b.ρ) :
    H p t*M p b t = -Q p t*D1 p t := by
  have hh := (H_d w h ht he hn).unique (w.Hd ht he)
  rw [div_eq_iff ht.ne'] at hh
  unfold Q
  linarith only [hh]

theorem second (ht : 0 < t) (he : t ≠ p.A) (hn : t ≠ b.ρ) :
    H p t*(K p b t+M p b t*(M p b t-J p t)) = Q p t^2*D2 p t := by
  have hv : H p * M p b =ᶠ[𝓝 t] (-Q p) * D1 p := by
    filter_upwards [eventually_gt_nhds ht,eventually_ne_nhds he,eventually_ne_nhds hn] with x hx he' hn'
    exact first w h hx he' hn'
  have d := (H_d w h ht he hn).mul (M_d ht he hn)
  have e := ((Q_d ht he).neg.mul (w.Dd ht he)).congr_of_eventuallyEq hv
  have hh := d.unique e
  simp only [Pi.neg_apply] at hh
  field_simp at hh
  have hf := first w h ht he hn
  unfold Q at hh hf ⊢
  linear_combination hh-J p t*hf

omit w h

def rowL (p : Params) (b : Positive.Profile) (t : ℝ) : Data :=
  ⟨index p,t/(p.A-t),t/(1+t),t/(b.ρ-t),t/(t+b.S)⟩
def rowR (p : Params) (b : Positive.Profile) (t : ℝ) : Data :=
  ⟨index p,p.A/(t-p.A),1/(1+t),b.ρ/(t-b.ρ),t/(t+b.S)⟩

structure Identities (p : Params) (b : Positive.Profile) (t A M T J B : ℝ) : Prop where
  scale : 0 < A
  first : 0 < M
  kt : D1 p t*T = A*D2 p t
  weight : A*B = -F p t
  work : A*H p t*J = One.work p b t

namespace Identities
variable {A M T J B : ℝ} (f : Identities p b t A M T J B)
include f

theorem rate (hd : 0 < D1 p t) : kr p t = p.k*B*T := by
  change p.k*(-F p t)*D2 p t/D1 p t = _
  rw [←f.weight,div_eq_iff hd.ne']
  linear_combination -p.k*B*f.kt

theorem curvature : One.work p b t*D2 p t = H p t*(J*T)*D1 p t := by
  rw [←f.work]
  linear_combination -H p t*J*f.kt

end Identities

include w h
variable (hm : 1 < index p) (ht : 0 < t)
include hm ht

theorem identitiesL (he : t < p.A) (hn : t < b.ρ)
    (hH : 0 < H p t) (hD : 0 < D1 p t) :
    let f := rowL p b t
    Identities p b t (-Q p t) f.ML f.TL f.JL f.BL := by
  let f := rowL p b t
  have hA : 0 < -Q p t := neg_pos.mpr (mul_neg_of_pos_of_neg ht (heightD_left p ht he))
  have hv := sub_pos.mpr he
  have hz := sub_pos.mpr hn
  have hs := add_pos ht b.S_pos
  have hq := w.q
  have hk := w.k
  have ht' : t ≠ p.A := he.ne
  have hn' : t ≠ b.ρ := hn.ne
  have hq' : f.q = p.q := w.frac_index.1.symm
  have hk' : f.k = p.k := w.frac_index.2.symm
  have hsig : 0 < 1-2*p.q := by
    rw [index,lt_div_iff₀ hq,Params.k] at hm
    linarith only [hm]
  have h₁ : z p.A t = -f.a := by unfold z f rowL;dsimp;field_simp;ring
  have h₂ : z b.ρ t = -f.p := by unfold z f rowL;dsimp;field_simp;ring
  have h₃ : z (-1) t = f.l := by simp [z,f,rowL,add_comm]
  have h₄ : z (-b.S) t = f.c := by simp [z,f,rowL]
  have hM : M p b t = f.ML := by
    rw [M,h₁,h₂,h₃,h₄,Data.ML,hk'];ring
  have hK : K p b t = f.K := by
    unfold K rate
    rw [h₁,h₂,h₃,h₄,Data.K];ring
  have hp : H p t*f.ML = (-Q p t)*D1 p t := by
    have hh := first w h ht ht' hn'
    rw [hM] at hh
    linarith only [hh]
  have hpos := pos_of_mul_pos_right (hp.symm ▸ mul_pos hA hD) hH.le
  have hT : K p b t+M p b t*(M p b t-J p t) = f.ML*f.TL := by
    rw [hK,hM,J,h₁,h₃,Data.TL,mul_add f.ML,mul_div_cancel₀ _ hpos.ne']
    rw [Data.ML,hk']
    ring
  refine ⟨hA,hpos,?_,?_,?_⟩
  · have hh := second w h ht ht' hn'
    rw [hT,←mul_assoc,hp] at hh
    apply mul_left_cancel₀ hA.ne'
    change (-Q p t)*(D1 p t*f.TL) = _
    linarith only [hh]
  · change (-Q p t)*f.BL = _
    rw [Data.BL,hq',hk']
    unfold f rowL Q heightD F Saddle.K
    dsimp only
    field_simp;ring
  change (-Q p t)*H p t*f.JL = _
  rw [Data.JL,hq',hk',Hval w h ht ht']
  unfold f rowL Q heightD One.work I₀ I₁ I₂
  rw [ite_eq_right hsig.ne']
  dsimp only
  field_simp;ring

theorem identitiesR (he : p.A < t) (hn : b.ρ < t)
    (hH : 0 < H p t) (hD : 0 < D1 p t) :
    let f := rowR p b t
    Identities p b t (Q p t) f.MR f.TR f.JR f.BR := by
  let f := rowR p b t
  have hA : 0 < Q p t := mul_pos ht (heightD_right p ht he)
  have hv := sub_pos.mpr he
  have hz := sub_pos.mpr hn
  have hs := add_pos ht b.S_pos
  have hq := w.q
  have hk := w.k
  have ht' : t ≠ p.A := he.ne'
  have hn' : t ≠ b.ρ := hn.ne'
  have hq' : f.q = p.q := w.frac_index.1.symm
  have hk' : f.k = p.k := w.frac_index.2.symm
  have hsig : 0 < 1-2*p.q := by
    rw [index,lt_div_iff₀ hq,Params.k] at hm
    linarith only [hm]
  have h₁ : z p.A t = 1+f.a := by unfold z f rowR;dsimp;field_simp;ring
  have h₂ : z b.ρ t = 1+f.p := by unfold z f rowR;dsimp;field_simp;ring
  have h₃ : z (-1) t = 1-f.l := by
    change t/(t-(-1)) = 1-1/(1+t)
    rw [sub_neg_eq_add,add_comm t 1];field_simp;ring
  have h₄ : z (-b.S) t = f.c := by simp [z,f,rowR]
  have hM : M p b t = -f.MR := by
    rw [M,h₁,h₂,h₃,h₄,Data.MR,hq',Params.k];ring
  have hK : K p b t = f.K := by
    unfold K rate
    rw [h₁,h₂,h₃,h₄,Data.K];ring
  have hp : H p t*f.MR = (Q p t)*D1 p t := by
    have hh := first w h ht ht' hn'
    rw [hM] at hh
    linarith only [hh]
  have hpos := pos_of_mul_pos_right (hp.symm ▸ mul_pos hA hD) hH.le
  have hT : K p b t+M p b t*(M p b t-J p t) = f.MR*f.TR := by
    rw [hK,hM,J,h₁,h₃,Data.TR,mul_add f.MR,mul_div_cancel₀ _ hpos.ne']
    rw [Data.MR,hq',Params.k]
    ring
  refine ⟨hA,hpos,?_,?_,?_⟩
  · have hh := second w h ht ht' hn'
    rw [hT,←mul_assoc,hp] at hh
    apply mul_left_cancel₀ hA.ne'
    change (Q p t)*(D1 p t*f.TR) = _
    linarith only [hh]
  · change (Q p t)*f.BR = _
    rw [Data.BR,hq',hk']
    unfold f rowR Q heightD F Saddle.K
    dsimp only
    field_simp;ring
  change (Q p t)*H p t*f.JR = _
  rw [Data.JR,hq',hk',Hval w h ht ht']
  unfold f rowR Q heightD One.work I₀ I₁ I₂
  rw [ite_eq_right hsig.ne']
  dsimp only
  field_simp;ring
end
end FourCycles.One.Stable.Wide
