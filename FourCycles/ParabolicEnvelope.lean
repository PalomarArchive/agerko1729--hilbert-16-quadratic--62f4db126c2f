module

public import FourCycles.ParabolicColumns

@[expose] public section

/-!
# An explicit envelope for the Green impulse

The free Dirichlet kernel and the chord of the conjugated
left column give an elementary majorant for the integrand.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u : Data} {t s B C R U : ℝ}

abbrev decay (s : ℝ) := Real.exp (-(s/2))

def env (t s : ℝ) := s*(1-s/t)^2*decay s
def prim (t s : ℝ) := -(2*s+4 - 4*(s^2+4*s+8)/t + 2*(s^3+6*s^2+24*s+48)/t^2)*decay s
def M (t : ℝ) := 4-32/t+96/t^2-(16/t+96/t^2)*decay t

theorem prim_d (t s : ℝ) : HasDerivAt (prim t) (env t s) s := by
  have dh := hasDerivAt_id' s
  have ha := ((dh.const_mul 2).add_const 4)
  have hb := ((((dh.pow 2).add (dh.const_mul 4)).add_const 8).const_mul 4).div_const t
  have hc := ((((dh.pow 3).add ((dh.pow 2).const_mul 6)).add (dh.const_mul 24)).add_const 48).const_mul 2
  convert! (((ha.sub hb).add (hc.div_const (t^2))).neg.mul ((dh.div_const 2).neg.exp)) using 1
  simp only [env,decay,Pi.pow_apply,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
  ring

theorem prim_eq (ht : 0<t) : prim t t-prim t 0=M t := by
  simp only [prim,M,decay,zero_div,neg_zero,Real.exp_zero,mul_one]
  field_simp
  ring

namespace Good
variable (h : Good u)
include h

theorem l_chord (hs : s ∈ Icc 0 u.1) : l (s,u) ≤ (1-s/u.1)*decay s := by
  rw [decay,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    show 1-s/u.1=(u.1-s)/u.1 by field_simp [h.Tpos.ne'],le_div_iff₀ h.Tpos]
  nlinarith only [(h.chords hs).1]

theorem Kenv (ht : u.1≤t) (hs : s ∈ Ioo 0 u.1) : g (s,u)*l (s,u) ≤ env t s := by
  have hp := (h.pair hs).1
  have hh := h.green_le hs
  have hc := h.l_chord (Ioo_subset_Icc_self hs)
  have hl : 0 ≤ 1-s/u.1 := sub_nonneg.mpr ((div_le_one h.Tpos).mpr hs.2.le)
  have hr : 1-s/u.1 ≤ 1-s/t := sub_le_sub_left (div_le_div_of_nonneg_left hs.1.le h.Tpos ht) _
  have ha := mul_le_mul hh hc hp.le (mul_nonneg hs.1.le hl)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hr 2)
    (mul_nonneg hs.1.le (Real.exp_pos (-(s/2))).le)
  unfold env
  nlinarith only [ha,hb]

theorem Kmax (ht : u.1≤t) : K u ≤ M t := by
  have hh := compare_le (a := eval Ks u) (c := prim t) h.Tpos.le
    (fun _ hs => (h.Krate hs).differentiableAt) (fun x _ => (prim_d t x).differentiableAt)
    (fun _ hx => by rw [(h.Krate (Ioo_subset_Icc_self hx)).deriv,(prim_d _ _).deriv]; exact h.Kenv ht hx)
  have hb := gain_le ht (a := prim t) (fun x _ => (prim_d t x).continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,prim_d t x,mul_nonneg (mul_nonneg (h.Tpos.trans hx.1).le (sq_nonneg _)) (Real.exp_pos _).le⟩)
  exact (hh.trans (sub_le_sub_right hb _)).trans_eq (prim_eq (h.Tpos.trans_le ht))

theorem Kshort : K u ≤ u.1^2/12 := by
  let f := fun x : ℝ => x^2/2-2*x^3/(3*u.1)+x^4/(4*u.1^2)
  have hd (x : ℝ) : HasDerivAt f (x*(1-x/u.1)^2) x := by
    have ho := hasDerivAt_id' x
    convert! (((ho.pow 2).div_const 2).sub (((ho.pow 3).const_mul 2).div_const (3*u.1))).add
      ((ho.pow 4).div_const (4*u.1^2)) using 1
    field_simp [h.Tpos.ne']
    ring
  have hh := compare_le (a := eval Ks u) (c := f) h.Tpos.le
    (fun _ hs => (h.Krate hs).differentiableAt) (fun x _ => (hd x).differentiableAt)
    (fun _ hx => by
      rw [(h.Krate (Ioo_subset_Icc_self hx)).deriv,(hd _).deriv]
      exact (h.Kenv le_rfl hx).trans (mul_le_of_le_one_right
        (mul_nonneg hx.1.le (sq_nonneg _)) (Real.exp_le_one_iff.mpr (by linarith only [hx.1]))))
  apply hh.trans_eq
  unfold f
  field_simp [h.Tpos.ne']
  ring

theorem force_max (hb : 0≤B) (hq : deficit u ≤ B^2) :
    W₀ u/P u ≤ (1/u.1+B+1/2)/r u + 1/(E u*u.1) := by
  have he : 0<E u := Real.exp_pos _
  have hi : W₀ u/P u = (d₀ u+1/2)/r u + 1/(E u*(E u*d u)) := by
    rw [h.rightW,h.divide,j,inv_exp]
    field_simp [h.Npos.ne',h.dpos.ne',h.rpos.ne']
  rw [hi]
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add_left (h.dmax hb hq) _) h.rpos.le)
    (one_div_le_one_div_of_le (mul_pos he h.Tpos) (mul_le_mul_of_nonneg_left h.length_le he.le))

theorem cost (hc : C≤c₀ u) (hb : 0≤B) (hb' : B≤1-1/f u^2) (hr : R≤1/r u) :
    (1-B/2)*C + B/2*(1/2+R*(1/2+1/u.1)) ≤ c₀ u+(k u-j u)/2 := by
  have he : c₀ u+k u = 1/2+(1/r u)*(1/2+d₀ u+j u) := by
    have hh := h.leftW.symm.trans h.rightW
    rw [h.divide] at hh
    have hv : r u*(c₀ u-1/2+k u)=d₀ u+1/2+j u := by
      apply mul_left_cancel₀ h.Npos.ne'
      nlinarith only [hh]
    field_simp [h.rpos.ne']
    nlinarith only [hv]
  have ht := one_div_pos.mpr h.Tpos
  have hp := (hf h.1)
  have hh : 1/2+R*(1/2+1/u.1) ≤ c₀ u+k u := by
    rw [he]
    exact add_le_add_right (mul_le_mul hr (by linarith only [h.dmin,h.j_pos])
      (by linarith only [ht]) (one_div_pos.mpr h.rpos).le) _
  have h₁ : 0 ≤ 1-B/2 := by linarith only [hb',one_div_nonneg.mpr (sq_nonneg (f u))]
  rw [h.j_eq,show k u/f u^2=k u*(1/f u^2) by ring]
  nlinarith only [mul_le_mul_of_nonneg_left hh hb,mul_le_mul_of_nonneg_left hc h₁,
    mul_le_mul_of_nonneg_right hb' h.k_pos.le]

theorem immediate : 1/u.1 ≤ c₀ u+(k u-j u)/2 := by
  rw [h.j_eq]
  have he := div_le_self h.k_pos.le (show 1 ≤ f u^2 by nlinarith only [hf h.1])
  linarith only [h.cmin,he]

end Good

def load (s : ℝ) := 4-2*(s+2)*decay s

theorem load_d (s : ℝ) : HasDerivAt load (s*decay s) s := by
  have hd := hasDerivAt_id' s
  convert! (((hd.add_const 2).const_mul 2).mul ((hd.div_const 2).neg.exp)).const_sub 4 using 1
  unfold decay
  simp only [Pi.neg_apply]
  ring

theorem load_bounds (hs : 0≤s) : 0 ≤ load s ∧ load s ≤ s^2/2 := by
  have hh := gain_le hs (a := load) (fun x _ => (load_d x).continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,load_d x,mul_nonneg hx.1.le (Real.exp_pos _).le⟩)
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^2/2) x x := by
    convert! ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    ring
  have hi := compare_le hs (fun x _ => (load_d x).differentiableAt) (fun x _ => (hd x).differentiableAt)
    (fun x hx => by
      rw [(load_d x).deriv,(hd x).deriv]
      exact mul_le_of_le_one_right hx.1.le (Real.exp_le_one_iff.mpr (by linarith only [hx.1])))
  have he : load 0 = 0 := by norm_num [load,decay]
  rw [he] at hh hi
  exact ⟨hh,by linarith only [hi]⟩

theorem Good.trial (h : Good u) (hs : s ∈ Icc 0 u.1) :
    P u*s*decay s-W₀ u*load s ≤ y (s,u) := by
  let a := fun x : ℝ => turn (eval y u) x+W₀ u*(4*Real.exp (x/2)-4-2*x)
  let v := fun x : ℝ => turnD (eval y u) (eval speed u) x+W₀ u*(2*Real.exp (x/2)-2)
  have hf (x : ℝ) (hx : x ∈ Icc 0 u.1) : HasDerivAt a (v x) x := by
    have hd := hasDerivAt_id' x
    convert! (h.height_law.first x hx).add
      ((((((hd.div_const 2).exp.const_mul 4).sub_const 4).sub (hd.const_mul 2)).const_mul (W₀ u))) using 1
    unfold v
    ring
  have hv (x : ℝ) (hx : x ∈ Icc 0 u.1) : HasDerivAt v
      (Real.exp (x/2)*((1/4-point (x,u))*y (x,u)+y (x,u)^2/2)) x := by
    have hd := hasDerivAt_id' x
    convert! (h.height_law.second x hx).add
      (((((hd.div_const 2).exp.const_mul 2).sub_const 2).const_mul (W₀ u))) using 1
    simp only [turn,eval]
    ring
  have hi : ConvexRate 0 u.1 a v := ⟨hf,rising' hv (fun x hx =>
    mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_pos (h.qpos (Ioo_subset_Icc_self hx)) (h.y_pos hx)).le (by positivity)))⟩
  have hb := (hi.bound ⟨le_rfl,h.Tpos.le⟩ hs hs.1).1
  simp only [a,v,turn,turnD,eval,h.y_zero.1,h.p0,zero_div,Real.exp_zero,
    sub_zero,mul_zero,mul_one,one_mul,sub_self,add_zero] at hb
  rw [load,decay,Real.exp_neg]
  field_simp
  nlinarith only [hb]

theorem Good.speed_cap (h : Good u) (hs : s ∈ Icc 0 u.1) (hw : W₀ u/P u ≤ U) :
    P u*(s*decay s-U*load s) < deficit u := by
  have hb := (h.trial hs).trans_lt (h.y_lt hs)
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ h.Ppos).mp hw) (load_bounds hs.1).1
  nlinarith only [hb,hh]

theorem Good.complete (h : Good u) (hc : C≤c₀ u+(k u-j u)/2) (ht : P u*K u < C) :
    0 < X u+(k u-j u)/2 := by
  rw [h.left_id]
  linarith only [ht,hc]

end
end FourCycles.Quarter.Parabolic.Dirichlet
