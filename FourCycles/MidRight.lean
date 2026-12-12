module

public import FourCycles.MidJet

@[expose] public section

/-! # First and second derivatives of the exterior slope in the bounded coordinate -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle.Model
variable (v : Model) {x : ℝ}

def I (x : ℝ) := x/(x-v.i)
def D (x : ℝ) := v.i/(x-v.i)^2
def M (x : ℝ) := v.n*x^3+v.t*x^2
def N (x : ℝ) := 3*v.n*x^2+2*v.t*x
def R (x : ℝ) := 6*v.n*x+2*v.t
def P₁ (x : ℝ) := -3*x^2+2*(v.m-v.i)*x+v.prod*(v.i^2/(x-v.i)^2-1)
def P₂ (x : ℝ) := -6*x+2*(v.m-v.i)-2*v.prod*v.i^2/(x-v.i)^3
def T₁ (x : ℝ) := -v.M (v.I x)-(1-x)*v.N (v.I x)*v.D x
def T₂ (x : ℝ) := 2*v.N (v.I x)*v.D x+(1-x)*(v.R (v.I x)*(v.D x)^2+2*v.N (v.I x)*v.D x/(x-v.i))
def F₁ (x : ℝ) := v.P₁ x-v.e*v.T₁ x
def F₂ (x : ℝ) := v.P₂ x-v.e*v.T₂ x

theorem pd (hi : v.i < x) : HasDerivAt v.P (v.P₁ x) x := by
  have hn := (sub_pos.mpr hi).ne'
  have h := hasDerivAt_id' x
  convert! ((((h.pow 2).mul (h.const_sub v.c)).mul (h.sub_const v.b)).div (h.sub_const v.i) hn) using 1
  simp only [Pi.pow_apply,Pi.mul_apply]
  unfold P₁ prod m
  field_simp
  ring

theorem pdd (hi : v.i < x) : HasDerivAt v.P₁ (v.P₂ x) x := by
  have hn := (sub_pos.mpr hi).ne'
  have h := hasDerivAt_id' x
  have he := (hasDerivAt_const x (v.i^2)).div ((h.sub_const v.i).pow 2) (pow_ne_zero _ hn)
  convert! (((h.pow 2).const_mul (-3)).add (h.const_mul (2*(v.m-v.i)))).add ((he.sub_const 1).const_mul v.prod) using 1
  simp only [Pi.pow_apply]
  unfold P₂
  field_simp
  ring

theorem id (hi : v.i < x) : HasDerivAt v.I (-v.D x) x := by
  have h := hasDerivAt_id' x
  convert! h.div (h.sub_const v.i) (sub_pos.mpr hi).ne' using 1
  unfold D
  ring

theorem dd (hi : v.i < x) : HasDerivAt v.D (-2*v.D x/(x-v.i)) x := by
  have hn := (sub_pos.mpr hi).ne'
  convert! (hasDerivAt_const x v.i).div (((hasDerivAt_id' x).sub_const v.i).pow 2) (pow_ne_zero _ hn) using 1
  simp only [Pi.pow_apply]
  unfold D
  field_simp
  ring

theorem md (x : ℝ) : HasDerivAt v.M (v.N x) x := by
  have h := hasDerivAt_id' x
  convert! ((h.pow 3).const_mul v.n).add ((h.pow 2).const_mul v.t) using 1
  unfold N
  ring

theorem nd (x : ℝ) : HasDerivAt v.N (v.R x) x := by
  have h := hasDerivAt_id' x
  convert! ((h.pow 2).const_mul (3*v.n)).add (h.const_mul (2*v.t)) using 1
  unfold R
  ring

theorem td (hi : v.i < x) : HasDerivAt v.T (v.T₁ x) x := by
  convert! ((hasDerivAt_id' x).const_sub 1).mul ((v.md _).comp x (v.id hi)) using 1
  unfold T₁
  simp only [Function.comp_apply]
  ring

theorem tdd (hi : v.i < x) : HasDerivAt v.T₁ (v.T₂ x) x := by
  have hh := (hasDerivAt_id' x).const_sub 1
  have hu := v.id hi
  convert! (((v.md _).comp x hu).neg.sub ((hh.mul ((v.nd _).comp x hu)).mul (v.dd hi))) using 1
  unfold T₂
  simp only [Function.comp_apply,Pi.mul_apply]
  ring

theorem D₁ (hi : v.i < x) : HasDerivAt v.F (v.F₁ x) x :=
  (v.pd hi).sub ((v.td hi).const_mul v.e)
theorem D₂ (hi : v.i < x) : HasDerivAt v.F₁ (v.F₂ x) x :=
  (v.pdd hi).sub ((v.tdd hi).const_mul v.e)
theorem d2 (hi : v.i < x) : iteratedDeriv 2 v.F x=v.F₂ x :=
  second_eq ((eventually_gt_nhds hi).mono fun _ hy => v.D₁ hy) (v.D₂ hi)
theorem smooth (hi : v.i < x) : ContDiffAt ℝ 2 v.F x := by
  have := (sub_pos.mpr hi).ne'
  unfold F P T
  fun_prop (disch := assumption)

theorem Tsign (hi : v.i < x) (ho : x < 1) : 0 < v.T x ∧ v.T₁ x < 0 ∧ 0 < v.T₂ x := by
  have hn := v.np
  have ht := v.tp
  have hd := sub_pos.mpr hi
  have hf := sub_pos.mpr ho
  have hp := v.ip
  have hx := hp.trans hi
  have he : 0 < v.I x := by unfold I; positivity
  have hu : 0 < v.D x := by unfold D; positivity
  have hm : 0 < v.M (v.I x) := by unfold M;positivity
  have hh : 0 < v.N (v.I x) := by unfold N;positivity
  have hr : 0 < v.R (v.I x) := by unfold R;positivity
  refine ⟨mul_pos hf hm,?_,by unfold T₂;positivity⟩
  exact sub_neg.mpr ((neg_neg_of_pos hm).trans (mul_pos (mul_pos hf hh) hu))

theorem before (hi : v.i < x) (hb : x ≤ v.b) : v.F x < 0 := by
  have he : v.P x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sub_pos.mpr (hb.trans_lt v.bc)).le)
      (sub_nonpos.mpr hb)) (sub_pos.mpr hi).le
  exact sub_neg.mpr (he.trans_lt (mul_pos v.pos (v.Tsign hi (hb.trans_lt (v.bc.trans v.c1))).1))

def lip := max v.b (2*v.c/3)
theorem lip_lt : v.lip < v.c := max_lt v.bc (by linarith only [v.cp])

theorem starts (hl : v.b ≤ x) (hu : x ≤ v.lip) : 0 < v.F₁ x := by
  have hi := v.ib.trans_le hl
  have hn := sub_pos.mpr hi
  have hh := hu.trans_lt v.lip_lt
  have hx := v.ip.trans hi
  have hp : 0 < v.P₁ x := by
    have he : v.P₁ x=x*(2*v.c-3*x)*(x-v.b)/(x-v.i)+x^2*(v.c-x)*(v.b-v.i)/(x-v.i)^2 := by
      unfold P₁ prod m
      field_simp
      ring
    rw [he]
    refine add_pos_of_nonneg_of_pos ?_ (div_pos (mul_pos (mul_pos (sq_pos_of_pos hx) (sub_pos.mpr hh))
      (sub_pos.mpr v.ib)) (sq_pos_of_pos hn))
    rcases le_max_iff.mp hu with he|he
    · rw [le_antisymm he hl,sub_self,mul_zero,zero_div]
    exact div_nonneg (mul_nonneg (mul_nonneg hx.le (by linarith only [he])) (sub_nonneg.mpr hl)) hn.le
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg v.pos (v.Tsign hi (hh.trans v.c1)).2.1).trans hp)

theorem tail (hl : v.lip ≤ x) (ho : x < 1) : v.F₂ x < 0 := by
  obtain ⟨hb,hc⟩ := max_le_iff.mp hl
  have hi := v.ib.trans_le hb
  have hp : v.P₂ x < 0 := by
    have := v.pp
    have := v.ip
    have := sub_pos.mpr hi
    unfold P₂ m
    linarith only [v.ip,v.bc,hc,show 0 < 2*v.prod*v.i^2/(x-v.i)^3 by positivity]
  exact sub_neg.mpr (hp.trans (mul_pos v.pos (v.Tsign hi ho).2.2))

end FourCycles.Saddle.Middle.Model
