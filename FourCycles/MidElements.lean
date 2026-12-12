module

public import FourCycles.MidJet

@[expose] public section

/-! # Elementary interior slope summands -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle.Model
variable (z : Model) {x : ℝ}

def smallL (x : ℝ) := 7/(3*x)+1/(z.i-x)

theorem small_lt (hx : 0 < x) (hi : x < z.i) : z.smallL x < z.L x := by
  have hh : 0 < 1-x := by linarith only [hi,z.i1]
  have hm : z.m/(1-x)<5/3 := (div_lt_iff₀ hh).mpr (by unfold m;linarith only [hi,z.i1,z.small])
  unfold smallL L
  rw [show x-z.i=-(z.i-x) by ring,div_neg,sub_neg_eq_add,add_lt_add_iff_right,←div_div]
  exact div_lt_div_of_pos_right (by linarith only [hm]) hx

theorem from_small {f : ℝ → ℝ} (hx : 0 < x) (hi : x < z.i) (hf : ContDiffAt ℝ 2 f x)
    (hp : 0 < f x) (hd : 0 < deriv f x) (he : 5*(deriv f x)^2 ≤ 3*f x*bend (z.smallL x) f x) :
    Strong (z.L x) f x := by
  refine ⟨hf,hp,hd,he.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))⟩
  exact add_lt_add_right (mul_lt_mul_of_pos_right (z.small_lt hx hi) hd) _

theorem sqD (x : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
  convert! (hasDerivAt_id' x).pow 2 using 1
  ring

theorem sqStrong (hx : 0 < x) (hi : x < z.i) : Strong (z.L x) (fun x => x^2) x := by
  have he : iteratedDeriv 2 (fun x : ℝ => x^2) x=2 := by
    apply second_eq (Eventually.of_forall sqD)
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have h := sub_pos.mpr hi
  apply z.from_small (f := fun y => y^2) hx hi (by fun_prop) (sq_pos_of_pos hx) (by rw [(sqD x).deriv];positivity)
  rw [bend,he,(sqD x).deriv,smallL]
  field_simp
  linarith only [hx]

theorem Hd (x : ℝ) : HasDerivAt z.H (3*x*(z.i-x)) x := by
  convert! (sqD x).mul ((hasDerivAt_id' x).const_sub (3*z.i/2)) using 1
  ring

theorem HStrong (hx : 0 < x) (hi : x < z.i) : Strong (z.L x) z.H x := by
  have he : iteratedDeriv 2 z.H x=3*z.i-6*x := by
    apply second_eq (Eventually.of_forall z.Hd)
    have h := hasDerivAt_id' x
    convert! (h.const_mul 3).mul (h.const_sub z.i) using 1
    ring
  have h := sub_pos.mpr hi
  have hp : 0 < 3*z.i/2-x := by linarith only [hx,hi]
  apply z.from_small (f := z.H) hx hi (by unfold H;fun_prop)
    (mul_pos (sq_pos_of_pos hx) hp) (by rw [(z.Hd x).deriv];positivity)
  have eq : 3*z.H x*bend (z.smallL x) z.H x-5*(deriv z.H x)^2 = 15*x^3*(z.i-x) := by
    rw [bend,he,(z.Hd x).deriv,smallL,H]
    field_simp
    ring
  rw [← sub_nonneg,eq]
  positivity

theorem Bd (hi : x < z.i) : HasDerivAt z.B (x*(2*z.i-x)/(z.i-x)^2) x := by
  convert! (sqD x).div ((hasDerivAt_id' x).const_sub z.i) (sub_pos.mpr hi).ne' using 1
  ring

theorem BStrong (hx : 0 < x) (hi : x < z.i) : Strong (z.L x) z.B x := by
  have hi' := sub_pos.mpr hi
  have he : iteratedDeriv 2 z.B x=2*z.i^2/(z.i-x)^3 := by
    apply second_eq ((eventually_lt_nhds hi).mono fun _ h => z.Bd h)
    have h := hasDerivAt_id' x
    convert! (h.mul (h.const_sub (2*z.i))).div ((h.const_sub z.i).pow 2) (pow_ne_zero _ hi'.ne') using 1
    simp only [Pi.mul_apply,Pi.pow_apply]
    field_simp
    ring
  have hp : 0 < 2*z.i-x := by linarith only [hx,hi]
  apply z.from_small (f := z.B) hx hi (by unfold B;fun_prop (disch := positivity))
    (div_pos (sq_pos_of_pos hx) hi') (by rw [(z.Bd hi).deriv];positivity)
  have eq : 3*z.B x*bend (z.smallL x) z.B x-5*(deriv z.B x)^2 =
      5*x^3/(z.i-x)^3 + 4*x^4/(z.i-x)^4 := by
    rw [bend,he,(z.Bd hi).deriv,smallL,B]
    field_simp
    ring
  rw [← sub_nonneg,eq]
  positivity

end FourCycles.Saddle.Middle.Model
