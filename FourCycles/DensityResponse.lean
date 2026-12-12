module

public import FourCycles.FirstBarrier
public import FourCycles.SwingTrial
public import FourCycles.SimpleShots

@[expose] public section

/-!
# A lower bound for the first duration response (§8.3)

The bound suffices for strict increase of the logarithmic variation
of the weight. At nonnegative force the affine comparison gives a
nonnegative response. At negative force a direct differential
inequality controls the barrier.
-/

open Set Filter Real
open scoped Topology
noncomputable section
namespace FourCycles.Response.Order.Varying
variable {r t b : ℝ} (p : Varying r)

def g (t : ℝ) := exp (t/2) - exp (-t/2)
def row (z : ℝ) := z*(1+3*z^2)/(1-z^2)^2
def rowD (z : ℝ) := (1+12*z^2+3*z^4)/(1-z^2)^3
def addend (t z : ℝ) := 4*g t*row z
def total (t : ℝ) := p.T t+addend t (p.z t)

private theorem gd (t : ℝ) : HasDerivAt g ((exp (t/2)+exp (-t/2))/2) t := by
  have h := hasDerivAt_id' t
  refine ((h.div_const 2).exp.sub (h.neg.div_const 2).exp).congr_deriv ?_
  dsimp
  ring

private theorem gpos (ht : 0 < t) : 0 < g t := sub_pos.mpr (exp_lt_exp.mpr (by linarith))

private theorem rowd {z : ℝ} (hz : z ∈ Ioo 0 1) : HasDerivAt row (rowD z) z := by
  have h := hasDerivAt_id' z
  have hv : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  refine ((h.mul (((h.pow 2).const_mul 3).const_add 1)).div (((h.pow 2).const_sub 1).pow 2)
    (pow_ne_zero _ hv.ne')).congr_deriv ?_
  dsimp [rowD]
  field_simp
  ring

private theorem add_pos {z : ℝ} (ht : 0 < t) (hz : z ∈ Ioo 0 1) : 0 < addend t z := by
  have := gpos ht
  have := hz.1
  have : 0 < 1-z^2 := by nlinarith [hz.2]
  unfold addend row
  positivity

private theorem time_defect {z : ℝ} (ht : 0 < t) (hz : z ∈ Ioo 0 1) :
    B t z < 4*((exp (t/2)+exp (-t/2))/2)*row z := by
  have hp := hz.1
  have hq := hz.2
  have hv : 0 < 1-z^2 := by nlinarith
  have he : 4*((exp (t/2)+exp (-t/2))/2)*row z-B t z =
      2*g t*z^2*(3+z^2)/(1-z^2)^2 := by
    unfold row B g
    field_simp
    ring
  have := gpos ht
  apply sub_pos.mp
  rw [he]
  positivity

private theorem position_defect {z σ : ℝ} (ht : 0 < t) (hz : z ∈ Ioo 0 1) (hσ : σ < 0) :
    addend t z/(2*z) < 4*g t*(rowD z*((1-z^2)*(1/2-2*z*σ))) := by
  have hp := hz.1
  have hq := hz.2
  have hv : 0 < 1-z^2 := by nlinarith
  have hg := gpos ht
  have hd : 0 < rowD z := by unfold rowD;positivity
  have he : 4*g t*(rowD z*((1-z^2)/2))-addend t z/(2*z) =
      6*g t*z^2*(3+z^2)/(1-z^2)^2 := by
    unfold rowD addend row
    field_simp
    ring
  have hh : addend t z/(2*z) < 4*g t*(rowD z*((1-z^2)/2)) := by
    apply sub_pos.mp
    rw [he]
    positivity
  refine hh.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ hd) (by positivity))
  linarith only [mul_neg_of_pos_of_neg (mul_pos hp hv) hσ]

private theorem total_d (ht : t ∈ Ioo 0 r) :
    HasDerivAt p.total (p.T t/(2*p.z t)-B t (p.z t)+
      (4*((exp (t/2)+exp (-t/2))/2)*row (p.z t)+
       4*g t*(rowD (p.z t)*((1-(p.z t)^2)*(1/2-2*p.z t*p.σ t))))) t := by
  have h := p.zmem t (Ioo_subset_Ioc_self ht)
  refine ((p.Td t ht).add (((gd t).const_mul 4).mul ((rowd h).comp t (p.zd t ht)))).congr_deriv ?_
  dsimp

theorem Upward.duration_bound (h : p.Upward) (hb : b ∈ Ioo 0 r) :
    -addend b (p.z b) < p.T b := by
  have hpos (x : ℝ) (hx : x ∈ Ioo 0 r) (hs : 0 ≤ p.σ x) : 0 < p.total x :=
    add_pos_of_nonneg_of_pos (h.positive p hx hs) (add_pos hx.1 (p.zmem x (Ioo_subset_Ioc_self hx)))
  have hs := p.σlim.eventually (eventually_gt_nhds (show (-1:ℝ)<0 by norm_num))
  obtain ⟨l,hl,hv⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hb.1 zero_lt_one)) hs).exists
  have h₁ := hl.2.trans_le (min_le_left _ _)
  have h₂ := hl.2.trans_le (min_le_right _ _)
  have hp : 1 < 1/l := (lt_div_iff₀ hl.1).mpr (by linarith)
  have ha := hpos l ⟨hl.1,h₁.trans hb.2⟩ (by linarith)
  have sub : Icc l b ⊆ Ioo 0 r := fun _ hx => ⟨hl.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
  have hz (x) (hx : x ∈ Icc l b) (he : p.total x = 0) : 0 < deriv p.total x := by
    have ht := sub hx
    have hσ := lt_of_not_ge (fun hv => (hpos x ht hv).ne' he)
    have hy := p.zmem x (Ioo_subset_Ioc_self ht)
    unfold total at he
    rw [(p.total_d ht).deriv,show p.T x = -addend x (p.z x) by linarith,neg_div]
    linarith only [time_defect ht.1 hy,position_defect ht.1 hy hσ]
  have ht := Excursion.upcross h₁ (fun _ h => (p.total_d (sub h)).differentiableAt) hz ha.le
  unfold total at ht
  linarith only [ht]

end FourCycles.Response.Order.Varying
end
