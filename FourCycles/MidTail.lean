module

public import FourCycles.MidRight

@[expose] public section

/-! # Control of the exterior height test at infinity -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Model
variable (v : Model) {x : ℝ}

def radius := v.t+v.i+v.prod/v.n
def C₁ (r i x : ℝ) := (3*x-2*i)*(x-i)+3*x*(r-x)
def C₂ (r i x : ℝ) := x*(x-i)+2*(r-x)*i

theorem certificate {y z a : ℝ} (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) :
    let r := y+z
    let i := 2*y/5
    let x := 3*r/4+a
    (r/2-i)^2*C₁ r i x < 2*(x-i)^4 ∧ (r/2-i)^2*C₂ r i x < 2*(r-i)*(x-i)^3 := by
  dsimp only
  constructor <;> rw [←sub_pos] <;> simp only [C₁,C₂] <;> ring_nf <;> positivity

theorem prod_cap : v.prod ≤ (1/2-v.i)^2 := by
  have hh : 0 ≤ (v.b+v.c)/2-v.i := by linarith only [v.ib,v.bc]
  refine le_trans ?_ (pow_le_pow_left₀ hh (by linarith only [v.small]) 2)
  unfold prod
  linarith only [sq_nonneg (v.b-v.c)]

theorem ratios (hx : 3/4 < x) (ho : x < 1) :
    v.prod*C₁ 1 v.i x/(x-v.i)^4 < 2 ∧ v.prod*C₂ 1 v.i x/(v.n*(x-v.i)^3) < 2 := by
  have hi := v.ip
  have ht := sub_pos.mpr ho
  have hd : 0 < x-v.i := by linarith only [hx,v.i1]
  have hh : 0 < 3*x-2*v.i := by linarith only [hd,hi]
  have hp : 0 < x := by linarith only [hx]
  have hw := certificate (show 0 < 5*v.i/2 by positivity)
    (show 0 < 1-5*v.i/2 by linarith only [v.i1]) (sub_pos.mpr hx)
  dsimp only at hw
  rw [show 5*v.i/2+(1-5*v.i/2)=1 by ring,show 2*(5*v.i/2)/5=v.i by ring] at hw
  rw [show 3*1/4+(x-3/4)=x by ring] at hw
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right v.prod_cap (by unfold C₁; positivity)).trans_lt hw.1
  rw [div_lt_iff₀ (mul_pos v.np (pow_pos hd 3)),←mul_assoc]
  exact (mul_le_mul_of_nonneg_right v.prod_cap (by unfold C₂; positivity)).trans_lt hw.2

theorem loose : v.e < v.prod/v.n := by
  rw [lt_div_iff₀ v.np]
  apply (mul_lt_mul_iff_left₀ v.ip).mp
  have hh := mul_pos (mul_pos v.pos v.np) v.tp
  unfold n t m at hh
  unfold n prod
  linarith only [v.bound,hh]

theorem fast (hx : 3/4 < x) (ho : x < 1) : v.F₁ x < -x*(3*x-2) := by
  have hi : v.i < x := by linarith only [hx,v.i1]
  have he := mul_lt_mul_of_neg_right v.loose (v.Tsign hi ho).2.1
  change v.P₁ x-v.e*v.T₁ x < _
  apply lt_trans (sub_lt_sub_left he (v.P₁ x))
  have eq : v.P₁ x-v.prod/v.n*v.T₁ x =
      -x*(3*x-2) + x*v.i*(v.prod*C₁ 1 v.i x/(x-v.i)^4-2) +
        x*v.t*(v.prod*C₂ 1 v.i x/(v.n*(x-v.i)^3)-2) := by
    unfold P₁ T₁ M N D I C₁ C₂
    field_simp [v.np.ne',(sub_pos.mpr hi).ne']
    unfold t
    ring
  obtain ⟨h₁,h₂⟩ := v.ratios hx ho
  have hp := v.ip.trans hi
  rw [eq]
  linarith only [mul_neg_of_pos_of_neg (mul_pos hp v.ip) (sub_neg.mpr h₁),
    mul_neg_of_pos_of_neg (mul_pos hp v.tp) (sub_neg.mpr h₂)]

theorem radius_eq : v.radius*v.n = (1-v.b)*(1-v.c) := by
  unfold radius
  field_simp [v.np.ne']
  unfold prod n t m
  ring

theorem shallow (hx : 3/4 < x) (ho : x < 1) : v.F x+v.radius/9 < x^2*(1-x) := by
  have hi : v.i < x := by linarith only [hx,v.i1]
  have hd := sub_pos.mpr hi
  have hp := v.pp
  have hv := v.np
  have he : v.P x=x^2*(1-x)-x^2*(v.t+v.i+v.prod/(x-v.i)) := by
    unfold P prod t m
    field_simp
    ring
  have hh : v.radius ≤ v.t+v.i+v.prod/(x-v.i) := by
    unfold radius n
    gcongr
  have hpos : 0 < v.radius := add_pos (add_pos v.tp v.ip) (div_pos hp hv)
  have hu : 1/9 < x^2 := by nlinarith only [hx]
  have hg := (mul_lt_mul_of_pos_right hu hpos).trans_le (mul_le_mul_of_nonneg_left hh (sq_nonneg x))
  rw [F,he]
  linarith only [hg,mul_pos v.pos (v.Tsign hi ho).1]

end FourCycles.Saddle.Middle.Model
