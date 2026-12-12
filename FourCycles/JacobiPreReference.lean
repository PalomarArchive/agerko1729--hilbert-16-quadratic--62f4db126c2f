module

public import FourCycles.JacobiAscending

@[expose] public section

/-!
# Normalized derivatives before the reference slope in both charts

The pole sum gives lower and upper derivative bounds without
treating the three pole weights as independent parameters.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set

namespace Angular
variable (a : Angular) (z : ℝ)

def distance := z-a.j
def τ := 1-2*a.depth z/z
def tq := a.distance z/z
def poleWeight := a.R (a.distance z)/(a.distance z*a.τ z-a.R (a.distance z))
def G₂ := z*a.lam₂ z/a.lam₁ z
def G₃ := z^2*a.lam₃ z/a.lam₁ z
def H₀ := 4+a.D/(z+a.σ)
def H₁ := z*a.rate z
def H₂ := z^2*a.r₁ z
def G₀ := 3*(1+a.poleWeight z)/a.τ z+1-3*a.poleWeight z+2*a.poleWeight z/a.tq z
def L₀ := max 0 (4-3/a.tq z)

theorem formula : a.H = a.σ+z+a.j+a.depth z+a.R (a.distance z) := by
  unfold Angular.depth distance D
  ring

/-- Pre-reference points of the strictly rising interior branch. -/
structure Point : Prop where
  reg : a.Regular
  above : a.j < z
  rise : 0 < a.lam₁ z
  below : a.lam z < gamma a.P

namespace Point
variable {a z} (r : a.Point z)
include r

theorem hp : 0 < z := a.jPos.trans r.above
theorem hs : 0 < a.distance z := sub_pos.mpr r.above
theorem hN : 0 < z+a.σ := a.Npos r.above
theorem q : a.tq z ∈ Ioo 0 1 :=
  ⟨div_pos r.hs r.hp,(div_lt_one r.hp).mpr (sub_lt_self _ a.jPos)⟩

theorem depth : 0 < a.depth z := by
  have h := r.below
  unfold lam at h
  exact pos_of_mul_pos_right (by linarith only [h]) (mul_pos r.reg.cubic (sq_pos_of_pos r.hp)).le

theorem depth_eq : 2*a.depth z=z*(1-a.τ z) := by
  have h := r.hp
  unfold τ
  field_simp
  ring

theorem slope : a.lam₁ z = a.B*z^2*(a.τ z+a.R₁ (a.distance z)) := by
  unfold lam₁ distance
  rw [r.depth_eq]
  ring

theorem denominator : 0 < a.τ z+a.R₁ (a.distance z) :=
  pos_of_mul_pos_right (r.slope ▸ r.rise) (mul_pos r.reg.cubic (sq_pos_of_pos r.hp)).le

theorem t : a.τ z ∈ Ioo 0 1 := by
  have h := (r.reg.pole_signs r.hs).2.1
  refine ⟨by linarith only [r.denominator,h],?_⟩
  unfold τ
  exact sub_lt_self _ (div_pos (mul_pos (by norm_num) r.depth) r.hp)

theorem small : a.R (a.distance z) < a.distance z*a.τ z := by
  linarith only [(r.reg.pole_signs r.hs).2.2.2,mul_pos r.hs r.denominator]

theorem weight : 0 < a.poleWeight z :=
  div_pos (r.reg.pole_signs r.hs).1 (sub_pos.mpr r.small)

theorem weight_eq : a.R (a.distance z)*(1+a.poleWeight z) = a.distance z*a.τ z*a.poleWeight z := by
  have h := (sub_pos.mpr r.small).ne'
  unfold poleWeight
  field_simp
  ring

theorem G₂_eq : a.G₂ z=4+(3*(1-a.τ z)+z*a.R₂ (a.distance z))/(a.τ z+a.R₁ (a.distance z)) := by
  have h := r.denominator.ne'
  have hp := r.hp.ne'
  have hb := r.reg.cubic.ne'
  rw [G₂,r.slope,lam₂,r.depth_eq,←show a.distance z=z-a.j from rfl]
  field_simp
  ring

theorem G₃_eq : a.G₃ z=2*a.G₂ z-2+z*(4*a.R₂ (a.distance z)+z*a.R₃ (a.distance z))/
    (a.τ z+a.R₁ (a.distance z)) := by
  have h := r.denominator.ne'
  have hp := r.hp.ne'
  have hb := r.reg.cubic.ne'
  rw [G₃,r.slope,lam₃,r.G₂_eq,←show a.distance z=z-a.j from rfl]
  field_simp
  ring

theorem profile : a.f z = a.G₂ z+a.H₁ z := by
  have h := r.rise
  unfold f G₂ H₁ c'
  field_simp

theorem rate_eq : a.H₁ z = a.H₀ z-1/a.tq z := by
  have h := r.hp
  have hs := sub_pos.mpr r.above
  unfold H₁ rate H₀ tq distance
  field_simp

theorem rate₁_eq : a.H₂ z = -a.H₀ z-(a.H₀ z-4)*z/(z+a.σ)+(1/a.tq z)^2 := by
  have h := r.hp
  have hn := r.hN
  have hs := sub_pos.mpr r.above
  unfold H₂ r₁ H₀ tq distance
  field_simp
  ring

theorem shape (hf : 0 < a.c' z) :
    a.f z^2*(a.SlopeShape z-6) =
      -5*(a.G₃ z+3*a.H₁ z*a.G₂ z+2*a.H₁ z^2+a.H₂ z) := by
  have h := r.rise
  unfold f SlopeShape G₃ G₂ H₁ H₂ c''
  field_simp
  ring

theorem pole_bounds :
    2*a.R (a.distance z) ≤ (a.distance z)^2*a.R₂ (a.distance z) ∧
    3*a.R₂ (a.distance z) ≤ -a.distance z*a.R₃ (a.distance z) := by
  have hs := r.hs
  obtain ⟨_,hu,hv⟩ := r.reg.coeff_pos
  unfold R R₂ R₃
  constructor <;> field_simp <;> linarith only [mul_pos hs hu,hv]

theorem excess : z*a.R₂ (a.distance z) ≤ (a.G₂ z-4)*(a.τ z+a.R₁ (a.distance z)) := by
  rw [r.G₂_eq,add_sub_cancel_left,div_mul_cancel₀ _ r.denominator.ne']
  linarith only [r.t.2]

theorem G₀_eq : a.G₀ z = 4 + (3*(1-a.τ z)+z*(2*a.R (a.distance z)/(a.distance z)^2))/
    (a.τ z-a.R (a.distance z)/a.distance z) := by
  have ht := r.t.1
  have hs := r.hs
  have hp := r.hp
  have hh : a.τ z-a.R (a.distance z)/a.distance z =
      (a.distance z*a.τ z-a.R (a.distance z))/a.distance z := by field_simp
  have hu := sub_pos.mpr r.small
  rw [hh]
  unfold G₀ poleWeight tq
  field_simp
  ring

theorem G₂_ge : a.G₀ z ≤ a.G₂ z := by
  have he := r.reg.pole_signs r.hs
  have ht := r.denominator
  have hu : a.R (a.distance z)/a.distance z ≤ -a.R₁ (a.distance z) :=
    (div_le_iff₀ r.hs).mpr (by linarith only [he.2.2.2])
  have hv := (div_le_iff₀ (sq_pos_of_pos r.hs)).mpr
    (r.pole_bounds.1.trans_eq (mul_comm _ _))
  rw [r.G₀_eq,r.G₂_eq,add_le_add_iff_left]
  apply div_le_div₀
    (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr r.t.2.le)) (mul_pos r.hp he.2.2.1).le)
    (add_le_add_right (mul_le_mul_of_nonneg_left hv r.hp.le) _) ht
  linarith only [hu]

theorem four : 4 < a.G₂ z := by
  have h := (mul_pos r.hp (r.reg.pole_signs r.hs).2.2.1).trans_le r.excess
  exact sub_pos.mp (pos_of_mul_pos_left h r.denominator.le)

theorem G₃_le : a.G₃ z ≤ 2*a.G₂ z-2+a.L₀ z*(a.G₂ z-4) := by
  rw [r.G₃_eq,add_le_add_iff_left,div_le_iff₀ r.denominator]
  have hn := (r.reg.pole_signs r.hs).2.2.1
  have he : 4*a.R₂ (a.distance z)+z*a.R₃ (a.distance z) ≤
      (4-3/a.tq z)*a.R₂ (a.distance z) := by
    have ht := r.hp
    have hs := r.hs
    unfold tq
    field_simp
    linarith only [mul_le_mul_of_nonneg_left r.pole_bounds.2 ht.le]
  have hu := he.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) hn.le)
  change 4*a.R₂ (a.distance z)+z*a.R₃ (a.distance z) ≤ a.L₀ z*a.R₂ (a.distance z) at hu
  have hv := mul_le_mul_of_nonneg_left r.excess (show 0 ≤ a.L₀ z from le_max_left _ _)
  linarith only [mul_le_mul_of_nonneg_left hu r.hp.le,hv]

theorem clip : a.τ z*(1+a.poleWeight z-2*a.tq z*a.poleWeight z) <
    3*a.tq z*(1+a.poleWeight z) := by
  have h := r.depth_eq
  change 2*(a.D-a.j-z-a.R (a.distance z)) = _ at h
  have hz := r.hp
  have hu := r.weight_eq
  have he := r.reg.clip
  have hv := add_pos zero_lt_one r.weight
  unfold tq
  field_simp
  have hw : a.distance z=z-a.j := rfl
  rw [hw] at hu h ⊢
  linarith only [mul_lt_mul_of_pos_right he hv,hu,congrArg (fun x => x*(1+a.poleWeight z)) h]

theorem K : a.H+a.j*a.m/(z-a.j)-a.R (a.distance z)=(z+a.σ)/a.tq z+a.depth z := by
  have hs := sub_pos.mpr r.above
  have hz := r.hp
  rw [a.formula z,a.mEq]
  unfold tq distance
  field_simp
  ring

theorem ref_force :
    -a.Y₀ (a.wZ z)-(z+a.σ)*z^2/a.H*a.B₀*a.R (a.distance z)+
      a.β*((z+a.σ)*z^2/a.H*((z+a.σ)/a.tq z+a.depth z)) < a.force z := by
  have he := r.reg.force_min r.above
  rw [←r.K]
  unfold β distance
  unfold β at he
  linarith only [he]

end Point
end Angular
end FourCycles.Jacobi
