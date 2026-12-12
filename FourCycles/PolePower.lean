module

public import FourCycles.CubicShape
public import FourCycles.PoleHeight

@[expose] public section

/-! # Curvature of the ordinary transformed slope, in the height variable -/
namespace FourCycles.Cubic.Ordinary
open Filter
open scoped Topology
noncomputable section
variable {W S : ℝ → ℝ} {x v u : ℝ}

theorem power_jet (hq : ∀ᶠ t in 𝓝 x, HasDerivAt W (S t) t ∧ DifferentiableAt ℝ S t)
    (hs : HasDerivAt S v x) (hu : HasDerivAt (deriv S) u x) (he : S x < 2/9) :
    iteratedDeriv 2 (power W) x =
      (2/9:ℝ)*(2/9-S x)^(-(8/3:ℝ))*(5*v^2+3*(2/9-S x)*u) := by
  let g := fun t => (2/3:ℝ)*deriv S t*(2/9-S t)^(-(5/3:ℝ))
  have hn := (sub_pos.mpr he).ne'
  have hi : power W =ᶠ[𝓝 x] fun t => (2/9-S t)^(-(2/3:ℝ)) := by
    filter_upwards [hq] with t ht
    unfold power
    rw [ht.1.deriv]
  have hh : deriv (power W) =ᶠ[𝓝 x] g := by
    filter_upwards [hi.deriv,hq,hs.continuousAt.eventually_lt continuousAt_const he] with t ht hd hlt
    rw [ht]
    have hr := (hd.2.hasDerivAt.const_sub (2/9)).rpow_const
      (p := -(2/3:ℝ)) (Or.inl (sub_pos.mpr hlt).ne')
    rw [hr.deriv,show -(2/3:ℝ)-1= -(5/3:ℝ) by norm_num]
    unfold g; ring
  have hd := (hu.const_mul (2/3)).mul
    ((hs.const_sub (2/9)).rpow_const (p := -(5/3:ℝ)) (Or.inl hn))
  change HasDerivAt g _ x at hd
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,hh.deriv_eq,hd.deriv,hs.deriv,
    show -(5/3:ℝ)-1= -(8/3:ℝ) by norm_num,show -(5/3:ℝ)= -(8/3:ℝ)+1 by norm_num,
    Real.rpow_add_one hn]
  ring

end
end FourCycles.Cubic.Ordinary

namespace FourCycles.DoubleParams.PoleReading
open Filter PoleBasis Cubic.Ordinary
open scoped Topology
noncomputable section
variable {p : DoubleParams} {Z W S : ℝ → ℝ} {x : ℝ}

theorem power_eq (hp : p.regular) (h : ∀ᶠ u in 𝓝 x, p.PoleReading Z S u)
    (hw : ∀ᶠ u in 𝓝 x, HasDerivAt W (S u) u) (hs : S x < 2/9) :
    iteratedDeriv 2 (power W) x = -((2/9:ℝ)*(2/9-S x)^(-(8/3:ℝ))/p.rate (Z x)^2) *
      P (H (-p.q) p.gapScale (Z x)) (2/9-S x) (p.poleMix.first (Z x)) (p.poleMix.second (Z x)) := by
  rw [power_jet (hw.and (h.mono fun t ht => ht.first.differentiableAt))
    h.self_of_nhds.first (second hp h) hs]
  unfold P
  ring

theorem outer (hp : p.regular) (hl : p.largeNegative) (hg : p.gapBounds)
    (v : p.PoleReading Z S x) (he : Z x < p.gapScale) :
    S x < min 0 p.γ ∧ 0 < deriv S x ∧
      Good (H (-p.q) p.gapScale (Z x)) (2/9-S x) (p.poleMix.first (Z x)) (p.poleMix.second (Z x)) := by
  have hx := p.outer_curvature hp hl hg v.pos he
  have hn := p.outer_slope_negative hl hg v.pos he
  have hi : p.slope (1+1/Z x) = S x :=
    (p.slope_poleMix hp.1 v.pos (sub_ne_zero.mpr v.apart)).trans v.slope.eq_of_nhds.symm
  rw [hi] at hx hn
  have hf := p.poleMix.increases (p.poleMix_valid hl hg) v.pos he
  have h₀ : p.poleMix.value 0=p.L := mix_zero _ _ _ _ _ (v.pos.trans he)
  have hh : S x < p.γ := by rw [v.slope.eq_of_nhds]; linarith [hl.2.2.2.1]
  rw [v.first.deriv]
  exact ⟨lt_min hn hh,div_pos_of_neg_of_neg (neg_neg_of_pos hx.inc) ((p.rate_sign hp v.pos).1.mpr he),hx⟩

theorem factor_pos (hp : p.regular) (v : p.PoleReading Z S x) (hg : S x < 2/9) :
    0 < (2/9:ℝ)*(2/9-S x)^(-(8/3:ℝ))/p.rate (Z x)^2 := by
  have hh := sub_pos.mpr hg
  have hn := p.rate_ne hp v.pos v.apart
  positivity

end
end FourCycles.DoubleParams.PoleReading
