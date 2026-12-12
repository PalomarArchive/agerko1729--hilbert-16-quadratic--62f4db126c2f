module

public import FourCycles.PoleFolding
public import FourCycles.AffineSaddle
public import FourCycles.SlideLong

@[expose] public section

/-! # The finite saddle beyond the upper damping zero (§10) -/

namespace FourCycles.DoubleParams
open Set Filter Slide
open scoped Topology
noncomputable section
variable {p : DoubleParams} {J y : ℝ}

theorem A_top (hp : p.regular) (hy : p.K < y) : 0 < p.A y :=
  mul_pos (sub_pos.mpr (hp.1.trans hy)) (sub_pos.mpr hy)

theorem top_slope (hl : p.largeNegative) (hg : p.gapBounds) (hy : p.K < y) :
    p.slope y < min 0 p.γ := by
  let z := 1/(y-1)
  have hz : 0 < z := one_div_pos.mpr (sub_pos.mpr (hl.1.trans hy))
  have he : z < p.gapScale := one_div_lt_one_div_of_lt (sub_pos.mpr hl.1) (sub_lt_sub_right hy 1)
  rw [show y=1+1/z by simp [z]]
  apply lt_min (p.outer_slope_negative hl hg hz he)
  rw [p.slope_poleMix hl.1 hz (sub_pos.mpr he).ne']
  have h := p.poleMix.increases (p.poleMix_valid hl hg) hz he
  have hh : p.poleMix.value 0=p.L := PoleBasis.mix_zero _ _ _ _ _ (hz.trans he)
  rw [hh] at h
  exact sub_lt_self _ (hl.2.2.2.1.trans h)

theorem top_R_pos (hC : 0 < p.C) : ∃ y, p.K < y ∧ 0 < p.R y := by
  let f := fun t : ℝ => p.C+p.e*t+(p.j+p.chart.g)*t^2-(1+p.K)*p.chart.g*t^3+p.q*p.chart.g^2*t^4
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have he : 0 < f 0 := by simpa [f] using hC
  have ht : 0 < 1/(|p.K|+1) := by positivity
  obtain ⟨t,ht,hf⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht)
    ((hf.eventually_const_lt he).filter_mono nhdsWithin_le_nhds)).exists
  have hp : 0 < t := ht.1
  have h₁ : 0 < 1/t := by positivity
  have h₂ : |p.K|+1 < 1/t := (lt_div_iff₀ hp).mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp ht.2)
  refine ⟨1/t,((le_abs_self _).trans_lt (lt_add_one _)).trans h₂,?_⟩
  rw [show p.R (1/t)=f t/t^2 by rw [p.R_eq h₁.ne']; unfold f; field_simp; ring]
  exact div_pos hf (sq_pos_of_pos hp)

theorem smooth_R (hy : 0 < y) : DifferentiableAt ℝ p.R y := by
  unfold R Perko.Chart.R Poly.eval
  fun_prop (disch := positivity)

structure TopSaddle (p : DoubleParams) (J : ℝ) : Prop where
  reg : p.regular
  index : p.largeNegative
  gap : p.gapBounds
  bound : p.K < J
  root : p.R J=0
  lower : ∀ y ∈ Ico p.K J, p.R y < 0
  upper : ∀ y ∈ Ioi J, 0 < p.R y

theorem top_saddle (hp : p.regular) (hl : p.largeNegative) (hg : p.gapBounds) :
    ∃ J, TopSaddle p J := by
  have hK : 0 < p.K := zero_lt_one.trans hp.1
  have hv : p.R p.K < 0 := neg_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hp.1)).mp hl.2.2.2.2.2)
  have pos {x : ℝ} (hx : p.K < x) : 0 < p.S x := Real.rpow_pos_of_pos (hK.trans hx) _
  have he (x : ℝ) (hx : p.K < x) := p.D_deriv hp (hK.trans hx) (hp.1.trans hx).ne' hx.ne'
  have hd : StrictMonoOn p.D (Ioi p.K) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hx => (he _ hx).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro x hx
    rw [(he x hx).deriv,←neg_mul]
    apply mul_pos (neg_pos.mpr ((top_slope hl hg hx).trans_le (min_le_left _ _)))
    exact div_pos (mul_pos (A_top hp hx) (pos hx)) (pow_pos (hK.trans hx) _)
  obtain ⟨y,hy,hy'⟩ := top_R_pos hl.2.2.1
  obtain ⟨J,hJ,hJ'⟩ := intermediate_value_Icc hy.le
    (fun x hx => (smooth_R (p := p) (hK.trans_le hx.1)).continuousAt.continuousWithinAt)
    ⟨hv.le,hy'.le⟩
  have ht := hJ.1.lt_of_ne (fun he => hv.ne (he.symm ▸ hJ'))
  have h₀ : p.D J=0 := by simp [D,N,hJ']
  refine ⟨J,hp,hl,hg,ht,hJ',?_,?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with rfl|hx'
    · exact hv
    have hu := (hd hx' ht hx.2).trans_eq h₀
    exact lt_of_not_ge (fun h => hu.not_ge (mul_nonneg (pos hx').le (div_nonneg h (A_top hp hx').le)))
  intro x hx
  have he := ht.trans hx
  have hu := h₀.symm.trans_lt (hd ht he hx)
  exact (div_pos_iff_of_pos_right (A_top hp he)).mp (pos_of_mul_pos_right hu (pos he).le)

namespace TopSaddle

def A (p : DoubleParams) (J : ℝ) := -p.chart.damping J
def B (p : DoubleParams) (J : ℝ) := J*deriv p.R J

variable (h : TopSaddle p J)
include h

theorem pos : 0 < J := (zero_lt_one.trans h.reg.1).trans h.bound

theorem damp : 0 < A p J := by
  rw [A,p.damping_eq h.reg h.pos.ne',neg_div,neg_neg]
  exact div_pos (A_top h.reg h.bound) h.pos

theorem product : B p J = -p.slope J*(A p J)^2 := by
  have hp := h.pos
  have ha : 0 < p.A J := A_top h.reg h.bound
  have hs : 0 < p.S J := Real.rpow_pos_of_pos hp _
  have hr := (smooth_R (p := p) hp).hasDerivAt
  have hu : DifferentiableAt ℝ p.A J := by unfold DoubleParams.A; fun_prop
  have hh := (p.S_deriv hp).mul (hr.div hu.hasDerivAt ha.ne')
  have hd := p.D_deriv h.reg hp (h.reg.1.trans h.bound).ne' h.bound.ne'
  have hv := hh.unique hd
  simp only [Pi.div_apply,h.root,zero_div,mul_zero,zero_mul,sub_zero,zero_add,Fd] at hv
  rw [B,A,p.damping_eq h.reg hp.ne']
  field_simp at hv ⊢
  nlinarith only [hv]

theorem restoring : 0 < B p J := by
  rw [h.product]
  exact mul_pos (neg_pos.mpr ((top_slope h.index h.gap h.bound).trans_le (min_le_left _ _)))
    (sq_pos_of_pos h.damp)

theorem affine_slope : LinearSaddle.μ (A p J) (B p J) = p.slope J := by
  rw [LinearSaddle.μ,h.product]
  have hp := h.damp
  field_simp

end TopSaddle
end
end FourCycles.DoubleParams
