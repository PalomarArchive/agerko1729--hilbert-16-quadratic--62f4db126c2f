module

public import FourCycles.MidWing

@[expose] public section

/-! # The right section pole and its derivative (§8.3) -/
namespace FourCycles.Saddle.Middle.Range
open Set Filter
open scoped Topology
noncomputable section
variable {p : Params} (h : Range p)
include h

theorem right_limit : Tendsto (right p) (𝓝[>] 0) (𝓝[>] p.A) := by
  have hy : p.A < p.A+1 := lt_add_one _
  have hu := height_pos p h.reg (h.A.trans hy) hy.ne'
  have ht := (right_cont p h.reg hy 0 ⟨le_rfl,hu.le⟩).tendsto
  rw [right_zero p h.reg] at ht
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ht.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hu)),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with u hx
  exact (right_spec p h.reg hy ⟨hx.1,hx.2.le⟩).1

omit h in
private theorem reciprocal (A : ℝ) (n : ℕ) (hn : 0<n) :
    Tendsto (fun y => ((y-A)^n)⁻¹) (𝓝[>] A) atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  have hc : ContinuousAt (fun y => (y-A)^n) A := by fun_prop
  refine ⟨?_,?_⟩
  · simpa only [sub_self,zero_pow hn.ne'] using (hc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact pow_pos (sub_pos.mpr (show A < y from hy)) n

theorem force_limit : Tendsto (W p ∘ right p) (𝓝[>] 0) atTop := by
  apply Tendsto.comp _ h.right_limit
  let f := fun y => Measure.base p y*(y-p.A)+p.α*S p y
  have hc : ContinuousAt f p.A :=
    ((Measure.base_c h.reg h.index).mul (continuousAt_id.sub continuousAt_const)).add
      ((S_deriv p h.A).continuousAt.const_mul p.α)
  have hp : 0<f p.A := by
    simpa only [f,sub_self,mul_zero,zero_add] using mul_pos h.α (S_pos p h.A)
  apply ((hc.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hp (reciprocal p.A 1 (by decide))).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' := h.A.trans hy
  rw [force_regular p h.A h.reg.2.1 h.reg.2.2.1 (by linarith [h.q]) h.reg.2.2.2 hy' hy.ne']
  unfold f Measure.base pole
  field_simp [(sub_pos.mpr (show p.A < y from hy)).ne']

theorem slope_limit : Tendsto (slope p ∘ right p) (𝓝[>] 0) atBot := by
  apply Tendsto.comp _ h.right_limit
  let f := fun y => -p.γ*(y-p.A)^3 + y^2/(1+y)*
    (p.α*(p.k*p.A+p.q*y)+(y-p.A)^2*(p.θ*p.k-p.β*(p.k-p.q*y)/(1+y)^2))
  have ha := h.A
  have hc : ContinuousAt f p.A := by unfold f;fun_prop (disch := positivity)
  have he : f p.A=p.A^2/(1+p.A)*(p.α*p.A) := by unfold f Params.k;ring
  have hp : 0<f p.A := by rw [he];have := h.α;positivity
  have ht := (hc.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hp (reciprocal p.A 3 (by decide))
  apply (tendsto_neg_atTop_atBot.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hv := ha.trans hy
  have hu := S_pos p hv
  change -(f y*((y-p.A)^3)⁻¹)=slope p y
  unfold f slope regularD Sd Jd poleD heightD
  field_simp [(sub_pos.mpr (show p.A < y from hy)).ne']
  ring

end
end FourCycles.Saddle.Middle.Range
