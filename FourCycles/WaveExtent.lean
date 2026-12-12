module

public import FourCycles.ResponseSection
public import FourCycles.FlightSlope

@[expose] public section

/-!
# Duration and the greatest height of an excursion

When the force grows at most like a line of slope one fourth
above some fixed height, the returning speed admits a common
linear bound there. The greatest height then grows at most
exponentially with the duration.
-/

namespace FourCycles.Response.Order.Wave
open Set Filter
open scoped Topology
noncomputable section

variable {r : ℝ} (v : Wave r) {b x t : ℝ}

theorem return_bound (ht : t ∈ Ioo 0 r) (hb : 0 ≤ b)
    (hw : ∀ u ∈ Icc (v.U t) (v.U 0), 4*v.W u < u+b) : 2*v.n t < v.U t+b := by
  let f := fun x => v.U x+b-2*v.n x
  have ht' := Ioo_subset_Icc_self ht
  have hr := ht.1.trans ht.2
  have hpos : 0 < f 0 := by
    unfold f
    rw [v.n0,mul_zero,sub_zero]
    exact add_pos_of_pos_of_nonneg ((v.Umem ht).1.trans (v.Umem ht).2) hb
  have hcont : ContinuousWithinAt f (Icc 0 r) 0 :=
    ((v.Uc.add continuousOn_const).sub (continuousOn_const.mul v.nc)) _ ⟨le_rfl,hr.le⟩
  have hv : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < f u :=
    (hcont.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hr))).eventually (eventually_gt_nhds hpos)
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 t from Ioo_mem_nhdsGT ht.1).and hv).exists
  have hd {x : ℝ} (hx : x ∈ Icc u t) : HasDerivAt f
      (v.p x*(v.n x-2*v.W (v.U x))/(v.p x+v.n x)) x := by
    have hy : x ∈ Ioo 0 r := ⟨hu.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
    convert! ((v.Ud _ hy).add_const b).sub ((v.nd _ hy).const_mul 2) using 1
    ring
  have he : 0 < f t := by
    apply Excursion.upcross hu.2 (fun _ hx => (hd hx).differentiableAt) _ hu'.le
    intro x hx hzero
    have hy : x ∈ Ioo 0 r := ⟨hu.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
    have ha := hw (v.U x) ⟨v.falling.antitoneOn (Ioo_subset_Icc_self hy) ht' hx.2,(v.Umem hy).2.le⟩
    have hp := v.ppos (Ioo_subset_Ioc_self hy)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self hy)).1
    rw [(hd hx).deriv]
    have hv' : 0 < v.n x-2*v.W (v.U x) := by unfold f at hzero; linarith only [ha,hzero]
    positivity
  exact sub_pos.mp he

theorem extent (hr : 0 < r) (hx : 0 < x) (hb : 0 ≤ b)
    (hw : ∀ u ∈ Icc x (v.U 0), 4*v.W u < u+b) : v.U 0 ≤ (x+b)*Real.exp r := by
  have hxb := add_pos_of_pos_of_nonneg hx hb
  rcases le_or_gt (v.U 0) x with hl|hl
  · exact (hl.trans (le_add_of_nonneg_right hb)).trans (le_mul_of_one_le_right hxb.le (Real.one_le_exp hr.le))
  let t := v.time x
  have ht : t ∈ Ioo 0 r := v.tinner hr ⟨hx,hl⟩
  have he : v.U t=x := v.Ut hr ⟨hx.le,hl.le⟩
  let f := fun u => (v.U u+b)*Real.exp u
  have hmono : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (((v.Uc.mono (Icc_subset_Icc_right ht.2.le)).add continuousOn_const).mul Real.continuous_exp.continuousOn)
    rw [interior_Icc]
    intro u hu
    have hi : u ∈ Ioo 0 r := ⟨hu.1,hu.2.trans ht.2⟩
    have hd := ((v.Ud _ hi).add_const b).mul (Real.hasDerivAt_exp u)
    change 0 < deriv f u
    change HasDerivAt f _ u at hd
    rw [hd.deriv]
    have hux := (v.falling (Ioo_subset_Icc_self hi) (Ioo_subset_Icc_self ht) hu.2)
    rw [he] at hux
    have hv := v.return_bound hi hb (fun _ hy => hw _ ⟨hux.le.trans hy.1,hy.2⟩)
    have hp := v.ppos (Ioo_subset_Ioc_self hi)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self hi)).1
    have hh : -v.n u < -v.p u*v.n u/(v.p u+v.n u) := by
      rw [lt_div_iff₀ (add_pos hp hn)]
      linarith only [sq_pos_of_pos hn]
    have hh' : 0 < -v.p u*v.n u/(v.p u+v.n u)+(v.U u+b) := by linarith only [hv,hn,hh]
    linarith only [mul_pos hh' (Real.exp_pos u)]
  have hh := hmono ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1
  unfold f at hh
  rw [Real.exp_zero,mul_one,he] at hh
  exact ((le_add_of_nonneg_right hb).trans hh.le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) hxb.le)

end
end FourCycles.Response.Order.Wave
