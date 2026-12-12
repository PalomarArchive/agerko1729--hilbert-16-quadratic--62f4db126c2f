module

public import FourCycles.SaddleFolding
public import FourCycles.RegularMatch
public import FourCycles.ResponseQuarter

@[expose] public section

/-! # Strict duration-derivative order at a neutral weak match -/

namespace FourCycles.Saddle.Measure
open Set Filter
open scoped Topology
noncomputable section
section
variable {p : Params} {w : Shape p} (hp : WeakPower.Profile p) (hw : CubicWeak w) (hz : p.α = 0)

include hp hw hz

theorem wave_lines_profile {r l n : ℝ} (hl : l ∈ Ioo 0 p.A) (hn : p.A < n)
    (o i : Response.Order.Wave r)
    (ho : o.S = slope p ∘ right p) (hi : i.S = slope p ∘ left p)
    (h₁ : o.U 0 = height p n) (h₂ : i.U 0 = height p l) : o.Lines i := by
  have H := hp.reg
  have low {s : ℝ} (hs : s ∈ Ioc 0 (i.U 0)) := left_spec p H hl.1 hl.2 (h₂ ▸ hs)
  have high {s : ℝ} (hs : s ∈ Ioc 0 (o.U 0)) := right_spec p H hn (h₁ ▸ hs)
  have he : StrictMonoOn (right p) (Ioc 0 (o.U 0)) := by
    intro a ha b hb hab
    obtain ⟨ha',_,he,_⟩ := high ha
    obtain ⟨hb',_,hf,_⟩ := high hb
    exact ((height_mono p H).lt_iff_lt ha'.le hb'.le).mp (he.trans_lt (hab.trans_eq hf.symm))
  have hd : StrictAntiOn (left p) (Ioc 0 (i.U 0)) := by
    intro a ha b hb hab
    obtain ⟨ha₁,ha₂,he,_⟩ := low ha
    obtain ⟨hb₁,hb₂,hf,_⟩ := low hb
    exact ((height_anti p H).lt_iff_gt ⟨hl.1.trans_le ha₁,ha₂.le⟩ ⟨hl.1.trans_le hb₁,hb₂.le⟩).mp
      (he.trans_lt (hab.trans_eq hf.symm))
  constructor
  · intro s hs
    rw [ho,Function.comp_apply]
    exact ((WeakPower.exterior_profile hw hp hz (high hs).1).trans (p.gamma_lt_quarter H.2.2.2)).le
  · intro a ha b hb hab
    rw [ho,Function.comp_apply,Function.comp_apply]
    exact (WeakPower.monotone_profile hw hp hz).monotoneOn (high ha).1 (high hb).1 (he.monotoneOn ha hb hab)
  · intro ν u v x a b c hν h₀ huv hvx hx ha hab hbc hc he₁ he₂ hn' hm
    have ha' : a ∈ Ioc 0 (o.U 0) := ⟨ha,(hab.trans hbc).le.trans hc⟩
    have hb' : b ∈ Ioc 0 (o.U 0) := ⟨ha.trans hab,hbc.le.trans hc⟩
    have hc' : c ∈ Ioc 0 (o.U 0) := ⟨(ha.trans hab).trans hbc,hc⟩
    have hu' : u ∈ Ioc 0 (i.U 0) := ⟨h₀,(huv.trans hvx).le.trans hx⟩
    have hv' : v ∈ Ioc 0 (i.U 0) := ⟨h₀.trans huv,hvx.le.trans hx⟩
    have hx' : x ∈ Ioc 0 (i.U 0) := ⟨(h₀.trans huv).trans hvx,hx⟩
    simp only [ho,hi,Function.comp_apply] at hn' hm ⊢
    refine WeakPower.line_profile hw hp hz hν (hl.1.trans_le (low hx').1) (hd hv' hx' hvx)
      (hd hu' hv' huv) (low hu').2.1 (high ha').1 (he ha' hb' hab) (he hb' hc' hbc) ?_ ?_ hn' hm
    · rwa [(low hv').2.2.1,(low hu').2.2.1,(high hb').2.2.1,(high ha').2.2.1]
    · rwa [(low hx').2.2.1,(low hv').2.2.1,(high hc').2.2.1,(high hb').2.2.1]

variable {M N τ μ : ℝ → ℝ} {E l n : ℝ}
  (o : (upper p).Data M τ E n) (i : (lower p).Data N μ E l) (hl : 0 < (lower p).y i.v.h)

include hl in
theorem gap_profile (he : μ E = τ E) :
    ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] (μ E), o.v.input t+c ≤ i.v.input t := by
  have H := hp.reg
  have hq : p.q ≠ -1 := by linarith [hp.range.1]
  let c := p.γ-slope p ((upper p).y o.v.h)
  refine ⟨c,sub_pos.mpr (WeakPower.exterior_profile hw hp hz (high_top o)),?_⟩
  have ht := (z_deriv H.1).continuousAt.tendsto.comp (row_lim i rfl)
  have hw' : w.b < z p.A := hw.low
  filter_upwards [Ioo_mem_nhdsLT i.v.duration_pos,ht.eventually (eventually_gt_nhds hw')] with t ht' hv
  have ht₁ := o.v.X_interior (show t ∈ Ioo 0 (τ E) from ⟨ht'.1,ht'.2.trans_eq he⟩)
  have ht₂ := i.v.X_interior ht'
  have h₁ := high_row o (Ioo_subset_Ioc_self ht₁)
  obtain ⟨h₂,h₃⟩ := low_row i hl (Ioo_subset_Ioc_self ht₂)
  change w.b < z ((lower p).y (i.v.X t)) at hv
  have hi := WeakPower.interior_profile hw hp hz h₂ h₃ hv.le
  have ho := WeakPower.monotone_profile hw hp hz h₁ (high_top o)
    (show (upper p).y (o.v.X t) < (upper p).y o.v.h by
      change p.A+1*(o.v.X t) < p.A+1*o.v.h; linarith [ht₁.2])
  rw [Response.Traversal.input,Response.Traversal.input,
    (outer o H hq).input_eq ht₁,(inner i H hq hl).input_eq ht₂]
  simp only [outer,inner,Function.comp_apply,right_inv p H h₁.le,left_inv p H h₂ h₃.le]
  unfold c
  linarith only [hi,ho]

include hl in
theorem strict_profile (he : μ E = τ E) (hm : N E = M E) : i.curve.T (μ E) < o.curve.T (μ E) := by
  have H := hp.reg
  have hq : p.q ≠ -1 := by linarith [hp.range.1]
  let e := o.wave (outer o H hq) he
  let j := i.wave (inner i H hq hl) rfl
  have heU : e.U 0 = height p ((upper p).y o.v.h) := by
    change height p ((upper p).y (o.v.X 0)) = _
    rw [o.v.Xstop]
  have hjU : j.U 0 = height p ((lower p).y i.v.h) := by
    change height p ((lower p).y (i.v.X 0)) = _
    rw [i.v.Xstop]
  have hlines := wave_lines_profile hp hw hz ⟨hl,low_top i⟩ (high_top o) e j rfl rfl heU hjU
  have hez : j.z (μ E) = e.z (μ E) := by
    change i.v.z (μ E) = o.v.z (μ E)
    rw [i.v.data.1,he,o.v.data.1,hm]
  have hr := i.v.duration_pos
  have hσ : Tendsto e.σ (𝓝[<] (μ E)) (𝓝 (sigma p E (M E))) := by
    change Tendsto o.v.σ _ _
    rw [he]
    refine sigma_lim o H rfl rfl hq hz ?_
    intro x hx
    have ht := high_row o (Ioo_subset_Ioc_self hx)
    exact ⟨H.1.trans ht,ht.ne'⟩
  have hσ' : Tendsto j.σ (𝓝[<] (μ E)) (𝓝 (sigma p E (M E))) := by
    change Tendsto i.v.σ _ _
    rw [←hm]
    refine sigma_lim i H rfl rfl hq hz ?_
    intro x hx
    obtain ⟨ha,hb⟩ := low_row i hl (Ioo_subset_Ioc_self hx)
    exact ⟨ha,hb.ne⟩
  obtain ⟨c,hc,hg⟩ := gap_profile hp hw hz o i hl he
  have ht := e.toCurve.z_before j.toCurve hr hez hc hσ hσ' hg
  let a := o.curve.take he.le
  have hza (t : ℝ) (ht' : t ∈ Ioo 0 (μ E)) : a.z t < i.curve.z t :=
    hlines.all hez.le ht ht'
  have hlow : a.low := by
    intro t ht'
    change e.input t ≤ _
    rw [e.value t ht']
    exact hlines.quarter _ (Ioo_subset_Ioc_self (e.Umem ht'))
  have hb := Response.Order.Varying.low.barrier a hlow
  have hh := Response.Order.Varying.Barrier.compare a i.curve hb (right_mem_Ioc.mpr hr)
    (fun t h => (hza t h).le)
  obtain ⟨t,h₀,h₁⟩ := exists_between hr
  exact hh.2 ⟨t,⟨h₀,h₁⟩,hza t ⟨h₀,h₁⟩⟩

end

variable {p : Params} {w : Shape p} (hp : LimitBounds p) (hw : CubicWeak w) (hz : p.α = 0)

include hp hw hz

theorem wave_lines {r l n : ℝ} (hl : l ∈ Ioo 0 p.A) (hn : p.A < n)
    (o i : Response.Order.Wave r)
    (ho : o.S = slope p ∘ right p) (hi : i.S = slope p ∘ left p)
    (h₁ : o.U 0 = height p n) (h₂ : i.U 0 = height p l) : o.Lines i :=
  wave_lines_profile (WeakPower.profile hp) hw hz hl hn o i ho hi h₁ h₂

variable {M N τ μ : ℝ → ℝ} {E l n : ℝ}
  (o : (upper p).Data M τ E n) (i : (lower p).Data N μ E l) (hl : 0 < (lower p).y i.v.h)

include hl in
theorem gap (he : μ E = τ E) :
    ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] (μ E), o.v.input t+c ≤ i.v.input t :=
  gap_profile (WeakPower.profile hp) hw hz o i hl he

include hl in
theorem strict (he : μ E = τ E) (hm : N E = M E) : i.curve.T (μ E) < o.curve.T (μ E) :=
  strict_profile (WeakPower.profile hp) hw hz o i hl he hm

end
end FourCycles.Saddle.Measure
