module

public import FourCycles.DoubleWeak

@[expose] public section

/-! # Restricted width comparison at the lower damping root -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

namespace Graph
variable {p : DoubleParams} {m x : ℝ} {g : Graph p m}

theorem Low.restricted_of_initial (h : g.Low x) (hp : p.regular) (hm : 1 ≤ m)
    (hinit : ∀ (e : g.Leg 1 1 g.l 1) (i : g.Leg 1 1 1 x),
      ∀ᶠ t in 𝓝[>] 0, g.W (e.u t) < g.W (i.u t))
    (test : ∀ z ∈ Ioo g.l 1, ∀ u ∈ Ioo 1 x, p.F z ≤ p.F u → p.D z ≤ p.D u →
      p.slope z < p.slope u ∧ ∀ t ∈ Ico u x, 0 < p.slope t) : g.τ x < g.τ g.l := by
  obtain ⟨⟨e⟩,⟨i⟩⟩ := h.legs
  let a := -(1 : ℝ) * g.I 1
  have ha : 0 < a := by
    simpa only [a,neg_one_mul,neg_pos] using g.I_low hp.1 ⟨h.start,h.stop.trans_le h.top⟩
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  let v := e.segment hp hs
  let w := i.segment hp hs
  have h₁ := e.initial ⟨h.start.le,le_rfl⟩
  have h₂ := i.initial ⟨le_rfl,h.stop.le⟩
  have h₃ := e.terminal ⟨le_rfl,h.start.le⟩ g.Il
  have h₄ := i.terminal ⟨h.stop.le,le_rfl⟩ h.balance
  have hQ (t : ℝ) (ht : t ∈ Ioo 0 a) : 0 < v.Q t := by
    have hz := e.inv.interior ht
    change 0 < (1 : ℝ) * p.D (e.u t)
    rw [one_mul]
    exact mul_pos (p.S_pos (g.lp.trans hz.1))
      (div_pos (g.below _ ⟨hz.1.le,hz.2.trans_le hm⟩) (p.A_low hp.1 hz.2))
  have hi : ∀ᶠ t in 𝓝[>] 0, v.W t < w.W t := hinit e i
  have hm' : StrictMonoOn i.u (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) i.inv.cont
    rw [interior_Icc]
    intro t ht
    change 0 < deriv i.u t
    rw [(i.ud hs ht).deriv]
    have hu := i.inv.interior ht
    exact div_pos_of_neg_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (p.Fd_neg (g.lp.trans (i.interior ht).1)
        (p.A_middle ⟨hu.1,hu.2.trans_le h.cap⟩)) (g.Wp (i.interior ht)))
  have H : ∀ t ∈ Ioo 0 a, v.W t < w.W t := by
    refine v.restricted w ha hQ ?_ hi ?_ ?_
    · simp only [v,w,Leg.segment,h₁,h₂]
    · change g.W (e.u _) ≤ g.W (i.u _)
      rw [h₃,h₄,g.Wl]
      exact g.W_nonneg ⟨(h.start.trans h.stop).le,h.top⟩
    intro s hs' t ht hα hq
    change (1 : ℝ) * (p.F 1 - p.F (i.u s)) ≤ 1 * (p.F 1 - p.F (e.u t)) at hα
    change (1 : ℝ) * p.D (e.u t) ≤ 1 * p.D (i.u s) at hq
    obtain ⟨hd,hs''⟩ := test (e.u t) (e.inv.interior ht) (i.u s) (i.inv.interior hs')
      (by linarith only [hα]) (by linarith only [hq])
    refine ⟨hs'' _ ⟨le_rfl,(i.inv.interior hs').2⟩,hd,?_⟩
    have hit : Ico s a ⊆ Ioo 0 a := fun z hz => ⟨hs'.1.trans_le hz.1,hz.2⟩
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun z hz => (w.Qd z (hit hz)).continuousAt.continuousWithinAt)
    intro z hz
    have hz' := interior_subset hz
    have hu := hit hz'
    rw [(w.Qd z hu).deriv]
    exact div_pos (hs'' _ ⟨hm'.monotoneOn (Ioo_subset_Icc_self hs')
      (Ioo_subset_Icc_self hu) hz'.1,(i.inv.interior hu).2⟩) (w.Wp z hu)
  have hd := v.duration_lt w ha H
  simp only [v,w,Width.Segment.duration,Leg.segment,h₁,h₂,h₃,h₄] at hd
  linarith only [hd]

theorem Low.restricted (h : g.Low x) (hp : p.regular) (hm : 1 < m)
    (test : ∀ z ∈ Ioo g.l 1, ∀ u ∈ Ioo 1 x, p.F z ≤ p.F u → p.D z ≤ p.D u →
      p.slope z < p.slope u ∧ ∀ t ∈ Ico u x, 0 < p.slope t) : g.τ x < g.τ g.l := by
  apply h.restricted_of_initial hp hm.le _ test
  intro e i
  let a := -(1 : ℝ) * g.I 1
  have ha : 0 < a := by
    simpa only [a,neg_one_mul,neg_pos] using g.I_low hp.1 ⟨h.start,h.stop.trans_le h.top⟩
  have h₂ := i.initial ⟨le_rfl,h.stop.le⟩
  have hc : ContinuousWithinAt i.u (Icc 0 a) 0 := i.inv.cont _ ⟨le_rfl,ha.le⟩
  have hh : Icc 0 a ∈ 𝓝[>] 0 := Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Ioo_subset_Icc_self
  have hl := hc.tendsto.mono_left (nhdsWithin_le_of_mem hh)
  rw [h₂] at hl
  filter_upwards [Ioo_mem_nhdsGT ha,hl.eventually (eventually_lt_nhds hm)] with t ht ht'
  have he := (e.inv.interior ht).2.trans (i.inv.interior ht).1
  exact g.W_incr ⟨(e.interior ht).1.le,(he.trans ht').le⟩ ⟨(i.interior ht).1.le,ht'.le⟩ he

end Graph

variable (p : DoubleParams)

private def lowSmooth (y : ℝ) := p.T p.K p.V y-p.γ*p.F y

private theorem lowSmooth_eq (hp : p.regular) (hu : p.U = 0)
    {y : ℝ} (hy : 0 < y) (hn : y ≠ 1) (hy' : y < p.K) : p.D y = p.lowSmooth y := by
  rw [p.D_eq hp hy.ne' hn hy'.ne,hu,zero_div,lowSmooth,T]
  ring

private theorem lowSmooth_deriv (hp : p.regular) :
    HasDerivAt p.lowSmooth (p.L+p.V*p.b p.K 1) 1 := by
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have hr : 1-p.K ≠ 0 := (sub_neg.mpr hp.1).ne
  have h := (hasDerivAt_const 1 p.V).div ((hasDerivAt_id' (1:ℝ)).sub_const p.K) hr
  refine (((p.S_deriv zero_lt_one).mul (h.const_sub (p.L/p.k))).sub
    ((p.F_deriv hp zero_lt_one).const_mul p.γ)).congr_deriv ?_
  dsimp [Fd,A,b]
  simp only [S,Real.one_rpow]
  field_simp
  unfold k
  ring

private theorem lowSmooth_sign (hp : p.regular) (hd : p.PL.d < 0) :
    ∀ᶠ t in 𝓝 (1:ℝ), (t < 1 → p.lowSmooth 1 < p.lowSmooth t) ∧
      (1 < t → p.lowSmooth t < p.lowSmooth 1) := by
  let f := fun y => p.lowSmooth 1-p.lowSmooth y
  have h : 0 < deriv f 1 := by
    have he := ((p.lowSmooth_deriv hp).const_sub (p.lowSmooth 1)).deriv
    change deriv f 1 = _ at he
    rw [he,neg_pos]
    have hm := (div_lt_iff₀ (sub_pos.mpr hp.1)).mp hd
    rw [zero_mul] at hm
    exact neg_of_mul_neg_right hm (zero_lt_one.trans hp.1).le
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos h (sub_self _)] with t ht
  constructor
  · intro h'
    rw [sign_neg (sub_neg.mpr h'),sign_eq_neg_one_iff] at ht
    exact sub_neg.mp ht
  · intro h'
    rw [sign_pos (sub_pos.mpr h'),sign_eq_one_iff] at ht
    exact sub_pos.mp ht

theorem Graph.Low.restricted_of_weak {p : DoubleParams} {g : Graph p 1} {x : ℝ} (h : g.Low x)
    (hp : p.regular) (hd : p.PL.d < 0)
    (test : ∀ z ∈ Ioo g.l 1, ∀ u ∈ Ioo 1 x, p.F z ≤ p.F u → p.D z ≤ p.D u →
      p.slope z < p.slope u ∧ ∀ t ∈ Ico u x, 0 < p.slope t) : g.τ x < g.τ g.l := by
  have hu : p.U = 0 := by rw [U,g.R_mark,zero_div]
  apply h.restricted_of_initial hp le_rfl _ test
  intro e i
  let a := -(1 : ℝ) * g.I 1
  have ha : 0 < a := by
    simpa only [a,neg_one_mul,neg_pos] using g.I_low hp.1 ⟨h.start,h.stop.trans_le h.top⟩
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  let v := e.segment hp hs
  let w := i.segment hp hs
  have h₁ := e.initial ⟨h.start.le,le_rfl⟩
  have h₂ := i.initial ⟨le_rfl,h.stop.le⟩
  have he : ContinuousWithinAt e.u (Icc 0 a) 0 := e.inv.cont _ ⟨le_rfl,ha.le⟩
  have hi : ContinuousWithinAt i.u (Icc 0 a) 0 := i.inv.cont _ ⟨le_rfl,ha.le⟩
  have hmem : Icc 0 a ∈ 𝓝[>] 0 := Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Ioo_subset_Icc_self
  have he' := he.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  have hi' := hi.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  rw [h₁] at he'
  rw [h₂] at hi'
  have hc : ContinuousWithinAt (p.lowSmooth ∘ e.u) (Icc 0 a) 0 :=
    (h₁.symm ▸ (p.lowSmooth_deriv hp).continuousAt : ContinuousAt p.lowSmooth (e.u 0)).comp_continuousWithinAt he
  have hzc : ContinuousOn g.Z (Icc g.l g.h) := (g.u.vc.mul g.d.vc).neg
  have hW := g.Wp g.mark
  have hZ := g.Zp g.mark
  apply v.starts w ha hc
    (by simp only [v,w,Leg.segment,Function.comp_apply,h₁,h₂])
    (by simpa only [v,Leg.segment,Function.comp_apply,h₁] using hW)
    (by simpa only [v,Leg.segment,Function.comp_apply,h₁] using hZ)
    (by simpa only [w,Leg.segment,Function.comp_apply,h₂] using hZ)
    ((hzc.comp e.inv.cont e.closed) _ ⟨le_rfl,ha.le⟩)
    ((hzc.comp i.inv.cont i.closed) _ ⟨le_rfl,ha.le⟩)
  filter_upwards [Ioo_mem_nhdsGT ha,he'.eventually (p.lowSmooth_sign hp hd),
    hi'.eventually (p.lowSmooth_sign hp hd)] with t ht ht' ht''
  have hy := e.inv.interior ht
  have hz := i.inv.interior ht
  change 1*p.D (e.u t) = p.lowSmooth (e.u t) ∧ 1*p.D (i.u t) < p.lowSmooth (e.u t)
  rw [one_mul,one_mul,p.lowSmooth_eq hp hu (g.lp.trans hy.1) hy.2.ne (hy.2.trans hp.1),
    p.lowSmooth_eq hp hu (zero_lt_one.trans hz.1) hz.1.ne' (hz.2.trans_le h.cap)]
  exact ⟨rfl,(ht''.2 hz.1).trans (ht'.1 hy.2)⟩

end FourCycles.DoubleParams
