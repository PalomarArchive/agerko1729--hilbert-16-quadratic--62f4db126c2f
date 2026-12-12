module

public import FourCycles.RadialCompact

@[expose] public section

/-!
# Continuation through radial expansion

The monotonicity of the displacement in the expansion parameter
moves a nonattracting return to the left. The compact band bounds
this motion up to a terminal parameter.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {a : Plane} {t x : ℝ}

private theorem gap_derivs {P : ℝ → ℝ} (h : AnalyticAt ℝ P x) :
    deriv (P-id) x = deriv P x - 1 ∧ deriv (deriv (P-id)) x = iteratedDeriv 2 P x := by
  have he : deriv (P-id) =ᶠ[𝓝 x] fun y => deriv P y - 1 := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.sub (hasDerivAt_id _)).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.deriv_eq,(h.deriv.differentiableAt.hasDerivAt.sub_const 1).deriv,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one]

theorem expansion_deriv (he : p.field.eval a = 0) (h : Confinement.HasRay (p.expand a t) a x) :
    fderiv ℝ (p.expandGap a) (t,x) (0,1) = deriv (rayReturn (p.expand a t) a) x - 1 := by
  have hd := (expansion_regular_ray he h).1.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  exact hd.deriv.symm.trans (gap_derivs (h.regular ((p.expand_stationary a t).mpr he)).1).1

private theorem left_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
    (hd : 0 ≤ deriv f x) (hdd : deriv f x = 0 → deriv (deriv f) x < 0) :
    ∀ᶠ s in 𝓝[<] x, f s < 0 := by
  have h : ∀ᶠ y in 𝓝 x, y < x → 0 < deriv f y := by
    rcases hd.eq_or_lt with hn | hn
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hdd hn.symm) hn.symm]
        with y hy hxy
      exact sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr hxy)))
    filter_upwards [hf.deriv.continuousAt.eventually_mem (Ioi_mem_nhds hn)] with y hy _
    exact hy
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with s hs
  have sub : Icc s x ⊆ Ioo l r := fun _ hy => ⟨hs.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
  have mono : StrictMonoOn f (Icc s x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (hr (sub hy)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun y hy => (hr (sub (Ioo_subset_Icc_self hy))).1 hy.2
  exact (mono (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2).trans_eq hz

private theorem find_upcross {P : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (ha : ∀ r ∈ Icc u v, AnalyticAt ℝ P r) (hu : P u ≤ u) (hv : v ≤ P v) :
    ∃ r ∈ Icc u v, P r = r ∧ 1 ≤ deriv P r := by
  by_contra! h
  have hd (y : ℝ) (hy : y ∈ Icc u v) := (hasDerivAt_id y).sub (ha y hy).differentiableAt.hasDerivAt
  have hz (y : ℝ) (hy : y ∈ Icc u v) (he : y-P y = 0) : 0 < deriv (id-P) y := by
    rw [(hd y hy).deriv]
    exact sub_pos.mpr (h y hy (sub_eq_zero.mp he).symm)
  have hh := Excursion.upcross huv (fun y hy => (hd y hy).differentiableAt) hz (sub_nonneg.mpr hu)
  exact hv.not_gt (sub_pos.mp hh)

/-- The terminal parameter admits only attracting orbits. At all
earlier parameters neutral returns have strictly negative curvature. -/
def expandCriterion (p : DoubleParams) (a : Plane) (b : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, ∀ x > 0, (p.expand a t).FirstHit (markRay a) (launch a x) (launch a x) →
    1 ≤ deriv (rayReturn (p.expand a t) a) x → t < b ∧
      (deriv (rayReturn (p.expand a t) a) x = 1 → iteratedDeriv 2 (rayReturn (p.expand a t) a) x < 0)

namespace Band
variable (B : Band p a) {b : ℝ}

private theorem expansion_moves_left (hc : p.expandCriterion a b) (ht : t ∈ Icc 0 b) (hx : x ∈ Ioc B.l.r B.h.r)
    (hh : (p.expand a t).FirstHit (markRay a) (launch a x) (launch a x))
    (hd : 1 ≤ deriv (rayReturn (p.expand a t) a) x) :
    ∃ v ∈ Ioo t b, ∃ y ∈ Ioo B.l.r x, (v,y) ∈ B.expandedReturns v b := by
  let P := fun s => rayReturn (p.expand a s) a
  have he (s : ℝ) := (p.expand_stationary a s).mpr B.stationary
  have hp := B.l.pos.trans hx.1
  have hf : P t x = x := rayReturn_eq hp hh
  have hzero : p.expandGap a (t,x) = 0 := sub_eq_zero.mpr hf
  have h := expansion_ray_of_hit B.stationary B.positive hp hh
  obtain ⟨hb,h₂⟩ := hc t ht x hp hh hd
  have ha : AnalyticAt ℝ (P t) x := (h.regular (he t)).1
  have hs := gap_derivs ha
  have hneg : ∀ᶠ y in 𝓝[<] x, p.expandGap a (t,y) < 0 := by
    apply left_negative (f := P t-id) (ha.sub analyticAt_id) hzero
    · rw [hs.1]; exact sub_nonneg.mpr hd
    rw [hs.1,hs.2,sub_eq_zero]
    exact h₂
  have hw := (expansion_regular_ray B.stationary h).2
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨l,r,hxr,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hi : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo (max B.l.r l) x := Ioo_mem_nhdsLT (max_lt hx.1 hxr.1)
  obtain ⟨q,hq,hqx⟩ := (hi.and hneg).exists
  have reg (s : ℝ) (hs : s ∈ U) (y : ℝ) (hy : y ∈ Icc q x) :
      Confinement.HasRay (p.expand a s) a y :=
    hUV (a := (s,y)) ⟨hs,hr ⟨((le_max_right _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans_lt hxr.2⟩⟩
  have cq : ContinuousAt (fun s => p.expandGap a (s,q)) t :=
    (expansion_regular_ray B.stationary (reg t (mem_of_mem_nhds hU) q ⟨le_rfl,hq.2.le⟩)).1.continuousAt.comp
      (f := fun s => (s,q)) (continuousAt_id.prodMk continuousAt_const)
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_pos (expansion_increases B.stationary B.positive hp hh) hzero
  have ex : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t b ∧ s ∈ U ∧ P s q < q ∧ x < P s x := by
    filter_upwards [Ioo_mem_nhdsGT hb,nhdsWithin_le_nhds hU,
      (cq.eventually_mem (Iio_mem_nhds hqx)).filter_mono nhdsWithin_le_nhds,
      pos.filter_mono nhdsWithin_le_nhds] with s hs hu h₁ h₂
    rw [sign_pos (sub_pos.mpr hs.1),sign_eq_one_iff] at h₂
    exact ⟨hs,hu,sub_neg.mp h₁,sub_pos.mp h₂⟩
  obtain ⟨v,hv,hu,hl,hh⟩ := ex.exists
  obtain ⟨y,hy,heq,hder⟩ := find_upcross hq.2 (fun y hy => ((reg v hu y hy).regular (he v)).1) hl.le hh.le
  have hr := reg v hu y hy
  have hy' : y ∈ Ioo B.l.r x :=
    ⟨((le_max_left _ _).trans_lt hq.1).trans_le hy.1,hy.2.lt_of_ne (fun e => hh.ne' (e ▸ heq))⟩
  refine ⟨v,hv,y,hy',⟨⟨le_rfl,hv.2.le⟩,hy'.1.le,hy.2.trans hx.2⟩,?_,?_⟩
  · have hf := hr.hit
    rwa [heq] at hf
  rw [expansion_deriv B.stationary hr]
  exact sub_nonneg.mpr hder

/-- Maximal-parameter argument. No continuously chosen branch of
cycles and no finiteness of the nest are assumed. -/
theorem no_middle_expansion (hb : 0 ≤ b) (hc : p.expandCriterion a b)
    (hx : x ∈ Ioo B.l.r B.h.r) (hfix : rayReturn p.field a x = x) : False := by
  let M := B.outer
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have reg (y : ℝ) (hy : y ∈ Icc x B.h.r) := hr y ⟨(B.l.pos.trans hx.1).trans_le hy.1,hy.2⟩
  obtain ⟨y,hy,hf,hd⟩ := find_upcross hx.2 (fun u hu => ((reg u hu).regular he).1) hfix.le hh.ge
  have hhit := (reg y hy).hit
  rw [hf] at hhit
  have hzero : (p.expand a 0) = p.field := by rw [expand_zero]
  obtain ⟨v,hv,r,_,hmem⟩ := B.expansion_moves_left hc ⟨le_rfl,hb⟩ ⟨hx.1.trans_le hy.1,hy.2⟩
    (hzero.symm ▸ hhit) (hzero.symm ▸ hd)
  obtain ⟨⟨t,s⟩,⟨⟨ht,hs⟩,hh,hd'⟩,hmax⟩ :=
    (B.compact_expanded_returns (v := b) hv.1).exists_isMaxOn ⟨(v,r),hmem⟩ continuous_fst.continuousOn
  have hp : 0 < t := hv.1.trans_le ht.1
  have hs' := B.l.pos.trans_le hs.1
  have hreg := expansion_ray_of_hit he B.positive hs' hh
  rw [expansion_deriv he hreg] at hd'
  obtain ⟨L,h₀,hm,_⟩ := expand_hit ((p.expand_stationary a t).mpr he) B.positive hs' hh
  have hi := (B.expand_trapped hp hs L hm h₀).1
  obtain ⟨u,hu,z,_,⟨hr',hret⟩⟩ := B.expansion_moves_left hc ⟨hp.le,ht.2⟩ ⟨hi.1,hs.2⟩ hh (sub_nonneg.mp hd')
  exact hu.1.not_ge (hmax (a := (u,z)) ⟨⟨⟨ht.1.trans hu.1.le,hu.2.le⟩,hr'.2⟩,hret⟩)

end Band

theorem expansion_two {b : ℝ} (ha : 0 < a.2) (hb : 0 ≤ b) (hc : p.expandCriterion a b) :
    (p.field.nest a).encard ≤ 2 := by
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp
  by_contra! hn
  obtain ⟨Γ,hinj,hmem⟩ := Retention.enumerate (n := 3) (S := p.field.nest a) (by norm_num at hn ⊢; exact hn)
  have he := (hmem 0).2.1
  have hloop (i : Fin 3) : ∃ L : Loop p.field, range L.z = Γ i := by
    obtain ⟨z,hz,hm,⟨T,hT,hp⟩,e⟩ := (hmem i).1.1
    exact ⟨⟨z,hz,hm,T,hT,hp⟩,e⟩
  choose L hL using hloop
  have hs (i : Fin 3) : Surrounds (range (L i).z) a := by rw [hL]; exact (hmem i).2.2
  let r (i : Fin 3) := Classical.choice (NestAnnulus.radius (L i) p.chart.hor_T he (hs i))
  have hz (i : Fin 3) : launch a (r i).r ∈ Γ i := (hL i) ▸ (r i).hit
  have hd {i j : Fin 3} (hne : i ≠ j) : (r i).r ≠ (r j).r := by
    intro e
    exact hne (hinj ((hmem i).1.1.eq_of_mem (hmem j).1.1 (hz i) (e.symm ▸ hz j)))
  have bad {i j k : Fin 3} (hij : (r i).r < (r j).r) (hjk : (r j).r < (r k).r) : False := by
    let B : Band p a := ⟨L i,L k,hs i,hs k,r i,r k,hij.trans hjk,he,ha⟩
    exact B.no_middle_expansion hb hc ⟨hij,hjk⟩
      (Confinement.periodic_fixed (hmem j).1.1 (hmem j).2.2 he p.chart.hor_T (r j).pos (hz j))
  rcases lt_or_gt_of_ne (hd (by decide : (0:Fin 3) ≠ 1)) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hd (by decide : (1:Fin 3) ≠ 2)) with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne (hd (by decide : (0:Fin 3) ≠ 2)) with h₃ | h₃ <;>
    first | exact bad h₁ h₂ | exact bad h₂ h₁ | exact bad h₁ h₃ | exact bad h₃ h₁ |
      exact bad h₂ h₃ | exact bad h₃ h₂

end FourCycles.DoubleParams
