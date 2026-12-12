module

public import FourCycles.BandDeformation
public import FourCycles.ThreeOpen

@[expose] public section

/-!
# Crossing a zero-trace parameter inside a band of periodic orbits

The earlier positive displacement at the inner edge survives.
A negative weak displacement close to zero and a nonattracting
terminal hit then give three distinct regular hits. Strictly negative
curvature lets all three persist as simple zeros after the crossing.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams.Deformation
open Confinement
variable {p : DoubleParams} {a : Plane} (w : Deformation p a) (B : Band p a)
  {b x : ℝ}

theorem beyond (b : ℝ) : Tendsto (fun u : ℝ => b-u) (𝓝[<] 0) (𝓝[>] b) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hc : ContinuousAt (fun u : ℝ => b-u) 0 := continuousAt_const.sub continuousAt_id
  refine ⟨?_,?_⟩
  · simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u < 0 at hu
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right b hu)

def terminalGap (b : ℝ) (v : Plane) := -motionGap w.f a (b-v.1,v.2)

theorem terminalGap_val (b u : ℝ) : atPar (w.terminalGap b) u = -delta (w.f (b-u)) a := rfl

theorem terminalGap_zero (b : ℝ) : atPar (w.terminalGap b) 0 = -delta (w.f b) a := by
  rw [terminalGap_val,sub_zero]

theorem neg_simple {f : ℝ → ℝ} {x : ℝ} (h : SimpleRoot (-f) x) : SimpleRoot f x := by
  simpa [SimpleRoot] using h

def curv (t : ℝ) : Prop := ∀ x > 0, SelfHit (w.f t) a x →
  deriv (rayReturn (w.f t) a) x = 1 → iteratedDeriv 2 (rayReturn (w.f t) a) x < 0

theorem slope2 (he : p.field.eval a = 0) (h : HasRay (w.f b) a x) :
    iteratedDeriv 2 (delta (w.f b) a) x = iteratedDeriv 2 (rayReturn (w.f b) a) x := by
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  exact (Moving.gap_derivs (h.regular (w.mark _ he)).1).2

theorem weak_three (hb : 0 < b) (hc : w.curv b) (hh : w.surviving B 1 b x)
    (hsmall : ∀ᶠ y in 𝓝[>] (0:ℝ), delta (w.f b) a y < 0) :
    ∃ L R, 0 < L ∧ (∀ y ∈ Icc L R, HasRay (w.f b) a y) ∧ Three (-delta (w.f b) a) L R := by
  simp only [surviving,D,one_mul,sub_nonneg] at hh
  obtain ⟨hx,hh,hd,hl⟩ := hh
  let d := delta (w.f b) a
  have hp := B.l.pos.trans hx.1
  have disk := w.disk B.stationary B.positive hp hh
  have hst := w.mark b B.stationary
  have h := disk x ⟨hp,le_rfl⟩
  have h₀ : d x = 0 := sub_eq_zero.mpr (rayReturn_eq hp hh)
  have hy : 0 < d B.l.r := by
    apply lt_of_le_of_ne hl
    intro he
    have hh := (disk _ ⟨B.l.pos,hx.1.le⟩).hit
    have he' : rayReturn (w.f b) a B.l.r = B.l.r := sub_eq_zero.mp he.symm
    rw [he'] at hh
    exact lt_irrefl _ (w.trapped B hb.ne' ⟨le_rfl,hx.1.le.trans hx.2⟩ hh).1
  have hneg : ∀ᶠ y in 𝓝[<] x, d y < 0 := by
    have ha : AnalyticAt ℝ d x := (h.regular hst).1.sub analyticAt_id
    have h₁ : deriv d x = _ := delta_eq h hst
    apply Moving.left_negative ha h₀ (h₁.symm ▸ sub_nonneg.mpr hd)
    rw [h₁]
    intro h'
    rw [show deriv (deriv d) x = iteratedDeriv 2 (rayReturn (w.f b) a) x from
      (Moving.gap_derivs (h.regular hst).1).2]
    exact hc _ hp hh (sub_eq_zero.mp h')
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo B.l.r x from Ioo_mem_nhdsLT hx.1).and hneg).exists
  obtain ⟨L,hL,hL'⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 B.l.r from Ioo_mem_nhdsGT B.l.pos).and hsmall).exists
  have hext : ∀ᶠ y in 𝓝 x, HasRay (w.f b) a y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (w.reg B.stationary h).2
  obtain ⟨l,r,hxr,hR⟩ := mem_nhds_iff_exists_Ioo_subset.mp hext
  obtain ⟨R,hxR,hRr⟩ := exists_between hxr.2
  have hall (y : ℝ) (hy : y ∈ Icc L R) : HasRay (w.f b) a y := by
    rcases le_total y x with he|he
    · exact disk y ⟨hL.1.trans_le hy.1,he⟩
    exact hR ⟨hxr.1.trans_le he,hy.2.trans_lt hRr⟩
  have an (y : ℝ) (hy : y ∈ Icc L R) : AnalyticAt ℝ d y :=
    ((hall y hy).regular hst).1.sub analyticAt_id
  have hsub₁ : Icc L B.l.r ⊆ Icc L R := Icc_subset_Icc_right (hx.1.trans hxR).le
  have hsub₂ : Icc B.l.r u ⊆ Icc L R := Icc_subset_Icc hL.2.le (hu.2.trans hxR).le
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo hL.2.le
    (fun y hy => (an y (hsub₁ hy)).continuousAt.continuousWithinAt) ⟨hL',hy⟩
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Ioo' hu.1.le
    (fun y hy => (an y (hsub₂ hy)).continuousAt.continuousWithinAt) ⟨hu',hy⟩
  have hvz := hv.2.trans hz.1
  have hzx := hz.2.trans hu.2
  exact ⟨L,R,hL.1,hall,.inl ⟨v,z,x,hvz,hzx,⟨⟨hv.1,(hvz.trans hzx).trans hxR⟩,neg_eq_zero.mpr hv'⟩,
    ⟨⟨hv.1.trans hvz,hzx.trans hxR⟩,neg_eq_zero.mpr hz'⟩,
    ⟨⟨hL.2.trans hx.1,hxR⟩,neg_eq_zero.mpr h₀⟩⟩⟩

include B in
theorem opens_three {L R : ℝ} (hc : w.curv b)
    (hreg : ∀ y ∈ Icc L R, HasRay (w.f b) a y) (h₃ : Three (-delta (w.f b) a) L R) :
    ∀ᶠ u in 𝓝[<] (0:ℝ), (∀ y ∈ Icc L R, HasRay (w.f (b-u)) a y) ∧
      SimpleThree (delta (w.f (b-u)) a) L R := by
  let g := w.terminalGap b
  have he := B.stationary
  have hst := w.mark b he
  have eq : atPar g 0 = -delta (w.f b) a := w.terminalGap_zero b
  have reg (x : ℝ) (h : Restoration.Neutral (atPar g 0) L R x) :
      HasRay (w.f b) a x ∧ SelfHit (w.f b) a x ∧ deriv (rayReturn (w.f b) a) x = 1 := by
    rw [eq] at h
    have ht := hreg x (Ioo_subset_Icc_self h.1.1)
    have hh := ht.hit
    have hv : rayReturn (w.f b) a x = x := sub_eq_zero.mp (neg_eq_zero.mp h.1.2)
    rw [hv] at hh
    have hd := h.2
    have hd' : deriv (delta (w.f b) a) x = 0 := by simpa using hd
    rw [delta_eq ht hst,sub_eq_zero] at hd'
    exact ⟨ht,hh,hd'⟩
  have hlarge : ∀ᶠ u in 𝓝[<] (0:ℝ), SimpleThree (atPar g u) L R := by
    rw [←eq] at h₃
    apply h₃.opens
    · intro y hy
      have hr := (w.reg he (hreg y (Ioo_subset_Icc_self hy))).1
      let K (v : Plane) := (b-v.1,v.2)
      have hk : AnalyticAt ℝ K (0,y) := (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd
      have heq : K (0,y) = (b,y) := Prod.ext (sub_zero _) rfl
      rw [←heq] at hr
      exact (hr.comp hk).neg
    · intro y hy
      obtain ⟨h,hh,hd⟩ := reg y hy
      rw [eq,iteratedDeriv_neg,neg_pos,w.slope2 he h]
      exact hc _ h.pos hh hd
    · intro y hy
      obtain ⟨h,hh,_⟩ := reg y hy
      have hh' : SelfHit (w.f (1*b)) a y := by rwa [one_mul]
      filter_upwards [(beyond b).eventually (w.grow B one_ne_zero h.pos hh')] with u hu
      simp only [D,one_mul] at hu
      exact neg_neg_of_pos hu
  have hall : ∀ᶠ t in 𝓝 b, ∀ y ∈ Icc L R, HasRay (w.f t) a y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun y hy => (w.reg he (hreg y hy)).2
  filter_upwards [hlarge,(beyond b).eventually (hall.filter_mono nhdsWithin_le_nhds)] with u hu hv
  change SimpleThree (atPar (w.terminalGap b) u) L R at hu
  rw [terminalGap_val] at hu
  obtain ⟨x,y,z,hx,hxy,hyz,hz,ex,ey,ez⟩ := hu
  exact ⟨hv,x,y,z,hx,hxy,hyz,hz,neg_simple ex,neg_simple ey,neg_simple ez⟩

end FourCycles.DoubleParams.Deformation
