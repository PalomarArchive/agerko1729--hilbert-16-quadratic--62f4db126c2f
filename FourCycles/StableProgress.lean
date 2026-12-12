module

public import FourCycles.StableSection
public import FourCycles.StableVariation

@[expose] public section

/-! # Local persistence of a match with the chosen multiplier sign -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Confinement
variable {p : Params} {g : Drive} {t x : ℝ}

private theorem gap_derivs {P : ℝ → ℝ} (h : AnalyticAt ℝ P x) :
    deriv (P-id) x = deriv P x - 1 ∧ deriv (deriv (P-id)) x = iteratedDeriv 2 P x := by
  have he : deriv (P-id) =ᶠ[𝓝 x] fun y => deriv P y - 1 := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.sub (hasDerivAt_id _)).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.deriv_eq,(h.deriv.differentiableAt.hasDerivAt.sub_const 1).deriv,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one]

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


private theorem right_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
    (hd : deriv f x ≤ 0) (hdd : deriv f x = 0 → deriv (deriv f) x < 0) :
    ∀ᶠ s in 𝓝[>] x, f s < 0 := by
  have h : ∀ᶠ y in 𝓝 x, x < y → deriv f y < 0 := by
    rcases hd.eq_or_lt with hn | hn
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hdd hn) hn]
        with y hy hxy
      exact sign_eq_neg_one_iff.mp (hy.trans (sign_neg (sub_neg.mpr hxy)))
    filter_upwards [hf.deriv.continuousAt.eventually_mem (Iio_mem_nhds hn)] with y hy _
    exact hy
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hx.2] with s hs
  have sub : Icc x s ⊆ Ioo l r := fun _ hy => ⟨hx.1.trans_le hy.1,hy.2.trans_lt hs.2⟩
  have mono : StrictAntiOn f (Icc x s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy => (hr (sub hy)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun y hy => (hr (sub (Ioo_subset_Icc_self hy))).1 hy.1
  exact (mono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1).trans_eq hz


private theorem pos_right {f : ℝ → ℝ} (hz : f x = 0) (hd : 0 < deriv f x) :
    ∀ᶠ s in 𝓝[>] x, 0 < f s := by
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
  filter_upwards [pos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hi hs
  exact sign_eq_one_iff.mp (hi.trans (sign_pos (sub_pos.mpr hs)))

private theorem pos_left {f : ℝ → ℝ} (hz : f x = 0) (hd : deriv f x < 0) :
    ∀ᶠ s in 𝓝[<] x, 0 < f s := by
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_neg hd hz
  filter_upwards [pos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hi hs
  exact sign_eq_one_iff.mp (hi.trans (sign_pos (sub_pos.mpr hs)))

private theorem brackets {D : ℝ → ℝ → ℝ} {up : Bool} {l r : ℝ} (hx : x ∈ Ioo l r)
    (ha : AnalyticAt ℝ (D t) x) (hz : D t x = 0) (hd : Good up (D t) x)
    (hc : ∀ q ∈ Ioo l r, ContinuousAt (fun u => D u q) t)
    (hn : deriv (D t) x = 0 → deriv (deriv (D t)) x < 0 ∧ 0 < deriv (fun u => D u x) t) :
    ∃ u v, l < u ∧ u < v ∧ v < r ∧
      ∀ᶠ s in 𝓝[>] t, if up then D s u ≤ 0 ∧ 0 ≤ D s v else 0 ≤ D s u ∧ D s v ≤ 0 := by
  have hL : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo l x := Ioo_mem_nhdsLT hx.1
  have hR : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x r := Ioo_mem_nhdsGT hx.2
  have neg {u} (hu : u ∈ Ioo l r) (he : D t u < 0) : ∀ᶠ s in 𝓝[>] t, D s u ≤ 0 :=
    (((hc u hu).eventually_mem (Iio_mem_nhds he)).filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  have pos {u} (hu : u ∈ Ioo l r) (he : 0 < D t u) : ∀ᶠ s in 𝓝[>] t, 0 ≤ D s u :=
    (((hc u hu).eventually_mem (Ioi_mem_nhds he)).filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  have above (he : deriv (D t) x = 0) : ∀ᶠ s in 𝓝[>] t, 0 ≤ D s x :=
    (pos_right (f := fun u => D u x) hz (hn he).2).mono (fun _ h => h.le)
  cases up
  · change deriv (D t) x ≤ 0 at hd
    obtain ⟨v,hv,hneg⟩ := (hR.and (right_negative ha hz hd (fun e => (hn e).1))).exists
    have hv' := neg ⟨hx.1.trans hv.1,hv.2⟩ hneg
    rcases hd.eq_or_lt with h|h
    · exact ⟨x,v,hx.1,hv.1,hv.2,(above h).and hv'⟩
    obtain ⟨u,hu,hpos⟩ := (hL.and (pos_left hz h)).exists
    exact ⟨u,v,hu.1,hu.2.trans hv.1,hv.2,(pos ⟨hu.1,hu.2.trans hx.2⟩ hpos).and hv'⟩
  change 0 ≤ deriv (D t) x at hd
  obtain ⟨u,hu,hneg⟩ := (hL.and (left_negative ha hz hd (fun e => (hn e).1))).exists
  have hu' := neg ⟨hu.1,hu.2.trans hx.2⟩ hneg
  rcases hd.eq_or_lt with h|h
  · exact ⟨u,x,hu.1,hu.2,hx.2,hu'.and (above h.symm)⟩
  obtain ⟨v,hv,hpos⟩ := (hR.and (pos_right hz h)).exists
  exact ⟨u,v,hu.1,hu.2.trans hv.1,hv.2,hu'.and (pos ⟨hx.1.trans hv.1,hv.2⟩ hpos)⟩

def Neutral (p : Params) := ∀ m r, Cross p m r → deriv (rayReturn p.field m) r = 1 →
  iteratedDeriv 2 (rayReturn p.field m) r < 0

namespace Path
variable (w : Path p g) {a : ℝ → Plane} {up : Bool} {u v : ℝ}

include w in
theorem neutral (hs : tilt p ∨ 1+4*p.k*p.C ≤ 0) (ht : t ∈ Ico 0 1) : Neutral (g.shift p t) := by
  obtain ⟨b,hb,hd⟩ := w.profile ht
  intro m r z hn
  obtain ⟨d⟩ := Saddle.ray_data _ (w.range t) z.zero z.pos z.ray.pos z.hit
  exact opposite_curvature hb hd (w.retains hs t) d z.zero z.pos hn

theorem moves (hn : Neutral (g.shift p t)) (hu : 0 < u) (z : Cross (g.shift p t) (a t) x)
    (hs : z.speed (w.range t) ∈ Ioo u v) (hd : Good up (delta (g.shift p t).field (a t)) x)
    (ha : AnalyticAt ℝ a t) (he : ∀ᶠ s in 𝓝 t, (g.shift p s).field.eval (a s) = 0) :
    ∀ᶠ s in 𝓝[>] t, Between (g.shift p s) (w.range s) up u v := by
  let D := fun s x => g.gap p a (s,x)
  obtain ⟨hc,hf⟩ := g.regular p ha z
  have hspeed := w.speeds_near ha.continuousAt z hu hs
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hc.eventually_analyticAt.and (hf.and hspeed))
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have reg (s) (hs : s ∈ U) (y : ℝ) (hy : y ∈ Ioo l r) :=
    hUV (a := (s,y)) ⟨hs,hr hy⟩
  have smooth (s) (hs : s ∈ U) (y : ℝ) (hy : y ∈ Ioo l r) : AnalyticAt ℝ (D s) y :=
    (reg s hs y hy).1.comp (f := fun u => (s,u)) (analyticAt_const.prod analyticAt_id)
  have contin (y : ℝ) (hy : y ∈ Ioo l r) : ContinuousAt (fun s => D s y) t :=
    (reg t (mem_of_mem_nhds hU) y hy).1.continuousAt.comp (f := fun u => (u,y))
      (continuousAt_id.prodMk continuousAt_const)
  have neutral (h : deriv (D t) x = 0) : deriv (deriv (D t)) x < 0 ∧ 0 < deriv (fun u => D u x) t := by
    obtain ⟨h₁,h₂⟩ := gap_derivs (z.ray.regular z.zero).1
    have h' := sub_eq_zero.mp (h₁.symm.trans h)
    exact ⟨h₂.trans_lt (hn (a t) x z h'),Drive.increases ha ⟨w.H.1,w.q⟩ w.S z h'⟩
  obtain ⟨j,k,hj,hjk,hk,hb⟩ := brackets hx (smooth t (mem_of_mem_nhds hU) x hx)
    (sub_eq_zero.mpr z.fix) hd contin neutral
  have hy := ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds z.pos)
  filter_upwards [hb,nhdsWithin_le_nhds hU,he.filter_mono nhdsWithin_le_nhds,
    hy.filter_mono nhdsWithin_le_nhds] with s hb hs he hy
  have sub : Icc j k ⊆ Ioo l r := fun _ h => ⟨hj.trans_le h.1,h.2.trans_lt hk⟩
  obtain ⟨y,hi,h₁,h₂⟩ := find_cross up hjk (fun y h => smooth s hs y (sub h)) hb
  obtain ⟨hv,hvel⟩ := (reg s hs y (sub hi)).2
  let c : Cross (g.shift p s) (a s) y := ⟨he,hy,hv,sub_eq_zero.mp h₁⟩
  exact ⟨a s,y,c,h₂,hvel c⟩

theorem advances {b : Positive.Profile} (h : Positive.Represents p b) (d : Saddle.Flights p)
    (H : Conditions p) (ht : t ∈ Ico 0 1) (hn : Neutral (g.shift p t)) (hu : 0 < u)
    (hb : Between (g.shift p t) (w.range t) up u v) :
    ∃ s ∈ Ioo t 1, Between (g.shift p s) (w.range s) up u v := by
  obtain ⟨m,x,z,hd,hs⟩ := hb
  have hdet := (w.mark_bounds h d H (Ico_subset_Icc_self ht) z.pos.le z.zero).2.1
  obtain ⟨a,rfl,ha,he⟩ := g.analytic_mark p w.H z.pos z.zero hdet
  have hr : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t 1 := Ioo_mem_nhdsGT ht.2
  exact (hr.and (w.moves hn hu z hs hd ha he)).exists

end Path
end FourCycles.One.Stable
end
