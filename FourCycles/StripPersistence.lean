module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import FourCycles.FlightSlope

@[expose] public section

/-!
# Continuation of separated components on a strip (§4.4)

It suffices to follow two nonpositive values separated by a positive
one. At a limiting parameter maximize the slice between the two
values. If the maximum tends to zero its two derivative conditions
pass to the limit, contradicting the strict curvature test. This
also rules out coalescence at either boundary of the strip.
-/

namespace FourCycles.Strip
open Set Filter
open scoped Topology
noncomputable section

abbrev Profile := ℝ → ℝ → ℝ

def gap (f : Profile) (l r s : ℝ) : Prop :=
  ∃ x y z, l ≤ x ∧ x < y ∧ y < z ∧ z ≤ r ∧ f s x ≤ 0 ∧ 0 < f s y ∧ f s z ≤ 0

structure Regular (f : Profile) (a b l r : ℝ) : Prop where
  cont : ∀ s ∈ Icc a b, ∀ x ∈ Icc l r, ContinuousAt (Function.uncurry f) (s,x)
  slope : ∀ s ∈ Icc a b, ∀ x ∈ Icc l r, f s x = 0 →
    ContinuousAt (fun q : ℝ × ℝ => deriv (f q.1) q.2) (s,x)
  curvature : ∀ s ∈ Icc a b, ∀ x ∈ Icc l r, f s x = 0 → deriv (f s) x = 0 →
    ContinuousAt (fun q : ℝ × ℝ => deriv (deriv (f q.1)) q.2) (s,x) ∧ 0 < deriv (deriv (f s)) x

variable {f : Profile} {a b l r s x y z : ℝ}

theorem Regular.row (h : Regular f a b l r) (hs : s ∈ Icc a b) (hx : x ∈ Icc l r) :
    ContinuousAt (f s) x :=
  (h.cont s hs x hx).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

theorem Regular.col (h : Regular f a b l r) (hs : s ∈ Icc a b) (hx : x ∈ Icc l r) :
    ContinuousAt (fun t => f t x) s :=
  (h.cont s hs x hx).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl

private theorem nonpos_max {u : ℝ → ℝ} (hm : IsLocalMax u x)
    (hc : ContinuousAt u x) : deriv (deriv u) x ≤ 0 := by
  by_contra! hh
  have hi := isLocalMin_of_deriv_deriv_pos hh hm.deriv_eq_zero hc
  have he : u =ᶠ[𝓝 x] fun _ => u x := by
    filter_upwards [hm,hi] with t h₁ h₂
    exact le_antisymm h₁ h₂
  have h := he.deriv.deriv_eq
  simp at h
  exact hh.ne' h

private def marked (f : Profile) (a b l r : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | let (s,x,y,z) := q
       s ∈ Icc a b ∧ l ≤ x ∧ x < y ∧ y < z ∧ z ≤ r ∧
         f s x ≤ 0 ∧ 0 < f s y ∧ f s z ≤ 0 ∧
         deriv (f s) y = 0 ∧ deriv (deriv (f s)) y ≤ 0}

private theorem Regular.mark (h : Regular f a b l r) (hs : s ∈ Icc a b) (hg : gap f l r s) :
    ∃ x y z, (s,x,y,z) ∈ marked f a b l r := by
  obtain ⟨x,y,z,hx,hxy,hyz,hz,fx,fy,fz⟩ := hg
  have hy : y ∈ Icc x z := ⟨hxy.le,hyz.le⟩
  have sub : Icc x z ⊆ Icc l r := Icc_subset_Icc hx hz
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hy⟩
    (fun u hu => (h.row hs (sub hu)).continuousWithinAt)
  have fp := fy.trans_le (hm hy)
  have ht₁ : x < t := ht.1.lt_of_ne (fun he => (fx.trans_lt fp).ne (congrArg (f s) he))
  have ht₂ : t < z := ht.2.lt_of_ne (fun he => (fz.trans_lt fp).ne' (congrArg (f s) he))
  have h₀ := hm.isLocalMax (Icc_mem_nhds ht₁ ht₂)
  exact ⟨x,t,z,hs,hx,ht₁,ht₂,hz,fx,fp,fz,h₀.deriv_eq_zero,nonpos_max h₀ (h.row hs (sub ht))⟩

private theorem marked_compact (f : Profile) (a b l r : ℝ) :
    IsCompact (closure (marked f a b l r)) := by
  let box := Icc a b ×ˢ Icc l r ×ˢ Icc l r ×ˢ Icc l r
  have hc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro ⟨s,x,y,z⟩ ⟨hs,hx,hxy,hyz,hz,_⟩
  exact ⟨hs,⟨hx,(hxy.trans hyz).le.trans hz⟩,⟨hx.trans hxy.le,hyz.le.trans hz⟩,
    ⟨hx.trans (hxy.trans hyz).le,hz⟩⟩

private theorem Regular.limit (h : Regular f a b l r)
    (hu : (s,x,y,z) ∈ closure (marked f a b l r)) : s ∈ Icc a b ∧ gap f l r s := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  have ts := ht.fst_nhds
  have tx := ht.snd_nhds.fst_nhds
  have ty := ht.snd_nhds.snd_nhds.fst_nhds
  have tz := ht.snd_nhds.snd_nhds.snd_nhds
  have hs : s ∈ Icc a b := isClosed_Icc.mem_of_tendsto ts (Eventually.of_forall (fun i => (hv i).1))
  have hx : l ≤ x := ge_of_tendsto' tx fun i => (hv i).2.1
  have hxy : x ≤ y := le_of_tendsto_of_tendsto' tx ty fun i => (hv i).2.2.1.le
  have hyz : y ≤ z := le_of_tendsto_of_tendsto' ty tz fun i => (hv i).2.2.2.1.le
  have hz : z ≤ r := le_of_tendsto' tz fun i => (hv i).2.2.2.2.1
  have hy : y ∈ Icc l r := ⟨hx.trans hxy,hyz.trans hz⟩
  have hsy := ts.prodMk_nhds ty
  have fx : f s x ≤ 0 := le_of_tendsto'
    ((h.cont s hs x ⟨hx,hxy.trans hy.2⟩).tendsto.comp (ts.prodMk_nhds tx))
    fun i => (hv i).2.2.2.2.2.1
  have fz : f s z ≤ 0 := le_of_tendsto'
    ((h.cont s hs z ⟨hy.1.trans hyz,hz⟩).tendsto.comp (ts.prodMk_nhds tz))
    fun i => (hv i).2.2.2.2.2.2.2.1
  have fy : 0 ≤ f s y := ge_of_tendsto' ((h.cont s hs y hy).tendsto.comp hsy)
    fun i => (hv i).2.2.2.2.2.2.1.le
  rcases fy.eq_or_lt with he | hf
  · have hd := (h.slope s hs y hy he.symm).tendsto.comp hsy
    have de : deriv (f s) y = 0 := le_antisymm
      (le_of_tendsto' hd fun i => (hv i).2.2.2.2.2.2.2.2.1.le)
      (ge_of_tendsto' hd fun i => (hv i).2.2.2.2.2.2.2.2.1.ge)
    obtain ⟨hg,hp⟩ := h.curvature s hs y hy he.symm de
    exact (hp.not_ge (le_of_tendsto' (hg.tendsto.comp hsy)
      (fun i => (hv i).2.2.2.2.2.2.2.2.2))).elim
  exact ⟨hs,x,y,z,hx,hxy.lt_of_ne (fun he => (fx.trans_lt hf).ne (congrArg (f s) he)),
    hyz.lt_of_ne (fun he => (fz.trans_lt hf).ne' (congrArg (f s) he)),hz,fx,hf,fz⟩

/-- At each zero some point arbitrarily close becomes negative on
increasing the strip parameter. Interior transverse zeros meet this
test on either sign of the section derivative. -/
def opens (f : Profile) (a b l r : ℝ) : Prop :=
  ∀ s ∈ Ico a b, ∀ x ∈ Icc l r, f s x = 0 → ∀ u v, u < x → x < v →
    ∀ᶠ t in 𝓝[>] s, ∃ w ∈ Icc l r, u < w ∧ w < v ∧ f t w < 0

theorem Regular.advance (h : Regular f a b l r) (o : opens f a b l r)
    (hs : s ∈ Ico a b) (hg : gap f l r s) : ∃ t ∈ Ioc s b, gap f l r t := by
  have hs' : s ∈ Icc a b := ⟨hs.1,hs.2.le⟩
  have move {u v x : ℝ} (hu : u < x) (hv : x < v) (hx : x ∈ Icc l r)
      (he : f s x ≤ 0) :
      ∀ᶠ t in 𝓝[>] s, ∃ w ∈ Icc l r, u < w ∧ w < v ∧ f t w < 0 := by
    rcases he.lt_or_eq with hn | hn
    · filter_upwards [((h.col hs' hx).eventually_lt continuousAt_const hn).filter_mono
        nhdsWithin_le_nhds] with t ht
      exact ⟨x,hx,hu,hv,ht⟩
    exact o s hs x hx hn u v hu hv
  obtain ⟨x,y,z,hx,hxy,hyz,hz,fx,fy,fz⟩ := hg
  have hy : y ∈ Icc l r := ⟨hx.trans hxy.le,hyz.le.trans hz⟩
  have ht : ∀ᶠ t in 𝓝[>] s, t ∈ Ioc s b ∧ gap f l r t := by
    filter_upwards [Ioo_mem_nhdsGT hs.2,
      move (show x-1 < x by linarith) hxy ⟨hx,hxy.le.trans hy.2⟩ fx,
      move hyz (show z < z+1 by linarith) ⟨hy.1.trans hyz.le,hz⟩ fz,
      (continuousAt_const.eventually_lt (h.col hs' hy) fy).filter_mono nhdsWithin_le_nhds]
      with t ht hl hr hp
    obtain ⟨u,hu,_,hu',hu''⟩ := hl
    obtain ⟨v,hv,hv',_,hv''⟩ := hr
    exact ⟨⟨ht.1,ht.2.le⟩,u,y,v,hu.1,hu',hv',hv.2,hu''.le,hp,hv''.le⟩
  exact ht.exists

theorem Regular.persist (h : Regular f a b l r) (o : opens f a b l r)
    (hab : a ≤ b) (hg : gap f l r a) : gap f l r b := by
  obtain ⟨x,y,z,hm⟩ := h.mark ⟨le_rfl,hab⟩ hg
  obtain ⟨⟨s,u,v,w⟩,hs,hs'⟩ := (marked_compact f a b l r).exists_isMaxOn
    ⟨(a,x,y,z),subset_closure hm⟩ continuous_fst.continuousOn
  obtain ⟨hs₀,hgap⟩ := h.limit hs
  rcases hs₀.2.eq_or_lt with he | hl
  · exact he ▸ hgap
  obtain ⟨t,ht,hg⟩ := h.advance o ⟨hs₀.1,hl⟩ hgap
  obtain ⟨x,y,z,hm⟩ := h.mark ⟨hs₀.1.trans ht.1.le,ht.2⟩ hg
  exact (ht.1.not_ge (hs' (subset_closure hm))).elim

theorem Regular.opens (h : Regular f a b l r) (hm : ∀ s ∈ Ico a b, ∀ x ∈ Icc l r, f s x = 0 →
    (0 < deriv (f s) x ∧ l < x) ∨ (deriv (f s) x < 0 ∧ x < r) ∨
      deriv (fun t => f t x) s < 0) : opens f a b l r := by
  intro s hs x hx he u v hu hv
  have move (y : ℝ) (hy : y ∈ Icc l r) (hu' : u < y) (hv' : y < v) (hh : f s y < 0) :
      ∀ᶠ t in 𝓝[>] s, ∃ w ∈ Icc l r, u < w ∧ w < v ∧ f t w < 0 := by
    filter_upwards [((h.col ⟨hs.1,hs.2.le⟩ hy).eventually_lt continuousAt_const hh).filter_mono
      nhdsWithin_le_nhds] with t ht
    exact ⟨y,hy,hu',hv',ht⟩
  rcases hm s hs x hx he with ⟨hd,hl⟩ | ⟨hd,hr⟩ | hd
  · have hab : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo (max l u) x := Ioo_mem_nhdsLT (max_lt hl hu)
    obtain ⟨y,hy,hy'⟩ := (hab.and ((eventually_nhdsWithin_sign_eq_of_deriv_pos hd he).filter_mono
      nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr hy.2)] at hy'
    exact move y ⟨(le_max_left _ _).trans hy.1.le,hy.2.le.trans hx.2⟩
      ((le_max_right _ _).trans_lt hy.1) (hy.2.trans hv) (sign_eq_neg_one_iff.mp hy')
  · have hab : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x (min r v) := Ioo_mem_nhdsGT (lt_min hr hv)
    obtain ⟨y,hy,hy'⟩ := (hab.and ((eventually_nhdsWithin_sign_eq_of_deriv_neg hd he).filter_mono
      nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr hy.1)] at hy'
    exact move y ⟨hx.1.trans hy.1.le,hy.2.le.trans (min_le_left _ _)⟩
      (hu.trans hy.1) (hy.2.trans_le (min_le_right _ _)) (sign_eq_neg_one_iff.mp hy')
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_nhdsWithin_sign_eq_of_deriv_neg hd he).filter_mono nhdsWithin_le_nhds]
      with t ht hh
    rw [sign_neg (sub_neg.mpr ht)] at hh
    exact ⟨x,hx,hu,hv,sign_eq_neg_one_iff.mp hh⟩

end
end FourCycles.Strip
