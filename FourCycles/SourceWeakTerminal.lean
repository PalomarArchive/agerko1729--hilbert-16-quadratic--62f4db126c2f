module

public import FourCycles.SourceTest
public import FourCycles.WeakFocus
public import FourCycles.WeakEqual

@[expose] public section

/-!
# A nonattracting reversed hit at a zero-trace upper mark

Force matching gives a positive divisor. The equal-ratio and
small-ratio tests exclude two of the possible signs. The remaining
sign gives the cubic Lyapunov coefficient and the strict curvature
of every neutral hit.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)

theorem peak_below (hr : p.f p.p < p.θ/p.β) : s.w.b < p.p := by
  by_contra! he
  rw [←s.eqn] at hr
  exact hr.not_ge (div_le_div_of_nonneg_right
    (mul_le_mul (sub_le_sub_left he 1) (sub_le_sub_left he p.k)
      (sub_nonneg.mpr s.w.kin) (sub_pos.mpr s.one).le) s.h.hk.le)

end FourCycles.Saddle.CommonSource
namespace FourCycles.Perko.Chart.Roots
open Return Response Confinement
variable {c : Chart} (w : c.Roots) {m : Plane} {r : ℝ}

structure SourceEnd (m : Plane) : Prop where
  index : Saddle.LowIndex w.params
  zero : ZeroTrace c.field m
  mark : w.change.map m = Focus.mark w.params
  weak : Focus.Weak w.params
  beta : w.params.θ < w.params.β
  ratio : w.params.f w.params.p < w.params.θ/w.params.β
  shape : ∃ s : Saddle.Shape w.params, Saddle.CubicWeak s

theorem source_end (hb : c.B < 0) (hi : Saddle.LowIndex w.params)
    (hm : c.field.eval m = 0) (hy : m.2 = w.r) (hr : 0 < r)
    (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : 1 ≤ deriv (rayReturn c.field m) r) : w.SourceEnd m := by
  let p := w.params
  have hpos := hy.symm ▸ w.hr
  let a := w.change.map m
  have he : p.field.eval a = 0 := w.change.equilibrium hm
  have hya : a.2 = p.A := by unfold a;rw [w.ordinate,hy];rfl
  have hp : 0 < a.2 := hya.symm ▸ hi.reg.1
  have hz : p.α = 0 := by
    rw [Params.nullcline_of_mark hp he,p.field_nullcline hp.ne',hya] at he
    have he' : p.R p.A = 0 := congrArg Prod.fst he
    simp only [Params.α,he',neg_zero,zero_div]
  have hmark : a = Focus.mark p := by
    rw [Params.nullcline_of_mark hp he,hya,p.xNull_eq]
    unfold Focus.mark
    have hA : 0 < p.A := hi.reg.1
    congr 1
    field_simp
  obtain ⟨L,_,hs,_,_⟩ := hit_loop hm hpos hr hf
  have hs' : Surrounds (range (w.change.tour L).z) a := by
    rw [w.change.tour_range]
    exact Conjugacy.surrounds_map _ hs
  obtain ⟨e⟩ := Saddle.nonempty_twoArcs_of_range hi.reg.1 hi.reg.2.2.2 (w.change.tour L) hp hs'
  have hmatch := (e.paired hi.reg).matched
  obtain ⟨s⟩ := hi.source hz.le hmatch
  have hrat : p.f p.p < p.θ/p.β := by
    by_contra! h
    apply hn.not_gt
    apply w.weak_hit hb hi.reg _ hm hy hr hf
    intro _ j
    rcases h.eq_or_lt with heq | hlt
    · exact Saddle.weak_equal_repels hi.reg hi.index hi.hk hz s.hβ hi.θ heq j
    · exact hi.weak_repels hz (.inr hlt) j
  have hw : Focus.Weak p :=
    ⟨hi.lo,by linarith [hi.hi],hi.reg.1,hz,s.hβ,hmark ▸ good_det (enclosed_good hs' he)⟩
  have ht : c.field.trace m = 0 := by
    have he' := w.trace m
    change p.field.trace a = _ at he'
    rw [hmark,hw.zt.trace,eq_comm,div_eq_zero_iff] at he'
    exact he'.resolve_right (mul_ne_zero hb.ne w.hs.ne')
  exact ⟨hi,⟨ht,good_det (enclosed_good hs hm)⟩,hmark,hw,s.β,hrat,s.w,s.weak_shape hmatch (s.peak_below hrat)⟩

variable {w}
theorem SourceEnd.curvature (q : w.SourceEnd m) (hb : c.B < 0) (hm : c.field.eval m = 0)
    (hy : 0 < m.2) (hr : 0 < r) (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn c.field m) r = 1) : iteratedDeriv 2 (rayReturn c.field m) r < 0 :=
  w.neutral_profile hb q.index.reg q.index.index hm hy
    (.inr ⟨⟨q.index.reg,⟨q.index.lo,q.index.hi⟩,q.weak.beta⟩,q.weak.zero,q.shape⟩) hr hf hn

end FourCycles.Perko.Chart.Roots
