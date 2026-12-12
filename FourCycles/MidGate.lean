module

public import FourCycles.MidBase
public import FourCycles.CommonWidths
public import FourCycles.RegularNests

@[expose] public section

/-! # The necessary coefficient conditions for a multiple middle nest (§8.2) -/

open Set
noncomputable section
namespace FourCycles.Saddle.Middle
variable {p : Params}

structure Gate (p : Params) : Prop extends Range p where
  star : p.p < p.pStar
  cap : phi p < shift p
  roots : Nonempty (Roots p (tilt p))

theorem Range.separated (h : Range p) (hg : ¬Gate p) (u s t : Pair p)
    (he : W p u.r=W p u.l) (hus : u.top≤s.top) (hst : s.top≤t.top) :
    slope p t.r < slope p s.l := by
  apply h.ordered (h.far s) s.lhs t.rhs
  by_cases hr : Nonempty (Roots p (tilt p))
  swap; exact h.no_roots hr s.pos s.lhs t.rhs
  have ht := ((height_mono p h.reg).le_iff_le s.rhs.le t.rhs.le).mp hst
  by_cases hb : p.pStar ≤ p.p ∧ phi p ≤ tilt p
  · apply h.base_lower hb.2 s.pos s.lhs t.rhs
    by_cases hw : Nonempty (Roots p (phi p))
    swap; exact h.no_roots hw s.pos s.lhs t.rhs
    obtain ⟨w⟩ := hw
    have ha := s.slope h.phi_one (.inr hb.1)
      ((mul_le_mul_of_nonneg_left (s.cap hb.1) (sub_nonneg.mpr h.phi_one.le)).trans_eq h.phi_eq)
    exact (w.onward h le_rfl s ha ht).trans ha.le
  have hp : shift p ≤ phi p := by
    by_contra! hv
    have hh : p.p < p.pStar := lt_of_not_ge (fun h' => hb ⟨h',(hv.trans h.lower).le⟩)
    exact hg ⟨h,hh,hv,hr⟩
  obtain ⟨w⟩ := hr
  have hcut := h.at_contact u he
  have hu : u.level ≤ p.f p.p := (mul_le_mul_iff_right₀ (sub_pos.mpr h.phi_one)).mp
    (((mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) u.level_pos.le).trans hcut.le).trans_eq h.phi_eq.symm)
  have cmp (v : Pair p) (hv : u.top ≤ v.top) : base p (tilt p) v.r < base p (tilt p) v.l := by
    have hv' := u.later v hv (.inl hu)
    exact v.slope w.div (.inl (hv'.trans hu))
      ((mul_le_mul (sub_le_sub_left h.lower.le 1) hv' v.level_pos.le
        (sub_nonneg.mpr (h.lower.trans w.div).le)).trans hcut.le)
  rcases le_or_gt (tilt p) (phi p) with hd|hd
  · exact (w.onward h hd s (cmp s hus) ht).trans (cmp s hus).le
  have hh := lt_of_not_ge (fun h' => hb ⟨h',hd.le⟩)
  refine (cmp t (hus.trans hst)).le.trans ?_
  have hv : t.l ≤ s.l := by
    apply ((height_anti p h.reg).le_iff_ge ⟨s.pos,s.lhs.le⟩ ⟨t.pos,t.lhs.le⟩).mp
    rw [s.eqn,t.eqn]
    exact hst
  have hi : t.lo ≤ s.lo := by
    rcases hv.eq_or_lt with he|he
    · simp only [Pair.lo,he,le_refl]
    exact (z_order t.pos he).le
  rw [w.base_form h t.pos t.lhs.ne,w.base_form h s.pos s.lhs.ne]
  exact mul_le_mul_of_nonneg_left (w.left (w.above h hd hh) hh
    ⟨(z_mem t.pos).1,t.zl⟩ ⟨(z_mem s.pos).1,s.zl⟩ hi) (w.weight h).le

theorem Range.repels (h : Range p) (hg : ¬Gate p) (v : Flights p) :
    v.i.duration < v.e.duration := by
  have order (x s t : ℝ) (hx : 0 < x) (hxs : x ≤ s) (hst : s ≤ t)
      (hs : s ≤ v.i.h) (ht : t ≤ v.e.h) (he : W p (v.n x)=W p (v.l x)) :
      deriv (W p ∘ v.n) t < deriv (W p ∘ v.l) s := by
    have hi : s ∈ Ioc 0 v.i.h := ⟨hx.trans_le hxs,hs⟩
    have ho : t ∈ Ioc 0 v.e.h := ⟨hi.1.trans_le hst,ht⟩
    rw [(v.right_slope h.reg h.index ho).deriv,(v.left_slope h.reg h.index hi).deriv]
    obtain ⟨hl,hm,ha⟩ := v.left x ⟨hx,hxs.trans hs⟩
    obtain ⟨hn,hb⟩ := v.right x ⟨hx,(hxs.trans hst).trans ht⟩
    let u : Pair p := ⟨h.reg,h.high,_,_,hl,hm,hn,ha.trans hb.symm⟩
    obtain ⟨hj,hk,hc⟩ := v.left s hi
    obtain ⟨hh,hd⟩ := v.right s ⟨hi.1,hst.trans ht⟩
    let b : Pair p := ⟨h.reg,h.high,_,_,hj,hk,hh,hc.trans hd.symm⟩
    obtain ⟨w,hw⟩ := h.right_pair (v.right t ho).1
    have hw' : w.top=t := by rw [Pair.top,hw,(v.right t ho).2]
    rw [←hw]
    exact h.separated hg u b w he ((hb.trans_le hxs).trans_eq hd.symm)
      ((hd.trans_le hst).trans_eq hw'.symm)
  have hz : Excursion.AfterCrossing v.e v.i := by
    refine ⟨⟨fun _ ht => (v.right_slope h.reg h.index ht).differentiableAt,
      fun _ ht => (v.left_slope h.reg h.index ht).differentiableAt,?_⟩,v.restoring h.α,?_⟩
    · intro x hx he
      exact order x x x hx.1 le_rfl le_rfl (hx.2.trans (min_le_right _ _)) (hx.2.trans (min_le_left _ _)) he
    intro x hx he
    exact .inr (fun s hs t ht hst _ => order x s t hx.1 hs.1 hst hs.2 ht.2 he)
  exact hz.duration_order v.common

theorem Gate.of_multiple (h : Range p) {m : Plane} (hy : 0 < m.2)
    (hn : ¬ (p.field.nest m).Subsingleton) : Gate p := by
  by_contra hg
  apply hn
  intro Γ hΓ Γ' hΓ'
  by_contra! hne
  obtain ⟨u⟩ := (regular_nest h.reg hy).between Γ hΓ Γ' hΓ' hne
  have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : u.D x = 0) : 0 < deriv u.D x := by
    obtain ⟨v, hv⟩ := u.multiplier x hx hz
    rw [hv, sub_pos, ← Real.exp_zero, Real.exp_lt_exp, sub_pos]
    exact h.repels hg v
  have hh := Excursion.upcross u.ab u.smooth hc u.Da.ge
  rw [u.Db] at hh
  exact lt_irrefl _ hh

theorem Gate.of_four (hp : p.saddleRange) (hq : 1<p.q) (hC : p.C<0)
    (ha : 0<p.α) (hf : p.field.upperFour) : Gate p := by
  obtain ⟨m,hy,_,hn⟩ := hf
  apply Gate.of_multiple ⟨hp,hq,hC,ha⟩ hy
  intro hs
  have h := (hn.trans (p.field.hyperbolic_count m)).trans (encard_le_one_iff_subsingleton.mpr hs)
  norm_num at h

end FourCycles.Saddle.Middle
