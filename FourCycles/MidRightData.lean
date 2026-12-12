module

public import FourCycles.MidRightPower
public import FourCycles.CubicMirrorShape
public import FourCycles.ShotSample

@[expose] public section

/-!
# The exterior reflected comparison for a physical trial (§8.3)

The low strip ends at the lower root of the base derivative. Its
upper crest exists independently of the length of the physical trial.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle.Gate
variable {p : Params} (h : Gate p) {x y z₀ : ℝ}

theorem z_inc : StrictMonoOn z (Ioi 0) := fun _ hx _ _ h => z_order hx h

theorem lift (hz : h.model.i < z₀) (ho : z₀ < 1) : ∃ b, p.A < b ∧ z b=z₀ := by
  let b := z₀/(1-z₀)
  have hd := sub_pos.mpr ho
  have hp : 0 < b := div_pos (h.model.ip.trans hz) hd
  have he : z b=z₀ := by unfold z b;field_simp;ring
  exact ⟨b,(z_inc.lt_iff_lt h.toRange.A hp).mp (hz.trans_eq he.symm),he⟩

include h in
theorem rise {b c : ℝ} (u : h.model.Crest) (hb : p.A < b) (he : z b=h.model.b)
    (hc : p.A < c) (hf : z c=u.point) :
    StrictMonoOn (slope p ∘ right p) (Icc (height p b) (height p c)) := by
  have hk := height_pos p h.reg (h.toRange.A.trans hb) hb.ne'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx =>
    (h.right_jets hc ⟨hk.trans_le hx.1,hx.2⟩).1.continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have hm : x ∈ Ioc 0 (height p c) := ⟨hk.trans hx.1,hx.2.le⟩
  obtain ⟨ha,_,hg,_⟩ := right_spec p h.reg hc hm
  have hy := h.toRange.A.trans ha
  have hl := ((height_mono p h.reg).lt_iff_lt hb.le ha.le).mp (hx.1.trans_eq hg.symm)
  have hu := ((height_mono p h.reg).lt_iff_lt ha.le hc.le).mp (hg.trans_lt hx.2)
  have hh := u.rise (he.symm.trans_lt (z_order (h.toRange.A.trans hb) hl)).le ((z_order hy hu).trans_eq hf)
  rw [(h.right_jets hc hm).2.1]
  exact mul_pos (mul_pos h.sp hh) (rate_pos hy ha)

include h in
theorem right_profile {q : Response.Order.Wave x} (hy : p.A < y)
    (he : q.S=slope p ∘ right p) (ht : q.U 0=height p y) (hf : ∀ t ∈ Ioo 0 (q.U 0), 0 < q.W t) :
    ∃ K d, Cubic.Reflected.Right q p.γ K d ∧ (∀ t ∈ Ioo 0 (min K (q.U 0)), q.S t < p.γ) := by
  obtain ⟨u⟩ := h.model.crest
  obtain ⟨b,hb,hb'⟩ := h.lift h.model.ib (h.model.bc.trans h.model.c1)
  obtain ⟨c,hc,hc'⟩ := h.lift (h.model.ib.trans u.high) u.one
  have hk := height_pos p h.reg (h.toRange.A.trans hb) hb.ne'
  have hbc : b<c := (z_inc.lt_iff_lt (h.toRange.A.trans hb) (h.toRange.A.trans hc)).mp
    (hb'.trans_lt (u.high.trans_eq hc'.symm))
  have hkd := height_mono p h.reg hb.le hc.le hbc
  have low (t : ℝ) (hu : t ∈ Ioc 0 (height p b)) : q.S t < p.γ := by
    obtain ⟨ha,hh,_,_⟩ := right_spec p h.reg hb hu
    have hw := h.toRange.A.trans ha
    have hi : h.model.i < z (right p t) := z_order h.toRange.A ha
    have hl := (z_inc.monotoneOn hw (h.toRange.A.trans hb) hh).trans_eq hb'
    rw [he,Function.comp_apply,h.s_eq hw ha.ne']
    linarith only [mul_neg_of_pos_of_neg h.sp (h.model.before hi hl)]
  have high (t : ℝ) (hu : t ∈ Ioc (height p c) (q.U 0)) :
      deriv q.S t < 0 ∧ (2/9 < q.S t → 0 < iteratedDeriv 2 (Cubic.Reflected.power ∘ q.S) t) := by
    have hs : t ∈ Ioc 0 (height p y) := ⟨(hk.trans hkd).trans hu.1,hu.2.trans_eq ht⟩
    obtain ⟨ha,_,hh,_⟩ := right_spec p h.reg hy hs
    have hg := ((height_mono p h.reg).lt_iff_lt hc.le ha.le).mp (hu.1.trans_eq hh.symm)
    rw [he]
    exact h.right_power hy hs u (hc'.symm.trans_lt (z_order (h.toRange.A.trans hc) hg))
  refine ⟨_,_,⟨hk,hkd.le,hf,fun _ hu hv => (low _ ⟨hu.1,hv⟩).le,?_,?_,
    fun _ hu => (high _ hu).1,fun _ hu => (high _ hu).2⟩,fun _ hu => low _ ⟨hu.1,hu.2.le.trans (min_le_left _ _)⟩⟩
  · intro t hu
    rw [he]
    exact (h.right_jets hy ⟨hu.1,hu.2.trans_eq ht⟩).1
  rw [he]
  exact (h.rise u hb hb' hc hc').mono (Icc_subset_Icc_right (min_le_left _ _))

include h in
theorem right_data (v : Slide.Active (Measure.upper p) x)
    (hm : ∀ t ∈ Icc 0 x, (Measure.upper p).e*(chart p).back.R ((Measure.upper p).y t) < 0) :
    let f := Measure.outer v.datum h.reg h.toRange.index
    ∃ K d, Cubic.Reflected.Right (v.sample f rfl).wave.toWave p.γ K d ∧
      (∀ u ∈ Ioo 0 (min K (f.H x)), f.S u < p.γ) := by
  intro f
  let q := (v.sample f rfl).wave.toWave
  have hh : q.U 0=f.H x := by
    change f.H (v.datum.v.X 0)=_
    rw [v.datum.v.Xstop,v.datum.height]
  have ht : q.U 0=height p ((Measure.upper p).y x) := hh
  have hy : p.A < (Measure.upper p).y x := by
    change p.A < p.A+1*x
    linarith only [v.pos]
  have hf (t : ℝ) (hu : t ∈ Ioo 0 (q.U 0)) : 0 < q.W t := by
    obtain ⟨ha,hb,_,_⟩ := right_spec p h.reg hy ⟨hu.1,hu.2.le.trans_eq ht⟩
    have he : right p t-p.A ∈ Icc 0 x := by
      change right p t ≤ p.A+1*x at hb
      exact ⟨(sub_pos.mpr ha).le,by linarith only [hb]⟩
    have hv := hm _ he
    rw [Perko.Chart.back_force,chart_R] at hv
    change 1*p.R (p.A+1*(right p t-p.A)) < 0 at hv
    rw [one_mul,one_mul,add_sub_cancel] at hv
    have hp := h.toRange.A.trans ha
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (S_pos _ hp)) hv)
      (mul_pos (sub_pos.mpr ha) (add_pos zero_lt_one hp))
  obtain ⟨K,d,hi,hd⟩ := h.right_profile hy (q := q) rfl ht hf
  rw [hh] at hd
  exact ⟨K,d,hi,hd⟩

end FourCycles.Saddle.Middle.Gate
