module

public import FourCycles.QuarterChanges
public import FourCycles.JacobiValley

@[expose] public section

/-!
# Folded forces in the two oblique charts

At a common contact the interior slope has a valley below
the reference level. Otherwise the inputs have an upward
switch and the first duration responses cannot agree.
-/

namespace FourCycles

open Set Filter Response.Order
open scoped Topology

noncomputable section

namespace Response.Order.Profile

variable {r μ : ℝ} {p q : Profile r}

theorem no_upward (hr : 0<r) (hz : q.z r=p.z r) (ht : q.T r=p.T r)
    (hl : p.low) (hi : ∃ t∈Ioo 0 r, q.input t≠p.input t) : ¬q.toCurve.Upward p.toCurve := by
  intro hn
  have hu := q.toCurve.before_switch p.toCurve hn ⟨hr,le_rfl⟩ hz.le
  have hb := below hl
  have hd : q.toVarying.Barrier := by
    intro t hT
    have hv := Ioo_subset_Ioc_self hT
    have he := q.toVarying.above_star hv (fun s hs =>
      (hu s ⟨hs.1,(hs.2.trans hT.2).le⟩).trans (hb.z_le p.toVarying ⟨hs.1,(hs.2.trans hT.2).le⟩))
    exact (q.toVarying.of_above_star hv he).mono (fun _ hx =>
      ⟨(q.zmem t hv).1.trans_le hx.1,hx.2⟩)
  have hv := (Varying.Barrier.compare q.toVarying p.toVarying hd
    ⟨hr,le_rfl⟩ (fun s hs => hu _ (Ioo_subset_Ioc_self hs))).2
  have he : EqOn q.z p.z (Ioo 0 r) := by
    intro x hx
    refine (hu _ (Ioo_subset_Ioc_self hx)).antisymm ?_
    by_contra! hn
    exact ht.le.not_gt (hv ⟨x,hx,hn⟩)
  obtain ⟨t,hT,heq⟩ := hi
  exact heq (Curve.identical hT (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hT) (fun _ hx => he hx)))

theorem interior_dip (hr : 0<r) (hz : q.z r=p.z r) (ht : q.T r=p.T r)
    (hl : μ≤1/4) (hp : ∀ x∈p.row, p.S x<μ) (he : p.mono)
    (hi : ∀ᶠ x in 𝓝[>] (0:ℝ), μ<q.S x) :
    ∃ x y, 0<x ∧ x<y ∧ y≤q.U 0 ∧ q.S x<μ ∧ q.S x<q.S y := by
  have hm (t : ℝ) (ht : t∈Ioo 0 r) : p.input t < μ := by
    rw [p.value _ ht]
    exact hp _ (Ioo_subset_Ioc_self (p.toWave.Umem ht))
  have hh : ∃ t∈Ioo 0 r, q.input t≠p.input t := by
    have hd := (q.toWave.Umem (show r/2∈Ioo 0 r from ⟨half_pos hr,half_lt_self hr⟩))
    obtain ⟨x,hx,hp⟩ := (hi.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo 0 (q.U 0) from
      Ioo_mem_nhdsGT (hd.1.trans hd.2))).exists
    obtain ⟨t,hT,hx'⟩ := intermediate_value_Ioo' hr.le q.Uc ⟨q.zero.trans_lt hp.1,hp.2⟩
    exact ⟨t,hT,((hm _ hT).trans (by rwa [q.value _ hT,hx'])).ne'⟩
  have hn := no_upward hr hz ht (fun x hx => (hp _ hx).le.trans hl) hh
  unfold Curve.Upward at hn
  push Not at hn
  obtain ⟨s,t,hs,hst,ht,h₁,h₂⟩ := hn
  have hS : s∈Ioo 0 r := ⟨hs,hst.trans ht⟩
  have hT : t∈Ioo 0 r := ⟨hs.trans hst,ht⟩
  have hv := q.toWave.falling (Ioo_subset_Icc_self hS) (Ioo_subset_Icc_self hT) hst
  have hE := he (Ioo_subset_Ioc_self (p.toWave.Umem hT)) (Ioo_subset_Ioc_self (p.toWave.Umem hS))
    (p.toWave.falling (Ioo_subset_Icc_self hS) (Ioo_subset_Icc_self hT) hst).le
  change p.input s<q.input s at h₁
  change q.input t<p.input t at h₂
  have ha := h₂.trans (hm _ hT)
  rw [q.value _ hT] at ha
  rw [p.value _ hS,q.value _ hS] at h₁
  rw [p.value _ hT,q.value _ hT] at h₂
  exact ⟨q.U t,q.U s,(q.toWave.Umem hT).1,hv,(q.toWave.Umem hS).2.le,ha,(h₂.trans_le hE).trans h₁⟩

end Response.Order.Profile

namespace Jacobi

variable {a : Angular} {p : DoubleParams} {B E T d ε : ℝ} {M τ : ℝ → ℝ}

def Stage.folding (o : Stage p a ε B M τ E T d) : o.v.v.Folding where
  H := o.b.y
  W := o.b.W
  S := o.b.l
  origin := o.b.start
  height x hx := by rw [o.v.drag]; exact o.b.hy ⟨hx.1,hx.2.trans o.within.le⟩
  folded := fun x hx => o.b.along o.v o.within (Ioo_subset_Ioc_self hx)
  slope := fun x hx => o.b.force (o.reach hx)

theorem Band.outer_shape {s : Response.Side p.chart} (q : Band a s 1 a.cap)
    (g : a.Regular) {x : ℝ} (hx : x∈Ioo 0 (q.ω a.cap)) :
    0 < deriv q.l x ∧ deriv (deriv q.l) x < 0 := by
  let v := q.path g
  have hv := q.regular g hx
  have hb := hv.B
  have hk := hv.sum_bound (g.good (q.outer_w hx))
  have hn := (sq_pos_of_pos hb).trans_le hk
  have hp := hv.positive (g.good (q.outer_w hx))
  have hd : 0 < v.blend.d x := div_pos (pos_of_mul_pos_right hn (by positivity)) hb
  have he : deriv q.l =ᶠ[𝓝 x] v.blend.B :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) (fun _ h => (q.curvature g h).deriv)
  rw [he.eq_of_nhds,he.deriv_eq,(v.blend.Bd hb hv.β).deriv]
  exact ⟨hb,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hb) hd⟩

namespace Stage

variable {Mi Me ti te : ℝ → ℝ}
  (i : Stage p a (-1) B Mi ti E (te E) d) (e : Stage p a 1 a.cap Me te E (te E) d)
  (g : a.Regular)

include e g in
theorem contact_valley (hm : Mi E=Me E) : Nonempty i.Valley := by
  let I := Profile.data i.v i.folding i.time.symm
  let O := Profile.data e.v e.folding rfl
  have hu : O.U 0=e.leg.fold.H := congrArg e.folding.H e.v.v.Xstop
  have hv : I.U 0=i.leg.fold.H := congrArg i.folding.H i.v.v.Xstop
  have ht := Quarter.Models.terminal i.v.v e.v.v hm i.time (i.variation.trans e.variation.symm)
  rw [i.time] at ht
  have hz : I.z (te E)=O.z (te E) := congrArg (fun w : Quarter.Data => w.2.1) ht
  have hT : I.T (te E)=O.T (te E) := congrArg (fun w : Quarter.Data => w.2.2) ht
  have ho : ∀ x ∈ O.row, O.S x<gamma a.P := by
    rw [Profile.row,hu]
    exact fun _ hx => sub_pos.mp (e.b.deficit_pos g (e.reach hx))
  have hd : StrictMonoOn O.S O.row := by
    rw [Profile.row,hu]
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun x hx => (e.law.slope x hx).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    exact fun _ hx => (e.b.outer_shape g (e.reach (Ioo_subset_Ioc_self hx))).1
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), gamma a.P<I.S x := i.early_slope g
  obtain ⟨x,y,hx,hxy,hy,hh,he⟩ := Profile.interior_dip e.v.v.duration_pos hz hT a.gamma_bound.le ho
    hd.monotoneOn hl
  rw [hv] at hy
  obtain ⟨w,hw,hr⟩ := (hl.and (Ioo_mem_nhdsGT hx)).exists
  obtain ⟨z,hZ,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hr.2.trans hxy).le)
    (show ContinuousOn I.S (Icc w y) from fun _ hz =>
      (i.law.slope _ ⟨hr.1.trans_le hz.1,hz.2.trans hy⟩).continuousAt.continuousWithinAt)
  have hb := hmin (show x∈Icc w y from ⟨hr.2.le,hxy.le⟩)
  have h₁ := hZ.1.lt_of_ne (fun eq => (hb.trans_lt (hh.trans hw)).ne' (congrArg I.S eq))
  have h₂ := hZ.2.lt_of_ne (fun eq => (hb.trans_lt he).ne (congrArg I.S eq))
  exact ⟨⟨z,⟨hr.1.trans h₁,h₂.trans_le hy⟩,hb.trans_lt hh,
    (hmin.isLocalMin (Icc_mem_nhds h₁ h₂)).deriv_eq_zero⟩⟩

include g in
theorem forces (hm : Mi E=Me E) : Nonempty (Quarter.Forces i.folding e.folding) := by
  obtain ⟨b⟩ := i.contact_valley e g hm
  obtain ⟨K,hK,he⟩ := b.earlier g
  let t := b.bottom g
  have hreach (y : ℝ) (hy : y ∈ Ioc 0 b.low) : y ∈ Ioo 0 (i.b.ω B) :=
    i.reach ⟨hy.1,hy.2.trans b.mem.2.le⟩
  have hu := hreach K (Ioo_subset_Ioc_self hK)
  have hr := i.b.z_in hu
  have ht := i.b.z_mono hu b.reach hK.2
  have hd := (i.b.l_eq g hu).symm.trans he
  refine ⟨⟨gamma a.P,K,b.low,⟨g.gamma_pos,a.gamma_bound⟩,⟨hK.1,hK.2.le,b.mem.2⟩,
    i.law.slope,fun x hx => sub_pos.mp (e.b.deficit_pos g (e.reach hx)),?_,he,?_,
    fun x hx => (b.ascending g hx).1,fun x hx => (b.ascending g hx).2,
    fun x hx => (e.b.outer_shape g (e.reach hx)).1,fun x hx => (e.b.outer_shape g (e.reach hx)).2⟩⟩
  · intro x hx
    rcases hx.2.lt_or_eq with hi|rfl
    · have hv := hreach x ⟨hx.1,(hi.trans hK.2).le⟩
      exact ((t.before_zero hr ht hd (i.b.z_in hv) (i.b.z_mono hv hu hi)).trans_eq (i.b.l_eq g hv).symm).le
    exact he.ge
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx => (i.law.slope x ⟨hK.1.trans_le hx.1,hx.2.trans b.mem.2.le⟩).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have hv := hreach x ⟨hK.1.trans hx.1,hx.2.le⟩
  have hw := t.after_zero hr ht hd (i.b.z_mono.monotoneOn hu hv hx.1.le) (i.b.z_mono hv b.reach hx.2)
  exact (i.b.ld g hv).deriv.trans_lt (div_neg_of_neg_of_pos hw (a.Lpos _ (i.b.z_in hv)))

include g in
theorem changes (hm : Mi E=Me E) : Motion.Changes i.v.v e.v.v := by
  obtain ⟨f⟩ := i.forces e g hm
  exact Quarter.changes i.v e.v f hm i.time (i.variation.trans e.variation.symm)

theorem slope_fold (o : Stage p a ε B M τ E T d) :
    deriv o.folding.W (o.folding.H o.v.v.h) = o.v.v.slope o.v.v.h :=
  (o.folding.slope _ (right_mem_Ioc.mpr o.leg.fold.pos)).deriv.trans
    (o.law.along_slope (right_mem_Ioc.mpr o.v.v.pos)).symm

end Stage
end Jacobi

end
end FourCycles
