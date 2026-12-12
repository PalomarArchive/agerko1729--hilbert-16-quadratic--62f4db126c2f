module

public import FourCycles.MiddleSupport

@[expose] public section

/-!
# Prescribing both section speeds

A positive intercept derivative gives a local analytic fit.
Compactness continues the fit to every pair of positive,
strictly ordered energies and every deformation strength in [0,1].
-/
namespace FourCycles.Shooting.Wing
open Set Filter Planar
open scoped Topology ContDiff
noncomputable section

variable (w : Wing) {B E H s : ℝ}

def M := Planar.M w.a w.F
def intercept (p : Index) := sInf {s : ℝ | w.meets p.1.1 p.1.2 p.2 s}
def region : Set Index := {p | ∃ s, w.meets p.1.1 p.1.2 p.2 s}
def allowed : Set Index := {p | p.1.1 ∈ Icc 0 1 ∧ 0<p.2 ∧ p.2<p.1.2}

def increasing : Prop := ∀ {B E H s}, w.meets B E H s →
  0 < deriv (fun t => w.M ((B,t),E)) s

theorem fit_eq (h : w.meets B E H s) : w.intercept ((B,E),H) = s := by
  have he : {t : ℝ | w.meets B E H t}={s} := by
    ext t
    exact ⟨fun hu => w.unique hu h,fun ht => (mem_singleton_iff.mp ht).symm ▸ h⟩
  simp only [intercept,he,csInf_singleton]

theorem value (h : w.meets B E H s) : w.M ((B,s),E) = H := h.choose.output

theorem fitted {p : Index} (h : p ∈ w.region) :
    w.meets p.1.1 p.1.2 p.2 (w.intercept p) := by
  rcases p with ⟨⟨B,E⟩,H⟩
  obtain ⟨s,hs⟩ := h
  rw [w.fit_eq hs]
  exact hs

theorem movement {p : Index} (h : p ∈ w.region) (hr : w.increasing) :
    ContDiffAt ℝ ω w.intercept p ∧ w.region ∈ 𝓝 p := by
  obtain ⟨s,v,hv⟩ := h
  let y : Index := ((p.1.1,s),p.1.2)
  have hs := w.smooth y.1 hv
  obtain ⟨hm,hu⟩ := Planar.smooth (p := y) v hs hv
  change ContDiffAt ℝ ω w.M y at hm
  let f := fun q : Index × ℝ => w.M ((q.1.1.1,q.2),q.1.1.2)-q.1.2
  have hf : ContDiffAt ℝ ω f (p,s) := by
    exact (hm.comp (p,s) ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk
      contDiffAt_fst.fst.snd)).sub contDiffAt_fst.snd
  have h₀ : f (p,s)=0 := sub_eq_zero.mpr v.output
  have hd : DifferentiableAt ℝ (fun t => w.M ((p.1.1,t),p.1.2)) s :=
    (hm.comp s ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by simp)
  obtain ⟨g,hg,hg',he,_⟩ := Quarter.Parabolic.implicit_cut (by simp) hf h₀
    (hd.hasDerivAt.sub_const p.2) (hr ⟨v,hv⟩).ne'
  have ht : Tendsto (fun q : Index => ((q.1.1,g q),q.1.2)) (𝓝 p) (𝓝 y) := by
    change Tendsto _ _ (𝓝 ((p.1.1,s),p.1.2))
    rw [←hg]
    exact ((continuousAt_fst.fst.prodMk hg'.continuousAt).prodMk continuousAt_fst.snd).tendsto
  have hc : ∀ᶠ q in 𝓝 p, w.meets q.1.1 q.1.2 q.2 (g q) := by
    filter_upwards [he,ht.eventually hu] with q hq hv
    have hv' : w.meets q.1.1 q.1.2 (w.M ((q.1.1,g q),q.1.2)) (g q) := hv
    rwa [show w.M ((q.1.1,g q),q.1.2)=q.2 from sub_eq_zero.mp hq] at hv'
  exact ⟨hg'.congr_of_eventuallyEq (hc.mono fun _ h => w.fit_eq h),
    hc.mono fun _ h => ⟨_,h⟩⟩

theorem all (hr : w.increasing) {p q : Index} (hp : p ∈ allowed) (hq : q ∈ allowed)
    (hu : p ∈ w.region) : q ∈ w.region := by
  let f := fun t : ℝ => (1-t) • p + t • q
  have hc : Continuous f := by fun_prop
  have hahi (t : ℝ) (ht : t ∈ Icc 0 1) : f t ∈ allowed := by
    have h := sub_nonneg.mpr ht.2
    have pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (1-t)*x+t*y := by
      rcases ht.1.eq_or_lt with hh|hh
      · simpa [←hh] using hx
      exact add_pos_of_nonneg_of_pos (mul_nonneg h hx.le) (mul_pos hh hy)
    change ((1-t)*p.1.1+t*q.1.1 ∈ Icc 0 1) ∧ 0 < (1-t)*p.2+t*q.2 ∧
      (1-t)*p.2+t*q.2 < (1-t)*p.1.2+t*q.1.2
    refine ⟨⟨add_nonneg (mul_nonneg h hp.1.1) (mul_nonneg ht.1 hq.1.1),?_⟩,
      pos hp.2.1 hq.2.1,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hp.1.2 h,mul_le_mul_of_nonneg_left hq.1.2 ht.1]
    linarith only [pos (sub_pos.mpr hp.2.2) (sub_pos.mpr hq.2.2)]
  let S := Icc 0 1 ∩ f ⁻¹' w.region
  have hS : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro a b hv ha
    have hb := isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall fun n => (hv n).1)
    have h := (hc.tendsto b).comp ha
    exact ⟨hb,w.limit h.fst_nhds.fst_nhds h.fst_nhds.snd_nhds h.snd_nhds
      (hahi b hb).2.1 (hahi b hb).2.2 (fun n => (hahi _ (hv n).1).1) (fun n => (hv n).2)⟩
  have h₀ : (0:ℝ) ∈ S := by simpa [S,f] using hu
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc.of_isClosed_subset hS inter_subset_left).exists_isMaxOn
    ⟨0,h₀⟩ continuous_id.continuousOn
  rcases hx.1.2.eq_or_lt with he | hl
  · simpa [he,f] using hx.2
  have hh := (hc.tendsto x).eventually (w.movement hx.2 hr).2
  obtain ⟨t,ht,hw⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hl)
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact (ht.1.not_ge (hmax ⟨⟨hx.1.1.trans ht.1.le,ht.2.le⟩,hw⟩)).elim

end
end FourCycles.Shooting.Wing
