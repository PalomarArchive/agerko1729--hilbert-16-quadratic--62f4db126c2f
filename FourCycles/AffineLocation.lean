module

public import FourCycles.AffineReference

@[expose] public section

/-! # Position of an interior profile matched to an affine one -/

noncomputable section
namespace FourCycles.Cubic.Ordinary
open Set Filter Response.Order ModelFlight
open scoped Topology
variable {r t s z γ K d μ ν : ℝ} {p q : Profile r}

theorem Line.positive (e : Line p ν) (ht : t ∈ Ioc 0 r) : 0 < p.T t := by
  have hz := (Strip.endpoints ht.1).1
  exact lt_trans (by unfold TStar; positivity) (e.above ht).2

theorem Line.earlier_velocity (e : Line p ν) (ht : t ∈ Ioo 0 r)
    (hz : 0 < z) (hu : z ≤ p.z t) :
    velocity t (p.T t) (p.z t) ≤ velocity t (p.T t) z := by
  have hs := e.above (Ioo_subset_Ioc_self ht)
  have hp := p.zmem t (Ioo_subset_Ioc_self ht)
  have h := coefficient_pos hz hu hp.2 (hu.trans hs.1.le) hs.2.le
  have he : velocity t (p.T t) z-velocity t (p.T t) (p.z t) =
      (p.z t-z)*(dd (Response.B t) z (p.z t)+p.T t/(2*z*p.z t)) := by
    have hh := dd_mul (Response.B t) z (p.z t)
    unfold velocity
    field_simp [hp.1.ne']
    linear_combination -2*z*p.z t*hh
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hu) h.le)

theorem Line.earlier_first (e : Line p ν) (hg : ν ≤ γ) (u : Interior q.toWave γ K d)
    (hz : q.z r ≤ p.z r) (he : q.T r ≤ p.T r) (ht : t ∈ Ioo 0 r) : q.T t ≤ p.T t := by
  by_cases hu : ∃ s ∈ Ico t r, p.z s < q.z s
  · obtain ⟨s,hs,hu⟩ := hu
    apply ((e.below |>.barrier p.toVarying).compare p.toVarying q.toVarying
      (Ioo_subset_Ioc_self ht) ?_).1
    exact fun _ hx => ((e.order hg u).earlier hx.1 (hx.2.trans_le hs.1) hs.2 le_rfl hz hu).le
  push Not at hu
  by_contra! hn
  have hc : ContinuousOn (p.T-q.T) (Icc t r) :=
    (p.Tcont.sub q.Tcont).mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2⟩)
  apply backward ht.2 hc ((sub_neg.mpr hn).trans_le (sub_nonneg.mpr he))
  intro x hx hg
  have hx' : x ∈ Ioo 0 r := ⟨ht.1.trans_le hx.1,hx.2⟩
  have hh : p.T x < q.T x := sub_neg.mp (hg.trans_lt (sub_neg.mpr hn))
  have hv := (q.zmem x (Ioo_subset_Ioc_self hx')).1
  rw [(p.toVarying.gap_deriv q.toVarying hx').deriv]
  apply sub_neg.mpr
  exact lt_of_le_of_lt (e.earlier_velocity hx' hv (hu x hx))
    (sub_lt_sub_right ((div_lt_div_iff_of_pos_right (mul_pos two_pos hv)).mpr hh) _)


theorem Line.affine_test (e : Line p ν) (hg : ν ≤ γ) (hv : excess q ν) (u : Interior q.toWave γ K d)
    (hz : q.z r ≤ p.z r) (he : q.T r ≤ p.T r) (ht : t ∈ Ioo 0 r) (v : Varying t)
    (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) (hT : v.T t = q.T t) :
    q.z t ≤ v.z t := by
  let hb := Ioo_subset_Ioc_self ht
  let w := (q.take hb).toVarying
  let a := (p.take hb).toVarying
  have hle : ν ≤ μ := le_of_not_gt (fun h =>
    (constant.rev (v := v) (w := a) hc (e.take hb).fixed h ⟨ht.1,le_rfl⟩).not_ge
    (hT.le.trans (e.earlier_first hg u hz he ht)))
  by_contra! hn
  have hw : ∀ᶠ x in 𝓝[<] t, v.z x < w.z x := by
    have hs : 𝓝[<] t ≤ 𝓝[Ioc 0 t] t := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht.1) Ioo_subset_Ioc_self))
    exact ((v.zcont t ⟨ht.1,le_rfl⟩).mono_left hs).eventually_lt
      ((w.zcont t ⟨ht.1,le_rfl⟩).mono_left hs) hn
  have hfall : ∃ x ∈ Ioo 0 t, w.z x < v.z x := by
    by_contra! hh
    obtain ⟨x,hx,hxy⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht.1) hw).exists
    exact hT.not_gt (((constant_barrier v hc).compare v w ⟨ht.1,le_rfl⟩ hh).2 ⟨x,hx,hxy⟩)
  obtain ⟨x,hx,hx'⟩ := hfall
  obtain ⟨y,hy,hy',hy''⟩ := v.toCurve.earlier w.toCurve hx hx'
  have hyt := hy.2.trans_lt hx.2
  obtain ⟨b,hb',hgt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hyt) hw).exists
  obtain ⟨c,hc',hc₁,hc₂⟩ := regained v.toCurve w.toCurve hy.1 hb'.1 hb'.2 hy'.le hgt
  have hct : c ∈ Ioo 0 t := ⟨hy.1.trans hc'.1,hc'.2.trans_lt hb'.2⟩
  obtain ⟨j,hj,hj'⟩ := strict_sample w.toCurve v.toCurve le_rfl ⟨hy.1,hyt⟩ (by simp) hy'
  obtain ⟨k,hk,hk'⟩ := strict_sample v.toCurve w.toCurve hy.1.le ⟨hc'.1,hct.2⟩
    (fun _ => ⟨hy'.le,hy''.le⟩) hc₁
  rw [hc _ ⟨hj.1,hj.2.trans_lt hyt⟩] at hj'
  rw [hc _ ⟨hy.1.trans hk.1,hk.2.trans_lt hct.2⟩] at hk'
  have hlast := u.recovery hj.1 (hj.2.trans_lt hk.1) ((hk.2.trans_lt hct.2).trans ht.2) hj' hk'
  have hlow : a.toCurve.Below v.toCurve c := (e.take hb).fixed.le hc hle hct
  have hh : p.toCurve.Below q.toCurve c := ⟨hlow.1.trans hc₁.le,hlow.2.trans hc₂⟩
  have hcr := hct.2.trans ht.2
  apply hz.not_gt (p.toCurve.strong_forward q.toCurve hct.1.le ⟨hcr,le_rfl⟩
    (fun _ => hh) ?_ ?_)
  · exact fun l hl => (e.fixed l ⟨hct.1.trans hl.1,hl.2⟩).le.trans
      ((le_min hg hle).trans (hlast l ⟨hk.2.trans hl.1.le,hl.2⟩))
  obtain ⟨l,hl,hlt⟩ := hv c ⟨hct.1,hcr⟩
  exact ⟨l,hl,((e.fixed l ⟨hct.1.trans hl.1,hl.2⟩).trans_lt hlt).ne⟩

theorem Line.before_affine (e : Line p ν) (hg : ν ≤ γ) (hv : excess q ν) (u : Interior q.toWave γ K d)
    (hz : q.z r ≤ p.z r) (he : q.T r ≤ p.T r) (ht : t ∈ Ioo 0 r) (hT : 0 < q.T t) :
    q.z t ≤ Strip.affineInverse (t,q.T t) := by
  obtain ⟨v,μ,hc,hv',hT⟩ := affine_exists ht.1 hT
  exact (e.affine_test hg hv u hz he ht v hc hT).trans_eq hv'

theorem Line.model_rate (e : Line p ν) (hg : ν ≤ γ) (hv : excess q ν) (u : Interior q.toWave γ K d)
    (he : q.z r ≤ p.z r) (ht : t ∈ Ioo 0 r) (hz : q.z t < zStar t)
    (m : Datum t (q.z t) (q.T t)) (hm : 0 < m.c.coeff.a₁) :
    Closure.Motion.velocity (t,q.z t,q.T t) ≤ deriv q.z t := by
  have h := (m.sign ht.1).1.mpr hz
  let hb := Ioo_subset_Ioc_self ht
  have hu : m.wave.k t ≤ (q.toWave.take hb).k t :=
    match_rate (p := measuredModel m) (q := q.take hb) (e.model_order hg hv u he hb h) (Model.low h)
      ht.1 m.readings.1 m.readings.2.1.le (Model.Wc hm) (q.toWave.take_W_cont ht)
  rwa [Wave.k_take,← (q.toWave.zk ht).deriv,Model.k_end] at hu

end FourCycles.Cubic.Ordinary
