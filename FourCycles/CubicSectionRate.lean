module

public import FourCycles.CubicStar

@[expose] public section

/-!
# Rates at a transverse end section

The model excursion is defined only up to the matched section.
Continuity from the left suffices for the derivative test and for
the strict test at a tangency.
-/

noncomputable section
namespace FourCycles.Response.Order.Wave

open Set Filter
open scoped Topology

variable {r t : ℝ} (v : Wave r)

def J (t : ℝ) := v.W (v.U t) / v.speed t
def k (t : ℝ) := (1-v.z t^2)/2 - 2*v.z t*v.J t

def kk (t : ℝ) := -v.z t*v.k t - 2*v.k t*v.J t +
  2*v.z t*((1-v.z t^2)*v.S (v.U t)/4 + v.J t^2)

theorem speed_d (ht : t ∈ Ioo 0 r) : HasDerivAt v.speed (v.W (v.U t)) t := by
  apply ((v.pd _ ht).add (v.nd _ ht)).congr_deriv
  have h := v.speed_pos (Ioo_subset_Ioc_self ht)
  unfold speed at h
  field_simp
  ring

theorem Jd (ht : t ∈ Ioo 0 r) :
    HasDerivAt v.J (-(1-v.z t^2)*v.S (v.U t)/4-v.J t^2) t := by
  have h := v.speed_pos (Ioo_subset_Ioc_self ht)
  have hd := (v.slope _ (Ioo_subset_Ioc_self (v.Umem ht))).comp t (v.Ud' ht)
  apply (hd.div (v.speed_d ht) h.ne').congr_deriv
  unfold J
  dsimp
  field_simp

theorem zk (ht : t ∈ Ioo 0 r) : HasDerivAt v.z (v.k t) t := by
  apply (v.zd _ ht).congr_deriv
  have hp := v.ppos (Ioo_subset_Ioc_self ht)
  have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
  rw [k,J,speed,v.companion _ ht,v.ratio _ (Ioo_subset_Ioc_self ht)]
  field_simp
  ring

theorem kd (ht : t ∈ Ioo 0 r) : HasDerivAt v.k (v.kk t) t := by
  have h := v.zk ht
  apply ((((h.pow 2).const_sub 1).div_const 2).sub ((h.const_mul 2).mul (v.Jd ht))).congr_deriv
  unfold kk
  dsimp
  ring

theorem k_take (ht : t ∈ Ioc 0 r) (x : ℝ) : (v.take ht).k x = v.k x := by
  unfold k J
  change (1-v.z x^2)/2-2*v.z x*(v.W (v.U x-v.U t+v.U t)/v.speed x) = _
  rw [sub_add_cancel]

theorem end_lim {f : ℝ → ℝ} (hr : 0 < r) (h : ContinuousOn f (Icc 0 r)) :
    Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
  (h r ⟨hr.le,le_rfl⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Icc_self)))

theorem U_lim (hr : 0 < r) : Tendsto v.U (𝓝[<] r) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨v.zero ▸ end_lim hr v.Uc,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  exact (v.Umem ht).1

theorem J_lim (hr : 0 < r) (hw : ContinuousAt v.W 0) : Tendsto v.J (𝓝[<] r) (𝓝 (v.J r)) := by
  have hs : Tendsto v.speed (𝓝[<] r) (𝓝 (v.speed r)) := end_lim hr (v.pc.add v.nc)
  exact ((v.zero.symm ▸ hw).tendsto.comp (end_lim hr v.Uc)).div hs (v.speed_pos ⟨hr,le_rfl⟩).ne'

theorem k_lim (hr : 0 < r) (hw : ContinuousAt v.W 0) : Tendsto v.k (𝓝[<] r) (𝓝 (v.k r)) := by
  have hz := end_lim hr v.zc
  exact (((hz.pow 2).const_sub 1).div_const 2).sub ((hz.const_mul 2).mul (v.J_lim hr hw))

theorem kk_lim (hr : 0 < r) (hw : ContinuousAt v.W 0) (hs : ContinuousAt v.S 0) :
    Tendsto v.kk (𝓝[<] r) (𝓝 (v.kk r)) := by
  have hz := end_lim hr v.zc
  have hj := v.J_lim hr hw
  have hk := v.k_lim hr hw
  have hg : Tendsto (v.S ∘ v.U) (𝓝[<] r) (𝓝 (v.S (v.U r))) :=
    (v.zero.symm ▸ hs).tendsto.comp (end_lim hr v.Uc)
  exact ((hz.neg.mul hk).sub ((hk.const_mul 2).mul hj)).add
    ((hz.const_mul 2).mul (((((hz.pow 2).const_sub 1).mul hg).div_const 4).add (hj.pow 2)))

theorem take_W_cont (ht : t ∈ Ioo 0 r) : ContinuousAt (v.take (Ioo_subset_Ioc_self ht)).W 0 := by
  have h := (v.slope _ (Ioo_subset_Ioc_self (v.Umem ht))).continuousAt
  exact h.comp_of_eq (continuousAt_id.add_const (v.U t)) (zero_add _)

theorem take_S_cont (ht : t ∈ Ioo 0 r) (hs : ContinuousAt v.S (v.U t)) :
    ContinuousAt (v.take (Ioo_subset_Ioc_self ht)).S 0 :=
  hs.comp_of_eq (continuousAt_id.add_const (v.U t)) (zero_add _)

/-- If a gap increases strictly just before a common endpoint,
it is strictly negative there. -/
theorem end_order {f g : ℝ → ℝ} (hf : Tendsto f (𝓝[<] r) (𝓝 (f r)))
    (hg : Tendsto g (𝓝[<] r) (𝓝 (g r))) (he : f r = g r)
    (h : ∀ᶠ x in 𝓝[<] r, 0 < deriv (f-g) x) : ∀ᶠ x in 𝓝[<] r, f x < g x := by
  obtain ⟨s,hs,hm⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have hl : ContinuousWithinAt (f-g) (Iio r) r := hf.sub hg
  have hc : ContinuousWithinAt (f-g) (Iic r) r := by
    rw [←Iio_insert]
    exact hl.insert
  have hu : StrictMonoOn (f-g) (Ioc s r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · intro x hx
      rcases hx.2.eq_or_lt with rfl | hx'
      · exact hc.mono Ioc_subset_Iic_self
      exact (differentiableAt_of_deriv_ne_zero (hm ⟨hx.1,hx'⟩).ne').continuousAt.continuousWithinAt
    rw [interior_Ioc]
    exact hm
  filter_upwards [Ioo_mem_nhdsLT hs] with x hx
  have hh := hu (Ioo_subset_Ioc_self hx) ⟨hs,le_rfl⟩ hx.2
  exact sub_neg.mp (lt_of_lt_of_eq hh (sub_eq_zero.mpr he))

end FourCycles.Response.Order.Wave

namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r t z T γ K d : ℝ} {p q : Profile r} {m : Datum t z T}

theorem against_rate (h : p.toWave.NoComponent q.toWave) (hl : p.low) (hr : 0 < r)
    (he : p.z r = q.z r) (hu : ∀ᶠ x in 𝓝[<] r, q.toWave.k x < p.toWave.k x) :
    q.T r < p.T r := by
  have hf := Wave.end_order (Wave.end_lim hr p.zc) (Wave.end_lim hr q.zc) he (by
    filter_upwards [Ioo_mem_nhdsLT hr,hu] with x hx hg
    rw [((p.toWave.zk hx).sub (q.toWave.zk hx)).deriv]
    exact sub_pos.mpr hg)
  have hg (t : ℝ) (ht : t ∈ Ioo 0 r) : p.z t < q.z t := h.all le_rfl he.ge hf ht
  obtain ⟨x,hx,hx'⟩ := exists_between hr
  exact ((Profile.below hl |>.barrier p.toVarying).compare p.toVarying q.toVarying
    ⟨hr,le_rfl⟩ (fun s hs => (hg s hs).le)).2 ⟨x,⟨hx,hx'⟩,hg x ⟨hx,hx'⟩⟩

theorem match_rate (h : p.toWave.NoComponent q.toWave) (hl : p.low) (hr : 0 < r)
    (he : p.z r = q.z r) (hT : p.T r ≤ q.T r)
    (hp : ContinuousAt p.W 0) (hq : ContinuousAt q.W 0) :
    p.toWave.k r ≤ q.toWave.k r := by
  by_contra! hn
  exact hT.not_gt (against_rate h hl hr he ((q.toWave.k_lim hr hq).eventually_lt (p.toWave.k_lim hr hp) hn))

theorem tangent_rate (h : p.toWave.NoComponent q.toWave) (hl : p.low) (hr : 0 < r)
    (he : p.z r = q.z r) (hT : p.T r ≤ q.T r)
    (hp : ContinuousAt p.W 0) (hq : ContinuousAt q.W 0)
    (hps : ContinuousAt p.S 0) (hqs : ContinuousAt q.S 0)
    (hs : p.toWave.J r = q.toWave.J r → p.S 0 < q.S 0) :
    p.toWave.k r < q.toWave.k r := by
  rcases (match_rate h hl hr he hT hp hq).lt_or_eq with hu|hu
  · exact hu
  have hz := p.zmem r ⟨hr,le_rfl⟩
  have hj : p.toWave.J r = q.toWave.J r := by
    apply mul_left_cancel₀ hz.1.ne'
    rw [Wave.k,Wave.k, ← he] at hu
    linarith only [hu]
  have hv : p.toWave.kk r < q.toWave.kk r := by
    have hb : 0 < 1-p.z r^2 := by nlinarith only [hz.1,hz.2]
    rw [Wave.kk,Wave.kk,p.zero,q.zero,← he,← hu,← hj]
    linarith only [mul_pos (mul_pos hz.1 hb) (sub_pos.mpr (hs hj))]
  have hh := (p.toWave.kk_lim hr hp hps).eventually_lt (q.toWave.kk_lim hr hq hqs) hv
  have hk := Wave.end_order (q.toWave.k_lim hr hq) (p.toWave.k_lim hr hp) hu.symm (by
    filter_upwards [Ioo_mem_nhdsLT hr,hh] with x hx hg
    rw [((q.toWave.kd hx).sub (p.toWave.kd hx)).deriv]
    exact sub_pos.mpr hg)
  exact (hT.not_gt (against_rate h hl hr he hk)).elim

theorem Model.Wc (hm : 0 < m.c.coeff.a₁) : ContinuousAt m.wave.W 0 :=
  (m.poly.W_deriv (m.regular_shape hm)).continuousAt

theorem Model.Sc (hm : 0 < m.c.coeff.a₁) : ContinuousAt m.wave.S 0 := by
  have hh : Continuous m.poly.shape := by unfold Polynomial.shape; fun_prop
  have he : m.wave.S =ᶠ[𝓝 0] fun x => 2/9-m.poly.defect/Real.sqrt (m.poly.shape x)^3 :=
    (hh.continuousAt.eventually_const_lt (m.regular_shape hm)).mono (fun _ hx => (m.poly.W_deriv hx).deriv)
  have hp := Real.sqrt_pos.mpr (m.regular_shape hm)
  have hc : ContinuousAt (fun x => 2/9-m.poly.defect/Real.sqrt (m.poly.shape x)^3) 0 := by
    fun_prop (disch := positivity)
  exact hc.congr_of_eventuallyEq he

theorem Model.k_end (m : Datum t z T) : m.wave.k t = Closure.Motion.velocity (t,z,T) := by
  rw [Wave.k,Wave.J,m.wave.zero,m.end_rate]
  ring

theorem Exterior.model_tangent (e : Exterior p.toWave γ) (ht : t ∈ Ioo 0 r)
    (h : 0 < m.poly.defect) (hm : 0 < m.c.coeff.a₁) (hz : p.z t = m.wave.z t)
    (hw : (p.take (Ioo_subset_Ioc_self ht)).toWave.J t = m.wave.J t) :
    (p.take (Ioo_subset_Ioc_self ht)).S 0 < m.wave.S 0 := by
  let v := p.toWave
  let w := m.wave
  let hb := Ioo_subset_Ioc_self ht
  let ν := w.speed t/v.speed t
  have hv := v.speed_pos hb
  have hh := w.speed_pos ⟨ht.1,le_rfl⟩
  have hν : 0 < ν := div_pos hh hv
  have hu : w.speed t = ν*v.speed t := (div_mul_cancel₀ _ hv.ne').symm
  let C : Wave.Cut (r := r) := ⟨t,ht,ν,hν⟩
  have he : (C.flight v).Match m.flight := by
    obtain ⟨hp,hn⟩ := (v.take hb).match_speed w ⟨ht.1,le_rfl⟩ hz.symm hu
    constructor
    · rw [Wave.Cut.p_start,m.speeds.1]
      exact hp.symm.trans m.endpoints.1
    · rw [Wave.Cut.n_start,m.speeds.2]
      exact hn.symm.trans m.endpoints.2
  have hW : m.poly.W 0 = C.force v 0 := by
    rw [Wave.J,Wave.J,(p.take hb).zero,w.zero] at hw
    change v.W (0+v.U t)/v.speed t = m.poly.W 0/w.speed t at hw
    rw [zero_add,div_eq_div_iff hv.ne' hh.ne',hu] at hw
    rw [Wave.Cut.force,Wave.Cut.start]
    change m.poly.W 0 = ν*v.W (v.U t)
    apply mul_right_cancel₀ hv.ne'
    linarith only [hw]
  by_contra! hn
  change w.S 0 ≤ v.S (0+v.U t) at hn
  rw [zero_add] at hn
  have hlin (x y : ℝ) : y-x = ν*(C.x v y-C.x v x) := by
    simp only [Wave.Cut.x,C]
    field_simp
    ring
  have hshape (x : ℝ) (hx : 0 ≤ x) : 0 < m.poly.shape x := by
    rcases hx.eq_or_lt with rfl|hx
    · exact m.regular_shape hm
    exact m.poly.shape_pos hx
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt m.poly.W (w.S x) x :=
    (m.poly.W_deriv (hshape x hx)).differentiableAt.hasDerivAt
  have hc : Excursion.Crossings (C.flight v) m.flight := by
    refine ⟨fun _ hx => (C.fd (Ioc_subset_Icc_self hx)).differentiableAt,
      fun _ hx => (hf _ hx.1.le).differentiableAt,?_⟩
    intro x hx heq
    have hx' : x ∈ Icc 0 (C.h v) := ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩
    let f := m.poly.W-C.force v
    let g := fun y => w.S y-v.S (C.x v y)
    have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt f (g y) y :=
      (hf y hy.1).sub (C.fd (Icc_subset_Icc_right hx'.2 hy))
    obtain ⟨y,hy,hg⟩ := exists_hasDerivAt_eq_slope f g hx.1
      (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)
      (fun _ hy => hd _ (Ioo_subset_Icc_self hy))
    have hpos : v.S (C.x v y) ≤ w.S y := by
      apply sub_nonneg.mp
      change 0 ≤ g y
      rw [hg]
      dsimp only [f,Pi.sub_apply]
      rw [heq,hW]; simp
    rw [(C.fd hx').deriv,(hf _ hx.1.le).deriv]
    exact e.model_line h hν le_rfl (m.regular_shape hm) hy.1 hy.2
      ((C.inside (v := v) ⟨le_rfl,(C.hpos v).le⟩).1) ((C.mono v) hy.1)
      ((C.mono v) hy.2) (C.inside hx').2 (hlin 0 y) (hlin y x)
      (by rwa [C.start]) hpos
  have hless := hc.duration he (by
    intro x hx _ y hy
    have hi : y ∈ Icc 0 (C.h v) := ⟨(hx.1.trans hy.1).le,hy.2⟩
    rw [(C.fd hi).deriv]
    exact e.low _ (C.inside hi))
  rw [m.duration,C.duration] at hless
  exact lt_irrefl t hless

theorem Exterior.model_rate (e : Exterior p.toWave γ) (ht : t ∈ Ioo 0 r)
    (m : Datum t (p.z t) (p.T t)) (hm : 0 < m.c.coeff.a₁) :
    deriv p.z t < Closure.Motion.velocity (t,p.z t,p.T t) := by
  have h := (m.sign ht.1).1.mpr (e.above (Ioo_subset_Ioc_self ht)).1
  let hb := Ioo_subset_Ioc_self ht
  have hu : (p.take hb).toWave.k t < m.wave.k t :=
    tangent_rate (p := p.take hb) (q := measuredModel m)
      ((e.region hb h).order (Wave.full m.wave)) (Profile.low_take hb e.low)
      ht.1 m.readings.1.symm m.readings.2.1.ge (p.toWave.take_W_cont ht) (Model.Wc hm)
      (p.toWave.take_S_cont ht (differentiableAt_of_deriv_ne_zero
        (e.rising _ (Ioo_subset_Ioc_self (p.toWave.Umem ht))).ne').continuousAt)
      (Model.Sc hm) (e.model_tangent ht h hm m.readings.1.symm)
  change (p.toWave.take hb).k t < _ at hu
  rwa [Wave.k_take,← (p.toWave.zk ht).deriv,Model.k_end] at hu

theorem Interior.model_rate (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (he : q.z r ≤ p.z r) (ht : t ∈ Ioo 0 r) (hz : q.z t < zStar t)
    (m : Datum t (q.z t) (q.T t)) (hm : 0 < m.c.coeff.a₁) :
    Closure.Motion.velocity (t,q.z t,q.T t) ≤ deriv q.z t := by
  have h := (m.sign ht.1).1.mpr hz
  let hb := Ioo_subset_Ioc_self ht
  have hu : m.wave.k t ≤ (q.toWave.take hb).k t :=
    match_rate (p := measuredModel m) (q := q.take hb) (u.model_order e he hb h) (Model.low h)
      ht.1 m.readings.1 m.readings.2.1.le (Model.Wc hm) (q.toWave.take_W_cont ht)
  rwa [Wave.k_take,← (q.toWave.zk ht).deriv,Model.k_end] at hu

end FourCycles.Cubic.Ordinary
