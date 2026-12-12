module

public import FourCycles.CubicSectionRate

@[expose] public section

/-!
# The exterior lies in the open ordinary strip

The affine comparison has a constant input. At the other endpoint
the pole makes the normalized asymmetry rate arbitrarily negative.
Neither comparison requires a pole on the exterior itself.
-/

noncomputable section
namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r t z T γ μ : ℝ} {p : Profile r} {m : Datum t z T}

theorem Model.affine (h : Affine.Hit t z T) :
    ∃ m : Datum t z T, m.poly.d = 0 := by
  obtain ⟨q⟩ := h.1
  have hh : q.c.coeff.a₃ = 0 := q.coeff_eq ▸ h.2
  exact ⟨⟨q,(q.affine_signs hh).1.le,hh.ge⟩,hh⟩

theorem Model.constant_input (h : m.poly.d = 0) :
    ∃ μ : ℝ, ∀ s ∈ Ioo 0 t, m.wave.input s = μ := by
  refine ⟨2/9-m.poly.defect/Real.sqrt (m.poly.s^2)^3,?_⟩
  intro s hs
  have hh := m.poly.shape_pos (m.wave.Umem hs).1
  rw [m.wave.value _ hs]
  change deriv m.poly.W _ = _
  rw [(m.poly.W_deriv hh).deriv,Polynomial.shape,h, mul_zero, zero_mul,add_zero]

theorem Model.pole (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    ∃ m : Datum t z (Strip.Tb t z), m.poly.s = 0 := by
  have h := Strip.ordinary_hits ht hz
  obtain ⟨m⟩ := Datum.exists_iff.mpr ((Strip.allowed ht).mpr (Or.inl ⟨hz,le_rfl,h.2.2.le⟩))
  have hh : m.c.coeff.a₁ = 0 := m.toMatch.coeff_eq ▸ h.2.1.2
  refine ⟨m,?_⟩
  change m.c.coeff.a₁ / _ = 0
  rw [hh,zero_div]

theorem Model.at_pole (ht : 0 < t) (hm : m.poly.s = 0)
    {f : ℝ → ℝ} {v : ℝ} (hf : Tendsto f (𝓝[<] t) (𝓝 v)) :
    ∀ᶠ s in 𝓝[<] t, m.wave.k s < f s := by
  let w := m.wave
  let u := fun s => Real.sqrt (w.U s)
  let a := m.poly.A / (3*Real.sqrt (2/3*m.poly.d))
  have hd := m.poly.regular.resolve_left (by rw [hm]; exact lt_irrefl _)
  have ha : 0 < a := by unfold a; have := m.poly.A_pos; positivity
  have hz := Wave.end_lim ht w.zc
  have hz' := (w.zmem t ⟨ht,le_rfl⟩).1
  have hg : Tendsto w.speed (𝓝[<] t) (𝓝 (w.speed t)) := Wave.end_lim ht (w.pc.add w.nc)
  have hpos := w.speed_pos ⟨ht,le_rfl⟩
  have hu : Tendsto u (𝓝[<] t) (𝓝 0) := by
    simpa only [w.zero, Real.sqrt_zero] using (Wave.end_lim ht w.Uc).sqrt
  have hj : Tendsto (fun s => u s*w.W (w.U s)) (𝓝[<] t) (𝓝 a) :=
    (m.poly.pole hm).comp (w.U_lim ht)
  have h := ((hu.mul (hf.sub (((hz.pow 2).const_sub 1).div_const 2))).add
    (((hz.const_mul 2).mul hj).div hg hpos.ne'))
  simp only [zero_mul,zero_add] at h
  have hl : 0 < 2*w.z t*a/w.speed t := by positivity
  filter_upwards [h.eventually (eventually_gt_nhds hl), Ioo_mem_nhdsLT ht] with s hs hs'
  have hh : 0 < u s := Real.sqrt_pos.mpr (w.Umem hs').1
  have he : 0 < u s*(f s-w.k s) := by
    convert! hs using 1
    dsimp [Wave.k,Wave.J]
    ring
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hh).mp he)

theorem Exterior.distinct (e : Exterior p.toWave γ) (ht : t ∈ Ioc 0 r)
    (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) :
    ∃ s ∈ Ioo 0 t, (p.take ht).z s ≠ v.z s := by
  apply (p.take ht).toCurve.distinct v le_rfl le_rfl
  by_contra! hn
  obtain ⟨x,hx,hxt⟩ := exists_between ht.1
  obtain ⟨y,hxy,hyt⟩ := exists_between hxt
  have h := e.decreasing ⟨hx,hxt.trans_le ht.2⟩ ⟨hx.trans hxy,hyt.trans_le ht.2⟩ hxy
  have hi : p.input x = μ := (hn x ⟨hx,hxt⟩).trans (hc x ⟨hx,hxt⟩)
  have hj : p.input y = μ := (hn y ⟨hx.trans hxy,hyt⟩).trans (hc y ⟨hx.trans hxy,hyt⟩)
  linarith only [hi,hj,h]

theorem Exterior.switch (e : Exterior p.toWave γ) (ht : t ∈ Ioc 0 r)
    (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) : v.Upward (p.take ht).toCurve := by
  intro x y hx hxy hyt hn
  rw [hc _ ⟨hx,hxy.trans hyt⟩] at hn
  rw [hc _ ⟨hx.trans hxy,hyt⟩]
  exact (e.decreasing ⟨hx,(hxy.trans hyt).trans_le ht.2⟩ ⟨hx.trans hxy,hyt.trans_le ht.2⟩ hxy).le.trans hn.le

theorem constant_barrier (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) : v.Barrier :=
  (v.upward_of_mono (fun _ hx _ hy _ => le_of_eq ((hc _ hx).trans (hc _ hy).symm))).barrier v

theorem Exterior.affine (e : Exterior p.toWave γ) (ht : t ∈ Ioc 0 r)
    (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) (hs : v.z t ≤ p.z t) :
    p.T t < v.T t := by
  let w := (p.take ht).toVarying
  have h := v.toCurve.before_switch w.toCurve (e.switch ht v.toCurve hc) ⟨ht.1,le_rfl⟩ hs
  obtain ⟨x,hx,he⟩ := e.distinct ht v.toCurve hc
  exact ((constant_barrier v hc).compare v w ⟨ht.1,le_rfl⟩
    (fun s hs => h _ (Ioo_subset_Ioc_self hs))).2 ⟨x,hx,(h _ (Ioo_subset_Ioc_self hx)).lt_of_ne he.symm⟩

theorem Exterior.strip (e : Exterior p.toWave γ) (ht : t ∈ Ioo 0 r) :
    Strip.Tb t (p.z t) < p.T t ∧ p.T t < Strip.Ta t (p.z t) := by
  let hb := Ioo_subset_Ioc_self ht
  have hz : p.z t ∈ Ioo 0 (zStar t) := ⟨(p.zmem _ hb).1,(e.above hb).1⟩
  constructor
  · obtain ⟨m,hm⟩ := Model.pole ht.1 hz
    have hg := (e.region hb ((m.sign ht.1).1.mpr hz.2)).order (Wave.full m.wave)
    have hf := (p.take hb).toWave.k_lim ht.1 (p.toWave.take_W_cont ht)
    have h := against_rate (p := p.take hb) (q := measuredModel m) hg
      (Profile.low_take hb e.low) ht.1 m.readings.1.symm (Model.at_pole ht.1 hm hf)
    exact m.readings.2.1.symm.trans_lt h
  obtain ⟨m,hm⟩ := Model.affine (Strip.ordinary_hits ht.1 hz).1
  obtain ⟨μ,hμ⟩ := Model.constant_input hm
  exact (e.affine hb m.varying hμ m.readings.1.le).trans_eq m.readings.2.1

theorem Exterior.open_strip (e : Exterior p.toWave γ) (ht : t ∈ Ioo 0 r) :
    Cap.openOrdinary (t,p.z t,p.T t) := by
  have hb := Ioo_subset_Ioc_self ht
  have hT := (e.above hb).2
  have hz : p.z t ∈ Ioo 0 (zStar t) := ⟨(p.zmem _ hb).1,(e.above hb).1⟩
  have h := e.strip ht
  have hv := (Strip.ordinary_inverse ht.1 hT).mp ⟨hz,h.1.le,h.2.le⟩
  refine ⟨hT,hv.1.lt_of_ne ?_,hv.2⟩
  have hh : Strip.Tb t (Strip.zb t (p.T t)) = p.T t := (Strip.inv_spec .pole ht.1 hT).2
  exact fun he => h.1.ne ((congrArg (Strip.Tb t) he.symm).trans hh)

end FourCycles.Cubic.Ordinary
