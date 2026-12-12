module

public import FourCycles.MiddleSource

@[expose] public section

/-!
# A response switch up to the force zero (§6)

Beyond the marked force zero the two signed forces have opposite
signs. In that portion the log speed ratio compares their motions
directly. Only the positive-force portion needs a slope switch.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams
open Response.Order

variable {r b : ℝ}

structure MarkedSwitch (i e : Varying r) : Prop where
  low : e.low
  ep : ∀ t ∈ Ioo 0 r, 0 < e.σ t
  forward : ∀ s t, 0 < s → s < t → t < r → i.σ s ≤ 0 → i.σ t ≤ 0
  before : ∀ s t, 0 < s → s < t → t < r → 0 < i.σ t → e.input s ≤ i.input s → e.input t < i.input t

namespace MarkedSwitch
variable {i e : Varying r} (w : MarkedSwitch i e)

def lratio (z : ℝ) := Real.log (1+z)-Real.log (1-z)

theorem lmono : StrictMonoOn lratio (Ioo 0 1) := by
  intro x hx y hy hxy
  unfold lratio
  have he := Real.log_lt_log (show 0 < 1+x by linarith only [hx.1]) (show 1+x < 1+y by linarith)
  have hi := Real.log_lt_log (sub_pos.mpr hy.2) (sub_lt_sub_left hxy 1)
  linarith

theorem lc (p : Curve r) : ContinuousOn (lratio ∘ p.z) (Ioc 0 r) := by
  intro t ht
  have hz := p.zmem t ht
  exact ((continuousWithinAt_const.add (p.zcont _ ht)).log (by change 1+p.z t ≠ 0; linarith only [hz.1])).sub
    ((continuousWithinAt_const.sub (p.zcont _ ht)).log (sub_pos.mpr hz.2).ne')

theorem ld (p : Curve r) {t : ℝ} (ht : t ∈ Ioo 0 r) :
    HasDerivAt (lratio ∘ p.z) (1-4*p.z t*p.σ t) t := by
  have hz := p.zmem t (Ioo_subset_Ioc_self ht)
  have hp : 0 < 1+p.z t := by linarith only [hz.1]
  have hn := sub_pos.mpr hz.2
  have hd := p.zd _ ht
  exact (((hd.const_add 1).log hp.ne').sub ((hd.const_sub 1).log hn.ne')).congr_deriv (by
    field_simp
    ring)

include w

theorem negative {t : ℝ} (ht : t ∈ Ioo 0 r) (hσ : i.σ t ≤ 0) (hz : i.z r=e.z r) :
    i.z t < e.z t := by
  let g := (lratio ∘ i.z)-(lratio ∘ e.z)
  have hm : StrictMonoOn g (Icc t r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (((lc i.toCurve).sub (lc e.toCurve)).mono
      (fun x hx => ⟨ht.1.trans_le hx.1,hx.2⟩))
    rw [interior_Icc]
    intro s hs
    have hv : s ∈ Ioo 0 r := ⟨ht.1.trans hs.1,hs.2⟩
    have hu := Ioo_subset_Ioc_self hv
    change 0 < deriv ((lratio ∘ i.z)-(lratio ∘ e.z)) s
    rw [((ld i.toCurve hv).sub (ld e.toCurve hv)).deriv]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (i.zmem s hu).1.le (w.forward t s ht.1 hs.1 hs.2 hσ),
      mul_pos (e.zmem s hu).1 (w.ep _ hv)]
  have he := hm ⟨le_rfl,ht.2.le⟩ ⟨ht.2.le,le_rfl⟩ ht.2
  change lratio (i.z t)-lratio (e.z t) < lratio (i.z r)-lratio (e.z r) at he
  rw [hz,sub_self,sub_neg] at he
  exact (lmono.lt_iff_lt (i.zmem _ (Ioo_subset_Ioc_self ht)) (e.zmem _ (Ioo_subset_Ioc_self ht))).mp he

theorem ordered (hz : i.z r=e.z r) : ∀ t ∈ Ioc 0 r, i.z t ≤ e.z t := by
  intro t ht
  by_contra! hn
  have ht' : t ∈ Ioo 0 r := ⟨ht.1,ht.2.lt_of_ne (fun h => (h ▸ hn).ne hz.symm)⟩
  obtain ⟨s,hs,h₁,h₂⟩ := i.toCurve.earlier e.toCurve ht' hn
  have hs' : s ∈ Ioo 0 r := ⟨hs.1,hs.2.trans_lt ht'.2⟩
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ Ioc 0 s, e.input v < i.input v := by
    by_contra! he
    exact h₁.not_ge (i.toCurve.forward e.toCurve le_rfl hs' (by simp) he).1
  let f := i.z-e.z
  have hc : ContinuousOn f (Icc s r) :=
    (i.zcont.sub e.zcont).mono (fun x hx => ⟨hs.1.trans_le hx.1,hx.2⟩)
  have hc' : IsCompact (Icc s r ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hr : r ∈ Icc s r ∩ f ⁻¹' Iic 0 := ⟨⟨hs'.2.le,le_rfl⟩,sub_nonpos.mpr hz.le⟩
  obtain ⟨b,⟨hb,hbad⟩,hmin⟩ := hc'.exists_isMinOn ⟨r,hr⟩ continuous_id.continuousOn
  have hgood (u : ℝ) (hu : u ∈ Ioo s b) : e.input u ≤ i.input u := by
    have hσ : 0 < i.σ u := by
      by_contra! h
      have hlt := w.negative ⟨hs.1.trans hu.1,hu.2.trans_le hb.2⟩ h hz
      exact hu.2.not_ge (hmin (a := u) ⟨⟨hu.1.le,hu.2.le.trans hb.2⟩,sub_nonpos.mpr hlt.le⟩)
    exact (w.before _ _ hv.1 (hv.2.trans_lt hu.1) (hu.2.trans_le hb.2) hσ hv'.le).le
  have h := e.toCurve.terminal_lt i.toCurve hs.1 hb h₁ (fun u hu =>
    e.toCurve.forward i.toCurve hs.1.le ⟨hu.1,hu.2.trans_le hb.2⟩ (fun _ => ⟨h₁.le,h₂.le⟩)
      (fun a ha => hgood a ⟨ha.1,ha.2.trans_lt hu.2⟩))
  exact h.not_ge (sub_nonpos.mp hbad)

theorem compare (hr : 0<r) (hz : i.z r=e.z r) : e.T r < i.T r := by
  by_cases hi : ∀ t ∈ Ioo 0 r, 0 < i.σ t
  · apply SourceInput.compare e i hr rfl _ hz
    exact ⟨w.low,fun s t hs hst ht => w.before _ _ hs hst ht (hi t ⟨hs.trans hst,ht⟩)⟩
  push Not at hi
  obtain ⟨t,ht,hσ⟩ := hi
  exact SourceInput.compare_order e i hr w.low (w.ordered hz) ⟨t,ht,w.negative ht hσ hz⟩

end MarkedSwitch

theorem marked_compare {i : Varying b} {e : Varying r} (h : r=b) (hr : 0<r)
    (he : e.low) (ha : ∀ t ∈ Ioo 0 r, 0 < e.σ t)
    (hf : ∀ s t, 0 < s → s < t → t < r → i.σ s ≤ 0 → i.σ t ≤ 0)
    (hm : ∀ s t, 0 < s → s < t → t < r → 0 < i.σ t → e.input s ≤ i.input s → e.input t < i.input t)
    (hz : i.z r=e.z r) : e.T r < i.T r := by
  subst b
  exact (MarkedSwitch.mk he ha hf hm).compare hr hz

theorem sigma_force {c : Perko.Chart} {s : Response.Side c} {M τ : ℝ → ℝ} {E h t : ℝ}
    (d : s.Data M τ E h) (ht : t ∈ Ioo 0 (τ E)) (hy : 0<d.y t) :
    0 < d.curve.σ t ↔ s.e*c.R (d.y t) < 0 := by
  have hh := d.v.damping _ (Ioo_subset_Ioc_self (d.v.X_interior ht))
  obtain ⟨hn,hpn⟩ := d.v.velocities (Ioo_subset_Ioc_self ht)
  have hp := hn.trans hpn
  have hw := sq_pos_of_ne_zero (s.weight_ne (d.y t))
  have he : d.curve.σ t =
      (s.weight (d.y t)^2/d.y t/d.v.a (d.v.X t)*(d.v.p t+d.v.n t)/(4*(d.v.p t*d.v.n t))) *
      (-(s.e*c.R (d.y t))) := by
    change d.v.σ t=_
    rw [Response.Traversal.σ,Response.Traversal.force,d.force]
    unfold Response.Side.b Response.Side.Data.y
    ring
  rw [he,mul_pos_iff_of_pos_left (by positivity),neg_pos]

end FourCycles.DoubleParams
