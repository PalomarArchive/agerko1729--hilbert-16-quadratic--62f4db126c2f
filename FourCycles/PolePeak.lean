module

public import FourCycles.PoleMirror
public import FourCycles.ObliqueMix
public import FourCycles.CubicPeak

@[expose] public section

/-! # The interior force in the reflected direction (§12.7) -/
namespace FourCycles.DoubleParams
open Set Filter Response.Order Cubic.Reflected
open scoped Topology
noncomputable section

variable {p : DoubleParams} {r : ℝ} {v : Wave r} {Z : ℝ → ℝ}

theorem Readings.peak (g : p.Readings v Z) (hp : p.regular)
    (hc : (p.poleMix.scale (-1)).valid)
    (hne : ∀ t ∈ Ioc 0 (v.U 0), ∀ᶠ u in 𝓝 t, p.PoleReading Z v.S u)
    (he : ∀ t ∈ Ioc 0 (v.U 0), p.gapScale < Z t)
    (h₀ : 0 < v.U 0) (hw : ∀ x ∈ Ioo 0 (v.U 0), 0 < v.W x) {γ : ℝ} (hγ : p.γ ≤ γ)
    (hs : ∃ s ∈ Ioc 0 (v.U 0), ∀ x ∈ Ioc 0 s, v.S x ≤ γ) :
    ∃ K d, Right v γ K d := by
  let c := p.poleMix.scale (-1)
  have hv' (t : ℝ) : c.value t = -p.poleMix.value t := by simp [c,PoleBasis.Mix.scale_value]
  have h₁' (t : ℝ) : c.first t = -p.poleMix.first t := by simp [c,PoleBasis.Mix.scale_first]
  have h₂' (t : ℝ) : c.second t = -p.poleMix.second t := by simp [c,PoleBasis.Mix.scale_second]
  have ratepos (t : ℝ) (ht : t ∈ Ioc 0 (v.U 0)) :=
    (p.rate_sign hp (g.read t ht).pos).2.mpr (he t ht)
  have hm : StrictMonoOn Z (Ioc 0 (v.U 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun x hx => (g.read x hx).coord.continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(g.read x hx').coord.deriv]
    exact one_div_pos.mpr (ratepos x hx')
  apply right_of_falling h₀ hw (fun x hx => PoleReading.smooth hp (hne x hx)) hs
  intro x hx hS hd y hy
  have hmem : y ∈ Ioc 0 (v.U 0) := ⟨hx.1.trans hy.1,hy.2⟩
  rw [(g.read x hx).first.deriv,← h₁',div_le_iff₀ (ratepos x hx),zero_mul] at hd
  rw [(g.read x hx).slope.eq_of_nhds] at hS
  have hh := c.descending_of_nonneg hc (he x hx)
    (show 0 ≤ c.value (Z x) by rw [hv']; linarith) hd
  obtain ⟨h₁,h₂⟩ := c.downstream hc (he x hx) hh (hm hx hmem hy.1)
  constructor
  · rw [(g.read y hmem).first.deriv,←h₁']
    exact div_neg_of_neg_of_pos h₂ (ratepos y hmem)
  intro hs'
  obtain ⟨t,ht,heq⟩ := PoleReading.mirror_power hp (hne y hmem) hs'
  have hv := c.valley hc (he y hmem) ⟨h₁.le,h₂.le⟩
  rw [heq,←h₁',←h₂']
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos ht)
  unfold PoleBasis.P
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (by linarith) hv).trans_le (by positivity))

namespace PoleCoordinate

variable {s : Response.Side p.chart} {B E T : ℝ} {M τ : ℝ → ℝ}

private theorem pole_negative (hp : p.regular) (hV : p.V < 0) :
    ∀ᶠ y in 𝓝 p.K, y < p.K → p.slope y ≤ p.γ := by
  let f := fun y => (y-p.K)^2*(p.L+p.U*p.b 1 y)+p.V*(p.q*y+p.k*p.K)
  have hn := (sub_pos.mpr hp.1).ne'
  have hc : ContinuousAt f p.K := by
    unfold f DoubleParams.b
    fun_prop (disch := positivity)
  have hm : f p.K = p.V*p.K := by unfold f k; ring
  have he : f p.K < 0 := hm.symm ▸ mul_neg_of_neg_of_pos hV (zero_lt_one.trans hp.1)
  filter_upwards [eventually_gt_nhds hp.1,hc.eventually_lt continuousAt_const he] with y hy hl hy'
  have ht := (sub_neg.mpr hy').ne
  have hw : (y-p.K)^2*p.B y = f y := by
    unfold DoubleParams.B f
    simp only [DoubleParams.b]
    field_simp
  have hb : p.B y < 0 := neg_of_mul_neg_right (hw.symm ▸ hl) (sq_nonneg _)
  have ha : p.A y < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hy) (sub_neg.mpr hy')
  unfold DoubleParams.slope
  linarith only [mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (sq_nonneg y) ha.le) hb.le]

namespace Band
variable (b : Band s B) (d : s.Data M τ E T) (ht : T < B)

theorem inner_mirror (hV : p.V < 0) (hM : (p.poleMix.scale (-1)).valid) (hs : s.e < 0)
    (hR : ∀ x ∈ Ioo 0 T, 0 < p.R (s.y x))
    (hm : s.m=p.K) (hr : r=τ E) {γ : ℝ} (hγ : p.γ ≤ γ) :
    ∃ K q, Cubic.Reflected.Right (b.wave d ht hr) γ K q := by
  have hi := b.wave_top d ht hr
  have hu := b.top d ht
  have row (x : ℝ) (hx : x ∈ Ioc 0 (height s d.v.h)) : 1 < b.Y x ∧ b.Y x < p.K := by
    obtain ⟨h₁,h₂⟩ := b.row ⟨hx.1,hx.2.trans_lt hu.2⟩
    exact ⟨h₁,sub_neg.mp (neg_of_mul_pos_left h₂ hs.le)⟩
  have hw : ∀ x ∈ Ioo 0 ((b.wave d ht hr).U 0), 0 < (b.wave d ht hr).W x := by
    rw [hi]
    intro x hx
    have hy := row x (Ioo_subset_Ioc_self hx)
    change 0 < -p.D (b.Y x)
    have hm' := b.rev.interior ⟨hx.1,hx.2.trans hu.2⟩
    have hz : b.rev.x x < T := by
      by_contra! hn
      have hv := b.mono.monotoneOn (show d.v.h ∈ Icc 0 B from ⟨d.v.pos.le,(d.height.trans_lt ht).le⟩)
        (Ioo_subset_Icc_self hm') (d.height.le.trans hn)
      rw [b.rev.right x ⟨hx.1.le,(hx.2.trans hu.2).le⟩] at hv
      exact hx.2.not_ge hv
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans hy.1))
      (div_neg_of_pos_of_neg (hR _ ⟨hm'.1,hz⟩)
        (mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr hy.2))))
  apply (b.readings d ht hr).peak b.reg hM (fun _ hx => b.open_readings d ht hr hx) _
    (hi.symm ▸ hu.1) hw hγ
  · have h₀ : b.Y 0 = p.K := by
      change s.y (b.rev.x 0) = _
      have he := b.rev.left 0 ⟨le_rfl,b.span.le⟩
      rw [origin] at he
      rw [he]
      simpa [Response.Side.y] using hm
    have hc : ContinuousWithinAt b.Y (Icc 0 (height s B)) 0 :=
      ((yd s _).continuousAt.comp_continuousWithinAt
        (b.rev.cont 0 ⟨le_rfl,(hu.1.trans hu.2).le⟩))
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), b.Y t < p.K → p.slope (b.Y t) ≤ p.γ := by
      have hi' := hc.tendsto
      rw [h₀] at hi'
      exact (hi'.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT (hu.1.trans hu.2)))).eventually
        (pole_negative b.reg hV)
    obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨u,hu₀,hu'⟩ := exists_between (lt_min hv hu.1)
    refine ⟨u,⟨hu₀,hi.symm ▸ (lt_min_iff.mp hu').2.le⟩,?_⟩
    intro x hx
    exact (hsub ⟨hx.1,hx.2.trans_lt (lt_min_iff.mp hu').1⟩
      (row x ⟨hx.1,hx.2.trans (lt_min_iff.mp hu').2.le⟩).2).trans hγ
  · intro x hx
    rw [hi] at hx
    have he := row x hx
    exact one_div_lt_one_div_of_lt (sub_pos.mpr he.1) (sub_lt_sub_right he.2 1)

end Band

theorem lower_reflected (hp : p.regular) (hV : p.V < 0) (hM : (p.poleMix.scale (-1)).valid)
    (d : (Response.lowerSide p.chart p.K).Data M τ E T) (hm : T < p.K-1)
    (hR : ∀ x ∈ Ioo (p.K-T) p.K, 0 < p.R x)
    {μ : ℝ} (hμ : p.γ ≤ μ) (hr : r=τ E) :
    ∃ f : d.v.Folding, ∃ K q, Right (d.wave f hr) μ K q := by
  obtain ⟨B,hb,hB⟩ := exists_between hm
  have h := inner_band hp ((d.v.pos.trans_eq d.height).trans hb) hB
  refine ⟨h.fold d hb,h.inner_mirror d hb hV hM (by norm_num [Response.lowerSide]) ?_ rfl hr hμ⟩
  intro x hx
  apply hR
  change p.K+(-1)*x ∈ Ioo (p.K-T) p.K
  constructor <;> linarith [hx.1,hx.2]

end PoleCoordinate
end
end FourCycles.DoubleParams
