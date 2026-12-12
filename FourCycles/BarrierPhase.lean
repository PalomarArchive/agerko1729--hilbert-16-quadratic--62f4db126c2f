module

public import FourCycles.ResponseQuarter
public import FourCycles.AffineDivided

@[expose] public section

/-! # Nonnegative force in the first-variation barrier (Lemma 3.12) -/

namespace FourCycles.Response.Order.Varying
open Real Set Filter Affine
open scoped Topology
noncomputable section
variable {r b : ℝ} (p : Varying r)

/-- This includes slopes below 1/4, and slopes increasing only in the upper range. -/
def Upward : Prop :=
  ∀ s t, 0 < s → s < t → t < r → ∀ a : ℝ, 1/4 ≤ a → a < p.input s → a ≤ p.input t

theorem upward_of_mono (h : MonotoneOn p.input (Ioo 0 r)) : p.Upward :=
  fun _ _ hl hlt ht _ _ ha =>
    ha.le.trans (h ⟨hl,hlt.trans ht⟩ ⟨hl.trans hlt,ht⟩ hlt.le)

theorem Upward.small (h : p.Upward) (hb : b ∈ Ioc 0 r) (hz : p.z b ≤ Z 0 b) : D 0 b ≤ p.T b := by
  have hm : p.toCurve.Upward (Affine.star r).toCurve :=
    fun s t hs hst ht => h s t hs hst ht (lam 0) (by simp [lam])
  have hw := p.toCurve.before_switch (Affine.star r).toCurve hm hb hz
  exact p.above_star hb (fun t ht => hw t (Ioo_subset_Ioc_self ht))

/-- Use the single comparator reaching phase π exactly at b.
No continuous choice of a matching intermediate slope is needed. -/
theorem Upward.positive (h : p.Upward) (hb : b ∈ Ioo 0 r) (hv : 0 ≤ p.σ b) : 0 ≤ p.T b := by
  let k := π/b
  have hk : 0 < k := div_pos pi_pos hb.1
  have he : k*b = π := div_mul_cancel₀ _ hb.1.ne'
  have hd : d k b = 0 := by simp [d,hk.ne',he]
  let q := model k hk.le he.le
  let u := p.take hb.2.le
  have hm : u.toCurve.Upward q.toCurve := fun s t hs hst ht =>
    h s t hs hst (ht.trans hb.2) (lam k) (by unfold lam; nlinarith [sq_nonneg k])
  have hq : q.σ b = 0 := by change S k b = 0; simp [S,hd]
  have hz := q.zmem b ⟨hb.1,le_rfl⟩
  have hcont : ContinuousAt q.toCurve.a b :=
    (S_deriv hb.1 hz).continuousAt.neg.sub ((jd hz.1).continuousAt.comp (Zd k hb.1).continuousAt)
  have hl (t : ℝ) (ht : t ∈ Ioo 0 b) : u.z t ≤ q.z t := by
    by_contra! hn
    have hh := u.toCurve.after_switch q.toCurve hm ht hn
    have hz' := (hh b ⟨ht.2.le,le_rfl⟩).1
    have hu : ContinuousAt u.toCurve.a b := (p.toCurve.ad hb).continuousAt
    have hlim : q.toCurve.a b ≤ u.toCurve.a b := by
      apply le_of_tendsto_of_tendsto (b := 𝓝[<] b) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (hu.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      exact (hh s (Ioo_subset_Icc_self hs)).2 hs.2
    have hj := jmono hz (u.zmem b ⟨hb.1,le_rfl⟩) hz'
    change -q.σ b-j (q.z b) ≤ -p.σ b-j (u.z b) at hlim
    linarith
  have hh : q.T b ≤ u.T b :=
    u.above_reference q ⟨hb.1,le_rfl⟩ (fun t ht =>
      phase_compare hk.le ht.1 ((mul_lt_mul_of_pos_left ht.2 hk).trans_eq he)
        (u.zmem t (Ioo_subset_Ioc_self ht)) (hl t ht))
  change D k b ≤ p.T b at hh
  simpa only [D,hd,mul_zero,zero_div] using hh

end
end FourCycles.Response.Order.Varying
