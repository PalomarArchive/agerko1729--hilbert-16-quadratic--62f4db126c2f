module

public import FourCycles.ResponseOrder

@[expose] public section

/-! # Forward comparison at the turn and at regular times -/

namespace FourCycles.Response.Order
open Filter Set
open scoped Topology
noncomputable section

variable {r b t l : ℝ}

private def gap (p q : ℝ → ℝ) := Function.update (fun t => p t-q t) 0 0

private theorem gap_eq (p q : ℝ → ℝ) (ht : 0 < t) : gap p q t = p t-q t :=
  Function.update_of_ne ht.ne' _ _

private theorem gap_deriv {f g : ℝ → ℝ} {d e : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f d t) (hg : HasDerivAt g e t) : HasDerivAt (gap f g) (d-e) t := by
  apply (hf.sub hg).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact gap_eq f g hs

private theorem gap_cont {f g u : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Ioc 0 b))
    (hg : ContinuousOn g (Ioc 0 b))
    (fp : Tendsto (fun t => f t-u t) (𝓝[>] 0) (𝓝 c))
    (gp : Tendsto (fun t => g t-u t) (𝓝[>] 0) (𝓝 c)) : ContinuousOn (gap f g) (Icc 0 b) := by
  apply extend (hf.sub hg)
  simpa only [sub_sub_sub_cancel_right,sub_self] using! fp.sub gp

namespace Curve
variable (p q : Curve r)

def Below (t : ℝ) : Prop := p.z t ≤ q.z t ∧ p.a t ≤ q.a t

theorem x_le (ht : t ∈ Ioc 0 r) : p.x t ≤ q.x t ↔ p.z t ≤ q.z t :=
  Xmono.le_iff_le (p.zmem t ht) (q.zmem t ht)

theorem forward (hl : 0 ≤ l) (hb : b ∈ Ioo l r) (hs : 0 < l → p.Below q l)
    (hi : ∀ t ∈ Ioc l b, p.input t ≤ q.input t) : p.Below q b := by
  have bpos := hl.trans_lt hb.1
  have hr := bpos.trans hb.2
  have hL : Icc l b ⊆ Icc 0 b := Icc_subset_Icc_left hl
  have hD : Ioc 0 b ⊆ Ioo 0 r := fun _ h => ⟨h.1,h.2.trans_lt hb.2⟩
  have hI : Ioc l b ⊆ Ioc 0 b := Ioc_subset_Ioc_left hl
  let f := gap q.x p.x
  let g := gap q.a p.a
  have hc (v : Curve r) : ContinuousOn v.x (Ioc 0 b) :=
    fun _ h => (v.xd (hD h)).continuousAt.continuousWithinAt
  have hd (v : Curve r) : ContinuousOn v.a (Ioc 0 b) :=
    fun _ h => (v.ad (hD h)).continuousAt.continuousWithinAt
  have hm (v : Curve r) :
      Tendsto (fun t => v.a t-(-(1/t))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_neg_eq_add] using v.a_lim
  have hfc : ContinuousOn f (Icc l b) := (gap_cont (hc q) (hc p) (q.x_lim hr) (p.x_lim hr)).mono hL
  have hgc : ContinuousOn g (Icc l b) := (gap_cont (hd q) (hd p) (hm q) (hm p)).mono hL
  have hstart : 0 ≤ f l ∧ 0 ≤ g l := by
    rcases hl.eq_or_lt with he | hp
    · simp [f,g,gap,← he]
    have ht : l ∈ Ioc 0 r := ⟨hp,(hb.1.trans hb.2).le⟩
    simpa only [f,g,gap_eq _ _ hp,sub_nonneg,p.x_le q ht] using! hs hp
  obtain ⟨K,hK,hv⟩ := p.bounds hb.2
  let C := 32*(K+1)^2+8*(K+1)+1
  have hC : 1 ≤ C := by unfold C; nlinarith
  have hf : inward l b C f g := by
    intro t ht hn he
    have h := hD (hI ht)
    have ht' := Ioo_subset_Ioc_self h
    refine ⟨_,gap_deriv h.1 (q.xd h) (p.xd h),?_⟩
    have hv' := mul_le_mul_of_nonpos_right hC hn.le
    simp only [f,g,gap_eq _ _ h.1] at hn he hv' ⊢
    have hz := (q.x_le p ht').mp (sub_nonpos.mp hn.le)
    have hh := Hanti.antitoneOn (q.zmem t ht') (p.zmem t ht') hz
    linarith only [hh,he,hv']
  have hg : inward l b C g f := by
    intro t ht hn he
    have h := hD (hI ht)
    have ht' := Ioo_subset_Ioc_self h
    refine ⟨_,gap_deriv h.1 (q.ad h) (p.ad h),?_⟩
    simp only [f,g,gap_eq _ _ h.1,C] at hn he ⊢
    have hh := hv t (hI ht)
    rw [← p.V_eq (t := t)] at hh
    have hw := M_comparison (q.zmem t ht') (p.zmem t ht') hK hh.1 hh.2 (sub_nonpos.mp hn.le) he
    linarith only [hw,hi t ht]
  have h := pair_nonneg hb.1.le hfc hgc hstart.1 hstart.2 hf hg
  simpa only [f,g,gap_eq _ _ bpos,sub_nonneg,p.x_le q ⟨bpos,hb.2.le⟩,Below] using h

end Curve
end
end FourCycles.Response.Order
