module

public import FourCycles.NegativeContact
public import FourCycles.ObliqueNeutral

@[expose] public section

/-! # Necessary conditions in the large negative chart (Lemma 10.3) -/

namespace FourCycles
open Set
noncomputable section

theorem Oblique.UpperMean.Pair.contact_size {a b : ℝ} (h : Oblique.UpperMean.Pair a b)
    (ha : 0 < a) {ℓ U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (he : h.gap ℓ U V h.x = 0) (hd : deriv (h.gap ℓ U V) h.x ≤ 0) :
    b < (2*a-1)/5 ∧ V*(b*(a-b)/(1+b)) < ℓ-U*(b*(a-b)/(a+1)) := by
  obtain ⟨hb,hr,hc⟩ := h.at_gap_pos ha hU hV he hd
  have hx := h.hx
  have hb' := hx.trans h.hxb
  have ht : h.x ∈ Ioc 0 h.x := ⟨h.hx,le_rfl⟩
  have hi : b < h.i h.x := lt_add_of_pos_right b (h.pos h.x ht)
  have hv : h.T₁ h.x < b-h.x := by
    apply (div_lt_iff₀ (h.D_pos ha ht)).mpr
    unfold Oblique.UpperMean.Pair.D Oblique.UpperMean.Pair.N
    linarith only [mul_lt_mul_of_pos_right (show b-h.x < h.i h.x by linarith)
      (Oblique.UpperMean.S_pos a (hb'.trans hi))]
  have hw := (div_lt_iff₀ (by positivity : 0 < a+1)).mp (hr.trans hv)
  have h₁ : b*(a-b)/(1+b) < b*(b-h.x)/h.x := by
    apply (div_lt_div_iff₀ (by positivity) hx).mpr
    linarith only [mul_lt_mul_of_pos_left hw hb']
  exact ⟨hb,(mul_lt_mul_of_pos_left h₁ hV).trans hc⟩

namespace DoubleParams

def gapScale (p : DoubleParams) := 1/(p.K-1)
def gapDelta (p : DoubleParams) := p.L/p.k-p.U*(p.gapScale*(-p.q-p.gapScale)/(1-p.q))
def gapBounds (p : DoubleParams) : Prop :=
  p.gapScale < (-2*p.q-1)/5 ∧ p.V*(p.gapScale*(-p.q-p.gapScale)/(1+p.gapScale)) < p.gapDelta

variable {p : DoubleParams}

theorem necessary_gap (hp : p.regular) (hl : p.largeNegative) (w : p.UpperContact 1) :
    p.gapBounds := by
  have ha : 0 < -p.q := by linarith [hl.2.1]
  have hb : 0 < p.gapScale := one_div_pos.mpr (sub_pos.mpr hp.1)
  obtain ⟨s,_,_,he,hd⟩ := Oblique.UpperMean.contact_pair_pos p hp ha (neg_neg _).symm
    hb (Oblique.UpperMean.posn_inv _).symm w
  simp only [one_mul] at he hd
  obtain ⟨h₁,h₂⟩ := s.contact_size ha hl.2.2.2.2.1 hl.2.2.2.2.2 he hd
  rw [show -p.q+1=1-p.q by ring] at h₂
  exact ⟨by linarith,h₂⟩

theorem upper_source_gap (hp : p.regular) (hl : p.largeNegative) (hf : p.upperSource) :
    p.gapBounds := by
  obtain ⟨a,ha,htr,hnum⟩ := hf
  obtain ⟨Γ,hΓ⟩ := Perko.Chart.strong_mark hnum
  have he := p.trace_at_zero hp a hΓ.2.1
  have hA : p.A a.2 < 0 := neg_pos.mp (he ▸ mul_pos htr ha)
  have hm : a.2 < p.K := by
    by_contra! hn
    exact hA.not_ge (mul_nonneg (by linarith [hp.1]) (sub_nonneg.mpr hn))
  by_contra! hn
  have hu : (p.field.nest a).Subsingleton := by
    apply p.unique_of_sign hp ha (-1)
    intro g _
    rw [neg_one_mul,neg_pos]
    by_contra! h
    obtain ⟨w,_,_⟩ := g.contact_of_source hp hl hm h
    exact hn (necessary_gap hp hl w)
  have ht := (hnum.trans (p.field.hyperbolic_count a)).trans (encard_le_one_iff_subsingleton.mpr hu)
  norm_num at ht

end DoubleParams

def LargeSinkTest : Prop :=
  ∀ p : DoubleParams, p.regular → p.largeNegative → p.gapBounds → ¬ p.upperSource

theorem negative_sink_of_large (h : LargeSinkTest) {p : Params} (hp : Saddle.NegativeSink p) :
    ¬ p.four := by
  intro hf
  obtain ⟨v,hv,hl,hm⟩ := negative_transfer hp hf
  exact h v hv hl (DoubleParams.upper_source_gap hv hl hm) hm

end
end FourCycles
