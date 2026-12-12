module

public import FourCycles.ResponseSector
public import FourCycles.BarrierPhase

@[expose] public section

/-!
# First-variation barrier (Lemma 3.12)

On open time, the sign of the force is the sign of σ. When σ is
nonnegative a comparison at phase π applies. At any other point where
the barrier could fail, the differential inequality is strict.
This argument does not require that the negative-force set be an interval.
-/

namespace FourCycles.Response.Order.Varying
open Set Filter Affine
open scoped Topology
noncomputable section
variable {r t b : ℝ} (p : Varying r)

def value (t : ℝ) := p.T t+K t (p.z t)

theorem value_deriv (ht : t ∈ Ioo 0 r) :
    HasDerivAt p.value (velocity t (p.T t) (p.z t)+Kt t (p.z t)+
      Kz t (p.z t)*((1-(p.z t)^2)*(1/2-2*p.z t*p.σ t))) t := by
  apply ((p.Td t ht).add (Kd (hasDerivAt_id t) (p.zd t ht)
    (p.zmem t (Ioo_subset_Ioc_self ht)))).congr_deriv
  dsimp [velocity]; ring

theorem Upward.region (h : p.Upward) (ht : t ∈ Ioo 0 r) (hv : p.value t ≤ 0) :
    high t (p.z t) ∧ p.σ t < 0 := by
  have hu := Ioo_subset_Ioc_self ht
  have hz := p.zmem t hu
  have he : Z 0 t ≤ p.z t := by
    by_contra! hn
    unfold value at hv
    linarith [bracket ht.1 hz,h.small p hu hn.le]
  have hg := (star_high ht.1).increases (star_mem ht.1).1 hz.2 he
  refine ⟨hg,?_⟩
  by_contra! hn
  have h₀ := h.positive p ht hn
  have hp := hg.Bz_pos hz
  have hq := hz.1
  exact hv.not_gt (by unfold value K; positivity)

theorem Upward.defect (h : p.Upward) (ht : t ∈ Ioo 0 r) (hv : p.value t ≤ 0) :
    p.value t/(2*p.z t) < deriv p.value t := by
  have hz := p.zmem t (Ioo_subset_Ioc_self ht)
  obtain ⟨hg,hs⟩ := h.region p ht hv
  have h₀ := hz.1
  have h₁ : 0 < 1-(p.z t)^2 := by nlinarith [hz.2]
  have hd := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (hg.Kz_pos hz) h₁) h₀) hs
  rw [(p.value_deriv ht).deriv]
  unfold value velocity
  rw [add_div]
  linarith only [hg.defect_pos hz,hd]

theorem Upward.start (h : p.Upward) (hb : b ∈ Ioo 0 r) :
    ∃ l ∈ Ioo 0 b, 0 < p.value l := by
  have hs := p.σlim.eventually (eventually_gt_nhds (show (-1:ℝ)<0 by norm_num))
  obtain ⟨l,hl,hv⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hb.1 zero_lt_one)) hs).exists
  have h₁ := hl.2.trans_le (min_le_left _ _)
  have h₂ := hl.2.trans_le (min_le_right _ _)
  have hp : 1 < 1/l := (lt_div_iff₀ hl.1).mpr (by linarith)
  refine ⟨l,⟨hl.1,h₁⟩,lt_of_not_ge (fun hn => ?_)⟩
  have ht := (h.region p ⟨hl.1,h₁.trans hb.2⟩ hn).2
  linarith

theorem Upward.nonneg (h : p.Upward) (hb : b ∈ Ioo 0 r) : 0 ≤ p.value b := by
  obtain ⟨l,hl,hv⟩ := h.start p hb
  have hm : Icc l b ⊆ Ioo 0 r := fun t ht => ⟨hl.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
  have hc : ContinuousOn p.value (Icc l b) :=
    fun t ht => (p.value_deriv (hm ht)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl.2.le)
    (p.zcont.mono (hm.trans Ioo_subset_Ioc_self))
  have hz := (p.zmem s (Ioo_subset_Ioc_self (hm hs))).1
  have hw : inward l b (1/(2*p.z s)) p.value p.value := by
    intro t ht hn _
    have hu := hm (Ioc_subset_Icc_self ht)
    have hh : 1/(2*p.z t) ≤ 1/(2*p.z s) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (hmin (Ioc_subset_Icc_self ht)) (by norm_num))
    refine ⟨_,(p.value_deriv hu).differentiableAt.hasDerivAt,?_⟩
    apply (mul_le_mul_of_nonpos_right hh hn.le).trans
    rw [one_div_mul_eq_div]
    exact (h.defect p hu hn.le).le
  exact (pair_nonneg hl.2.le hc hc hv.le hv.le hw hw).1

theorem Upward.strict (h : p.Upward) (hb : b ∈ Ioo 0 r) : 0 < p.value b := by
  rcases (h.nonneg p hb).eq_or_lt with he | hh
  · have hp := h.defect p hb he.ge
    rw [← he,zero_div] at hp
    obtain ⟨t,ht,hd⟩ := left_lower (p.value_deriv hb).differentiableAt.hasDerivAt hp hb.1
    exact ((h.nonneg p ⟨ht.1,ht.2.trans hb.2⟩).not_gt (hd.trans_eq he.symm)).elim
  exact hh

theorem Upward.barrier (h : p.Upward) : p.Barrier := by
  intro t ht
  have hv := Ioo_subset_Ioc_self ht
  have hz := p.zmem t hv
  have hs : Ico (p.z t) 1 ⊆ Ioo 0 1 := fun _ h => ⟨hz.1.trans_le h.1,h.2⟩
  rcases le_total (p.z t) (Z 0 t) with he | he
  · exact (p.of_above_star hv (h.small p hv he)).mono hs
  have hg := (star_high ht.1).increases (star_mem ht.1).1 hz.2 he
  apply decreasing t (p.T t) (convex_Ico _ _) hs
  intro y hy
  exact lt_of_lt_of_le (h.strict p ht) (add_le_add_right
    ((hg.K_increasing hz).monotoneOn ⟨le_rfl,hz.2⟩ hy hy.1) _)

/-- The strict comparison extends to equal terminal speeds. -/
theorem first_variation (q : Varying r) (h : p.Upward) (hb : b ∈ Ioc 0 r)
    (hz : ∀ t ∈ Ioo 0 b, p.z t ≤ q.z t) :
    q.T b ≤ p.T b ∧ ((∃ t ∈ Ioo 0 b, p.z t < q.z t) → q.T b < p.T b) :=
  (h.barrier p).compare p q hb hz

end
end FourCycles.Response.Order.Varying
