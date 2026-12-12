module

public import FourCycles.ResponseAlign

@[expose] public section

/-!
# Components of strict velocity-ratio order (Lemma 3.13)

A negative sample on a component is transported to the line determined by
the initial speeds. Under the quarter bound and a strict test on lines,
a component ending in equality must start at the turn.
-/

namespace FourCycles.Response.Order
open Set Filter
open scoped Topology
noncomputable section

namespace Curve
variable {r l b : ℝ} (p q : Curve r)

/-- At a left endpoint of strict order the companions are weakly ordered. -/
theorem left_order (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) : p.a l ≤ q.a l := by
  by_contra! hn
  have ht : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  have hd := ((p.xd ht).sub (q.xd ht)).deriv
  have hh : 0 < deriv (p.x-q.x) l := by rw [hd,he]; linarith
  have hu := eventually_nhdsWithin_sign_eq_of_deriv_pos hh
    (show (p.x-q.x) l = 0 by simp [x,he])
  obtain ⟨s,hs,hv⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hl.2)
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_pos (sub_pos.mpr hs.1),sign_eq_one_iff] at hv
  exact (sub_pos.mp hv).not_ge ((p.x_le q ⟨hl.1.trans hs.1,hs.2.le.trans hb⟩).mpr (hz s hs).le)

theorem negative_sample (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) (hf : q.z b ≤ p.z b) :
    ∃ s ∈ Ioo l b, q.input s < p.input s := by
  by_contra! hn
  have hbelow := p.left_order q hl hb he hz
  obtain ⟨t,hlt,htb⟩ := exists_between hl.2
  apply hf.not_gt (p.terminal_lt q (hl.1.trans hlt) ⟨htb.le,hb⟩ (hz _ ⟨hlt,htb⟩) ?_)
  intro s hs
  exact p.forward q hl.1.le ⟨hlt.trans hs.1,hs.2.trans_le hb⟩ (fun _ => ⟨he.ge,hbelow⟩)
    (fun u hu => hn u ⟨hu.1,hu.2.trans_lt hs.2⟩)

end Curve

namespace Wave
variable {r l b ν : ℝ} (p q : Wave r)

structure Lines : Prop where
  quarter : ∀ x ∈ Ioc 0 (p.U 0), p.S x ≤ 1/4
  mono : MonotoneOn p.S (Ioc 0 (p.U 0))
  line : ∀ {ν i j k a b c : ℝ}, 0 < ν → 0 < i → i < j → j < k → k ≤ q.U 0 →
    0 < a → a < b → b < c → c ≤ p.U 0 →
    j-i = ν*(b-a) → k-j = ν*(c-b) →
    q.S i < p.S a → p.S b ≤ q.S j → p.S c < q.S k

theorem match_speed (hl : l ∈ Ioc 0 r) (he : q.z l = p.z l) (hv : q.speed l = ν*p.speed l) :
    q.p l = ν*p.p l ∧ q.n l = ν*p.n l := by
  have ha := p.speed_pos hl
  have hb := q.speed_pos hl
  rw [p.ratio _ hl,q.ratio _ hl] at he
  change (q.p l-q.n l)/q.speed l = (p.p l-p.n l)/p.speed l at he
  rw [div_eq_div_iff hb.ne' ha.ne',hv] at he
  have hh : q.p l-q.n l = ν*(p.p l-p.n l) :=
    mul_right_cancel₀ ha.ne' (by linarith only [he])
  unfold speed at hv
  constructor <;> linarith only [hh,hv]

theorem force_le (hl : l ∈ Ioo 0 r) (he : q.z l = p.z l) (hv : q.speed l = ν*p.speed l)
    (hν : 0 < ν) (ha : p.toCurve.a l ≤ q.toCurve.a l) : q.W (q.U l) ≤ ν*p.W (p.U l) := by
  have ht := Ioo_subset_Ioc_self hl
  obtain ⟨h₁,h₂⟩ := p.match_speed q ht he hv
  have hp := p.ppos ht
  have hn := (p.speeds _ ht).1
  rw [Curve.a,Curve.a,he] at ha
  have hh : q.σ l ≤ p.σ l := by linarith only [ha]
  rw [q.companion _ hl,p.companion _ hl,h₁,h₂] at hh
  have hf : 0 < (p.p l+p.n l)/(4*(p.p l*p.n l)) := by positivity
  have hk : q.W (q.U l)/ν*((p.p l+p.n l)/(4*(p.p l*p.n l))) ≤
      p.W (p.U l)*((p.p l+p.n l)/(4*(p.p l*p.n l))) := by
    convert! hh using 1 <;> field_simp
  simpa only [mul_comm] using (div_le_iff₀ hν).mp ((mul_le_mul_iff_of_pos_right hf).mp hk)

theorem Lines.component {p q : Wave r} (h : p.Lines q) (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) (hf : q.z b ≤ p.z b) :
    False := by
  have hu : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  have hu' := Ioo_subset_Ioc_self hu
  let ν := q.speed l/p.speed l
  have hν : 0 < ν := div_pos (q.speed_pos hu') (p.speed_pos hu')
  have hv : q.speed l = ν*p.speed l := (div_mul_cancel₀ _ (p.speed_pos hu').ne').symm
  let E : Cut (r := r) := ⟨l,hu,ν,hν⟩
  let I : Cut (r := r) := ⟨l,hu,1,one_pos⟩
  have hmatch : (E.flight p).Match (I.flight q) := by
    obtain ⟨ha,hb⟩ := p.match_speed q hu' he hv
    constructor
    · rw [Cut.p_start,Cut.p_start]; simpa only [E,I,one_mul] using ha.symm
    · rw [Cut.n_start,Cut.n_start]; simpa only [E,I,one_mul] using hb.symm
  have hstart : I.force q 0 ≤ E.force p 0 := by
    have ha := p.toCurve.left_order q.toCurve hl hb he hz
    simpa only [Cut.force,Cut.start,I,E,one_mul] using p.force_le q hu he hv hν ha
  obtain ⟨s,hs,hgap⟩ := p.toCurve.negative_sample q.toCurve hl hb he hz hf
  have hs' : s ∈ Ioo 0 r := ⟨hl.1.trans hs.1,hs.2.trans_le hb⟩
  rw [p.value _ hs',q.value _ hs'] at hgap
  let u := q.U s-q.U l
  have hu₀ : u < 0 :=
    sub_neg.mpr (q.falling (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hs') hs.1)
  have he₀ : p.U s < E.x p u := p.aligned q hl.1 hb hν hv he hz hs
  have hi₀ : I.x q u = q.U s := by simp [Cut.x,I,u]
  have hme : E.x p u ∈ Ioc 0 (p.U 0) :=
    ⟨(p.Umem hs').1.trans he₀,(((E.mono p) hu₀).trans_eq (E.start p)).le.trans (p.Umem hu).2.le⟩
  have hneg : q.S (I.x q u) < p.S (E.x p u) := by
    rw [hi₀]
    exact hgap.trans_le (h.mono (Ioo_subset_Ioc_self (p.Umem hs')) hme he₀.le)
  have hlin (a b : ℝ) : I.x q b-I.x q a = ν*(E.x p b-E.x p a) := by
    simp only [Cut.x,I,E,div_one]
    field_simp
    ring
  have hcross : Excursion.Crossings (E.flight p) (I.flight q) := by
    refine ⟨fun _ ht => (E.fd (Ioc_subset_Icc_self ht)).differentiableAt,
      fun _ ht => (I.fd (Ioc_subset_Icc_self ht)).differentiableAt,?_⟩
    intro x hx heq
    have hm₁ : x ∈ Icc 0 (E.h p) := ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩
    have hm₂ : x ∈ Icc 0 (I.h q) := ⟨hx.1.le,hx.2.trans (min_le_right _ _)⟩
    let f := I.force q-E.force p
    let g := fun y => q.S (I.x q y)-p.S (E.x p y)
    have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt f (g y) y :=
      (I.fd (Icc_subset_Icc_right hm₂.2 hy)).sub (E.fd (Icc_subset_Icc_right hm₁.2 hy))
    obtain ⟨t,ht,hg⟩ := exists_hasDerivAt_eq_slope f g hx.1
      (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)
      (fun _ hy => hd _ (Ioo_subset_Icc_self hy))
    have hpos : p.S (E.x p t) ≤ q.S (I.x q t) := by
      apply sub_nonneg.mp
      change 0 ≤ g t
      rw [hg]
      dsimp only [f,Pi.sub_apply]
      exact div_nonneg (by linarith only [heq,hstart]) (sub_nonneg.mpr hx.1.le)
    rw [(E.fd hm₁).deriv,(I.fd hm₂).deriv]
    exact h.line hν (hi₀.symm ▸ (q.Umem hs').1) ((I.mono q) (hu₀.trans ht.1))
      ((I.mono q) ht.2) (I.inside hm₂).2 hme.1 ((E.mono p) (hu₀.trans ht.1))
      ((E.mono p) ht.2) (E.inside hm₁).2 (hlin u t) (hlin t x) hneg hpos
  have hless := hcross.duration hmatch (by
    intro x hx _ y hy
    have hmem : y ∈ Icc 0 (E.h p) := ⟨(hx.1.trans hy.1).le,hy.2⟩
    rw [(E.fd hmem).deriv]
    exact h.quarter _ (E.inside hmem))
  rw [I.duration,E.duration] at hless
  exact (lt_irrefl l) hless

/-- A final interval of order reaches all the way back to zero. -/
theorem Lines.all {p q : Wave r} (h : p.Lines q) (hr : q.z r ≤ p.z r)
    (he : ∀ᶠ t in 𝓝[<] r, p.z t < q.z t) (hl : l ∈ Ioo 0 r) : p.z l < q.z l := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨t,ht,htr⟩ := exists_between (max_lt hl.2 hx)
  have hlt := (le_max_left l x).trans_lt ht
  have hxt := (le_max_right l x).trans_lt ht
  let f := q.z-p.z
  have hc : ContinuousOn f (Icc l t) := (q.zc.sub p.zc).mono (Icc_subset_Icc hl.1.le htr.le)
  have hp : 0 < f t := sub_pos.mpr (hx' ⟨hxt,htr⟩)
  let S := Icc l t ∩ f ⁻¹' Iic 0
  have hs : IsCompact S := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨u,hu,hm⟩ := hs.exists_isGreatest (show S.Nonempty from ⟨l,⟨le_rfl,hlt.le⟩,sub_nonpos.mpr hn⟩)
  have hu' : u ∈ Ioo 0 r := ⟨hl.1.trans_le hu.1.1,hu.1.2.trans_lt htr⟩
  have heq : q.z u = p.z u := by
    obtain ⟨a,ha,hz⟩ := intermediate_value_Icc hu.1.2
      (hc.mono (Icc_subset_Icc_left hu.1.1)) ⟨hu.2,hp.le⟩
    have ha' : a ≤ u := hm ⟨⟨hu.1.1.trans ha.1,ha.2⟩,hz.le⟩
    rw [le_antisymm ha' ha.1] at hz
    exact sub_eq_zero.mp hz
  apply h.component hu' le_rfl heq _ hr
  intro s hset
  rcases le_or_gt s t with hst|hts
  · by_contra! hs
    exact hset.1.not_ge (hm ⟨⟨hu.1.1.trans hset.1.le,hst⟩,sub_nonpos.mpr hs⟩)
  · exact hx' ⟨hxt.trans hts,hset.2⟩

end Wave
end
end FourCycles.Response.Order
