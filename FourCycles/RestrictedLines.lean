module

public import FourCycles.ResponseComponent
public import FourCycles.ResponseQuarter

@[expose] public section

/-!
# Dilation near a singular section

For the interior path, the test on affine lines need only hold
above a specified row. Below that row we compare both inputs
with the same constant, continuing the tested path as far as
its own terminal section.
-/

namespace FourCycles.Response.Order.Wave

open Set Filter
open scoped Topology

noncomputable section

variable {r b l : ℝ} {p q : Wave r}

/-- A restricted test on lines, valid above the cutoff K. The
test includes tangency at its first point. -/
structure Region (p q : Wave r) (K : ℝ) : Prop where
  quarter : ∀ x ∈ Ioc 0 (p.U 0), p.S x ≤ 1/4
  mono : MonotoneOn p.S (Ioc 0 (p.U 0))
  line : ∀ {ν i j k a b c : ℝ}, 0 < ν → 0 < i → K ≤ i → i < j → j < k → k ≤ q.U 0 →
    0 < a → a < b → b < c → c ≤ p.U 0 →
    j-i = ν*(b-a) → k-j = ν*(c-b) →
    q.S i ≤ p.S a → p.S b ≤ q.S j → p.S c < q.S k

variable {K ν u : ℝ}

theorem Region.exclude (h : p.Region q K) (hu : l ∈ Ioo 0 r)
    (he : q.z l = p.z l) (ha : p.toCurve.a l ≤ q.toCurve.a l)
    (hν : 0 < ν) (hv : q.speed l = ν*p.speed l)
    (hu₀ : u ≤ 0) (hq : 0 < q.U l+u) (hk : K ≤ q.U l+u)
    (hp : 0 < p.U l+u/ν) (hd : q.S (q.U l+u) ≤ p.S (p.U l+u/ν)) : False := by
  have hu' := Ioo_subset_Ioc_self hu
  let E : Cut (r := r) := ⟨l,hu,ν,hν⟩
  let I : Cut (r := r) := ⟨l,hu,1,one_pos⟩
  have hmatch : (E.flight p).Match (I.flight q) := by
    obtain ⟨ha,hb⟩ := p.match_speed q hu' he hv
    constructor
    · rw [Cut.p_start,Cut.p_start]; simpa only [E,I,one_mul] using ha.symm
    · rw [Cut.n_start,Cut.n_start]; simpa only [E,I,one_mul] using hb.symm
  have hstart : I.force q 0 ≤ E.force p 0 := by
    simpa only [Cut.force,Cut.start,I,E,one_mul] using p.force_le q hu he hv hν ha
  have hi₀ : I.x q u = q.U l+u := by simp [Cut.x,I]
  have hneg : q.S (I.x q u) ≤ p.S (E.x p u) := by rw [hi₀]; exact hd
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
    exact h.line hν (hi₀.symm ▸ hq) (hi₀.symm ▸ hk) ((I.mono q) (hu₀.trans_lt ht.1))
      ((I.mono q) ht.2) (I.inside hm₂).2 hp ((E.mono p) (hu₀.trans_lt ht.1))
      ((E.mono p) ht.2) (E.inside hm₁).2 (hlin u t) (hlin t x) hneg hpos
  have hless := hcross.duration hmatch (by
    intro x hx _ y hy
    have hmem : y ∈ Icc 0 (E.h p) := ⟨(hx.1.trans hy.1).le,hy.2⟩
    rw [(E.fd hmem).deriv]
    exact h.quarter _ (E.inside hmem))
  rw [I.duration,E.duration] at hless
  exact (lt_irrefl l) hless

/-- Below the cutoff the input dominates a constant reference.
The reference cannot lie below the tested response there. -/
structure Guide (q : Wave r) (K : ℝ) where
  μ : ℝ
  model : Curve r
  level : ∀ t ∈ Ioo 0 r, model.input t = μ
  floor : ∀ t ∈ Ioo 0 r, q.U t ≤ K → μ ≤ q.input t
  at_cut : ∀ t ∈ Ioo 0 r, q.U t = K → q.input t = μ
  away : ∀ t ∈ Ioo 0 r, q.U t ≤ K → ¬ model.Below q.toCurve t

def full (q : Wave r) : Guide q 0 where
  μ := 1/4
  model := (Affine.star r).toCurve
  level := by intro t _; change Affine.lam 0 = _; simp [Affine.lam]
  floor := fun _ ht hk => ((q.Umem ht).1.not_ge hk).elim
  at_cut := fun _ ht hk => ((q.Umem ht).1.ne' hk).elim
  away := fun _ ht hk => ((q.Umem ht).1.not_ge hk).elim

namespace Region

variable (h : p.Region q K) (g : Guide q K)

include h in
theorem input_anti : AntitoneOn p.input (Ioo 0 r) := by
  intro s hs t ht hst
  rw [p.value _ hs,p.value _ ht]
  exact h.mono (Ioo_subset_Ioc_self (p.Umem ht)) (Ioo_subset_Ioc_self (p.Umem hs))
    (p.falling.antitoneOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst)

include h g in
theorem lower (hl : l ∈ Ioo 0 r) (he : q.z l = p.z l) (ha : p.toCurve.a l ≤ q.toCurve.a l)
    (hk : q.U l ≤ K) : p.input l < g.μ := by
  by_contra! hn
  have hu := g.model.forward p.toCurve le_rfl hl (by simp) (by
    intro t ht
    have ht' : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_lt hl.2⟩
    rw [g.level t ht']
    exact hn.trans (h.input_anti ht' hl ht.2))
  exact g.away _ hl hk ⟨hu.1.trans_eq he.symm,hu.2.trans ha⟩

include h g in
theorem sample (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) (hf : q.z b ≤ p.z b) :
    ∃ t ∈ Ioo l b, K ≤ q.U t ∧ q.input t < p.input t := by
  obtain ⟨s,hs,hh⟩ := p.toCurve.negative_sample q.toCurve hl hb he hz hf
  rcases le_or_gt K (q.U s) with hk | hk
  · exact ⟨s,hs,hk,hh⟩
  have ht : s ∈ Ioo 0 r := ⟨hl.1.trans hs.1,hs.2.trans_le hb⟩
  have hu : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  have hm := (g.floor _ ht hk.le).trans_lt hh
  have hstart : K < q.U l := by
    by_contra! hn
    have hv := h.lower g hu he (p.toCurve.left_order q.toCurve hl hb he hz) hn
    exact hv.not_ge ((hm.trans_le (h.input_anti hu ht hs.1.le)).le)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hs.1.le
    (q.Uc.mono (Icc_subset_Icc hl.1.le ht.2.le)) ⟨hk.le,hstart.le⟩
  have hx' : x ∈ Ioo l b := ⟨hx.1.lt_of_ne (by rintro rfl;exact hstart.ne' he),hx.2.trans_lt hs.2⟩
  have hr : x ∈ Ioo 0 r := ⟨hl.1.trans hx'.1,hx'.2.trans_le hb⟩
  refine ⟨x,hx',he.ge,?_⟩
  rw [g.at_cut x hr he]
  exact hm.trans_le (h.input_anti hr ht hx.2)

include h g in
theorem component (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) (hf : q.z b ≤ p.z b) : False := by
  have ht : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  have hu := Ioo_subset_Ioc_self ht
  let ν := q.speed l / p.speed l
  have hν : 0 < ν := div_pos (q.speed_pos hu) (p.speed_pos hu)
  have hv : q.speed l = ν*p.speed l := (div_mul_cancel₀ _ (p.speed_pos hu).ne').symm
  obtain ⟨s,hs,hK,hgap⟩ := h.sample g hl hb he hz hf
  have hi : s ∈ Ioo 0 r := ⟨hl.1.trans hs.1,hs.2.trans_le hb⟩
  rw [p.value _ hi,q.value _ hi] at hgap
  let u := q.U s-q.U l
  have hu₀ : u < 0 := sub_neg.mpr (q.falling (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hs.1)
  have ha : p.U s < p.U l+u/ν := p.aligned q hl.1 hb hν hv he hz hs
  have hh : p.U l+u/ν ∈ Ioc 0 (p.U 0) :=
    ⟨(p.Umem hi).1.trans ha,by linarith only [(p.Umem ht).2,div_neg_of_neg_of_pos hu₀ hν]⟩
  have heq : q.U l+u = q.U s := by unfold u; ring
  have hneg := hgap.trans_le (h.mono (Ioo_subset_Ioc_self (p.Umem hi)) hh ha.le)
  exact h.exclude ht he (p.toCurve.left_order q.toCurve hl hb he hz) hν hv hu₀.le
    (heq.symm ▸ (q.Umem hi).1) (heq.symm ▸ hK) hh.1 (heq.symm ▸ hneg.le)

include h g in
/-- At an open match of ratios and companions the slope of the
second force is strictly larger. -/
theorem slopes (ht : l ∈ Ioo 0 r) (he : q.z l = p.z l)
    (ha : p.toCurve.a l ≤ q.toCurve.a l) : p.input l < q.input l := by
  rcases le_or_gt (q.U l) K with hk | hk
  · exact (h.lower g ht he ha hk).trans_le (g.floor _ ht hk)
  by_contra! hn
  rw [p.value _ ht,q.value _ ht] at hn
  have hu := Ioo_subset_Ioc_self ht
  let ν := q.speed l / p.speed l
  have hν : 0 < ν := div_pos (q.speed_pos hu) (p.speed_pos hu)
  have hv : q.speed l = ν*p.speed l := (div_mul_cancel₀ _ (p.speed_pos hu).ne').symm
  exact h.exclude ht he ha hν hv (u := 0) le_rfl (by simpa using (q.Umem ht).1)
    (by simpa using hk.le) (by simpa using (p.Umem ht).1) (by simpa using hn)

end Region

/-- No interior positive component can start at equality. -/
def NoComponent (p q : Wave r) : Prop :=
  ∀ l b : ℝ, l ∈ Ioo 0 b → b ≤ r → q.z l = p.z l →
    (∀ s ∈ Ioo l b, p.z s < q.z s) → q.z b ≤ p.z b → False

theorem Region.order (h : p.Region q K) (g : Guide q K) : NoComponent p q :=
  fun _ _ hl hb he hz hf => h.component g hl hb he hz hf

theorem Lines.order (h : p.Lines q) : NoComponent p q :=
  fun _ _ hl hb he hz hf => h.component hl hb he hz hf

theorem NoComponent.earlier (h : NoComponent p q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (htb : t < b) (hb : b ≤ r) (he : q.z b ≤ p.z b) (ht : p.z t < q.z t) :
    p.z s < q.z s := by
  by_contra! hn
  let f := q.z-p.z
  have hc : ContinuousOn f (Icc s b) := (q.zc.sub p.zc).mono (Icc_subset_Icc hs.le hb)
  have hp : 0 < f t := sub_pos.mpr ht
  let S := Icc s t ∩ f ⁻¹' Iic 0
  let T := Icc t b ∩ f ⁻¹' Iic 0
  have hS : IsCompact S := (hc.mono (Icc_subset_Icc_right htb.le)).lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc 0
  have hT : IsCompact T := (hc.mono (Icc_subset_Icc_left hst.le)).lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc 0
  obtain ⟨l,hl,hm⟩ := hS.exists_isGreatest (show S.Nonempty from ⟨s,⟨le_rfl,hst.le⟩,sub_nonpos.mpr hn⟩)
  obtain ⟨u,hu,hi⟩ := hT.exists_isLeast (show T.Nonempty from ⟨b,⟨htb.le,le_rfl⟩,sub_nonpos.mpr he⟩)
  have hl' : l < t := hl.1.2.lt_of_ne (by rintro rfl;exact hp.not_ge hl.2)
  have heq : q.z l = p.z l := by
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hl'.le
      (hc.mono (Icc_subset_Icc hl.1.1 htb.le)) ⟨hl.2,hp.le⟩
    have hx' : x ≤ l := hm ⟨⟨hl.1.1.trans hx.1,hx.2⟩,hz.le⟩
    rw [le_antisymm hx' hx.1] at hz
    exact sub_eq_zero.mp hz
  apply h l u ⟨hs.trans_le hl.1.1,hl'.trans_le hu.1.1⟩ (hu.1.2.trans hb) heq _ (sub_nonpos.mp hu.2)
  intro x hx
  by_contra! hneg
  rcases le_total x t with h₁|h₂
  · exact hx.1.not_ge (hm ⟨⟨hl.1.1.trans hx.1.le,h₁⟩,sub_nonpos.mpr hneg⟩)
  · exact hx.2.not_ge (hi ⟨⟨h₂,hx.2.le.trans hu.1.2⟩,sub_nonpos.mpr hneg⟩)

theorem NoComponent.all (h : NoComponent p q) (hb : b ≤ r) (he : q.z b ≤ p.z b)
    (hz : ∀ᶠ t in 𝓝[<] b, p.z t < q.z t) {s} (hs : s ∈ Ioo 0 b) : p.z s < q.z s := by
  obtain ⟨t,ht,hz⟩ := ((show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo s b from Ioo_mem_nhdsLT hs.2).and hz).exists
  exact h.earlier hs.1 ht.1 ht.2 hb he hz

private theorem derivative_left {f : ℝ → ℝ} {b : ℝ} (hd : deriv f b < 0)
    (hf : f b = 0) : ∀ᶠ t in 𝓝[<] b, 0 < f t := by
  have h := eventually_nhdsWithin_sign_eq_of_deriv_neg hd hf
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hb
  rw [sign_pos (sub_pos.mpr (show t < b from hb)),sign_eq_one_iff] at ht
  exact ht

private theorem second_left {f : ℝ → ℝ} {b : ℝ} (hc : ContinuousAt f b)
    (hd : 0 < deriv (deriv f) b) (h₀ : deriv f b = 0) (hf : f b = 0) :
    ∀ᶠ t in 𝓝[<] b, 0 < f t := by
  have h := eventually_nhdsWithin_sign_eq_of_deriv_pos hd h₀
  have h' : ∀ᶠ t in 𝓝[<] b, deriv f t < 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hb
    rw [sign_neg (sub_neg.mpr (show t < b from hb)),sign_eq_neg_one_iff] at ht
    exact ht
  obtain ⟨u,hu,hf'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h'
  have he : StrictAntiOn f (Ioc u b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · intro x hx
      rcases hx.2.eq_or_lt with rfl|hxb
      · exact hc.continuousWithinAt
      exact (differentiableAt_of_deriv_ne_zero (hf' ⟨hx.1,hxb⟩).ne).continuousAt.continuousWithinAt
    · rw [interior_Ioc]; exact hf'
  filter_upwards [Ioo_mem_nhdsLT hu] with t ht
  exact hf ▸ he (Ioo_subset_Ioc_self ht) ⟨hu,le_rfl⟩ ht.2

private theorem stationary (hb : b ∈ Ioo 0 r) (he : q.z b = p.z b)
    (hd : deriv (q.z-p.z) b = 0) : p.σ b = q.σ b := by
  have hz := p.zmem _ (Ioo_subset_Ioc_self hb)
  have hpos : 0 < 1-p.z b^2 := by nlinarith only [hz.1,hz.2]
  have hv := ((q.zd _ hb).sub (p.zd _ hb)).deriv.symm.trans hd
  rw [he] at hv
  have hz' : 0 < 2*p.z b*(1-p.z b^2) := mul_pos (mul_pos zero_lt_two hz.1) hpos
  apply mul_left_cancel₀ hz'.ne'
  linear_combination hv

private theorem tangent (hb : b ∈ Ioo 0 r) (he : q.z b = p.z b)
    (hd : p.σ b = q.σ b) :
    deriv (deriv (q.z-p.z)) b = p.z b*(1-p.z b^2)/2 * (q.input b-p.input b) := by
  let k := fun (v : Wave r) (s : ℝ) => (1-v.z s^2)*(1/2-2*v.z s*v.σ s)
  have hz : deriv (q.z-p.z) =ᶠ[𝓝 b] k q - k p :=
    (show ∀ᶠ s in 𝓝 b, s ∈ Ioo 0 r from isOpen_Ioo.mem_nhds hb).mono
      fun _ hs => ((q.zd _ hs).sub (p.zd _ hs)).deriv
  have d (v : Wave r) := (((v.zd _ hb).pow 2).const_sub 1).mul
    ((((v.zd _ hb).const_mul 2).mul (v.σd _ hb)).const_sub (1/2))
  rw [((d q).sub (d p) |>.congr_of_eventuallyEq hz).deriv]
  simp only [Pi.mul_apply,Pi.pow_apply,he,hd]
  ring

theorem Region.direction (h : p.Region q K) (g : Guide q K) {e i : Varying r}
    (hp : e.toCurve = p.toCurve) (hq : i.toCurve = q.toCurve)
    (hb : b ∈ Ioo 0 r) (he : q.z b = p.z b) (hT : e.T b ≤ i.T b) :
    deriv p.z b < deriv q.z b := by
  have hlo : e.low := by
    intro t ht
    rw [hp,p.value _ ht]
    exact h.quarter _ (Ioo_subset_Ioc_self (p.Umem ht))
  have h₀ : (q.z - p.z) b = 0 := sub_eq_zero.mpr he
  have hm : ¬(∀ᶠ t in 𝓝[<] b, 0 < (q.z-p.z) t) := by
    intro hn
    have hg (t : ℝ) (ht : t ∈ Ioo 0 b) : e.z t < i.z t := by
      rw [hp,hq]
      exact (h.order g).all hb.2.le he.le (hn.mono fun _ ht => sub_pos.mp ht) ht
    obtain ⟨t,ht,ht'⟩ := exists_between hb.1
    exact hT.not_gt ((Varying.Barrier.compare e i (hlo.barrier e)
      (Ioo_subset_Ioc_self hb) (fun t ht => (hg t ht).le)).2 ⟨t,⟨ht,ht'⟩,hg _ ⟨ht,ht'⟩⟩)
  have hd := (q.zd _ hb).sub (p.zd _ hb)
  have hg : 0 < deriv (q.z-p.z) b := by
    rcases lt_trichotomy (deriv (q.z-p.z) b) 0 with hn|hz|hp'
    · exact (hm (derivative_left hn h₀)).elim
    · have hσ := stationary hb he hz
      have ha : p.toCurve.a b ≤ q.toCurve.a b := by rw [Curve.a,Curve.a,he,hσ]
      have hs := h.slopes g hb he ha
      have hi := p.zmem b (Ioo_subset_Ioc_self hb)
      have hu : 0 < 1-p.z b^2 := by nlinarith only [hi.1,hi.2]
      have h₂ : 0 < deriv (deriv (q.z-p.z)) b := by
        rw [tangent hb he hσ]
        exact mul_pos (div_pos (mul_pos hi.1 hu) zero_lt_two) (sub_pos.mpr hs)
      exact (hm (second_left hd.continuousAt h₂ hz h₀)).elim
    · exact hp'
  rw [deriv_sub (q.zd _ hb).differentiableAt (p.zd _ hb).differentiableAt] at hg
  exact sub_pos.mp hg

def Guide.ofTerminal (q : Wave r) (K μ : ℝ) (c : Curve r)
    (hc : ∀ t ∈ Ioo 0 r, c.input t = μ) (hr : q.z r < c.z r)
    (hf : ∀ t ∈ Ioo 0 r, q.U t ≤ K → μ ≤ q.input t)
    (he : ∀ t ∈ Ioo 0 r, q.U t = K → q.input t = μ) : Guide q K where
  μ := μ
  model := c
  level := hc
  floor := hf
  at_cut := he
  away := by
    intro t ht hk hu
    apply hr.not_ge (c.terminal_le q.toCurve ht.1.le ⟨ht.2,le_rfl⟩ ?_)
    intro s hs
    refine (c.forward q.toCurve ht.1.le hs (fun _ => hu) ?_).1
    intro u hu
    have hi : u ∈ Ioo 0 r := ⟨ht.1.trans hu.1,hu.2.trans_lt hs.2⟩
    rw [hc u hi]
    exact hf u hi ((q.falling (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hu.1).le.trans hk)

/-- Truncation at a regular positive duration translates the force
and input profiles so that the new terminal height is zero. -/
def takeCurve (u : Curve r) (hb : b ≤ r) : Curve b where
  z := u.z
  σ := u.σ
  input := u.input
  zmem := fun t ht => u.zmem t ⟨ht.1,ht.2.trans hb⟩
  zcont := u.zcont.mono (Ioc_subset_Ioc_right hb)
  zd := fun _ ht => u.zd _ ⟨ht.1,ht.2.trans_le hb⟩
  σd := fun _ ht => u.σd _ ⟨ht.1,ht.2.trans_le hb⟩
  zlim := u.zlim
  σlim := u.σlim

theorem base (p : Wave r) (hb : b ∈ Ioc 0 r) : 0 ≤ p.U b := by
  rw [←p.zero]
  exact p.falling.antitoneOn (Ioc_subset_Icc_self hb) ⟨hb.1.le.trans hb.2,le_rfl⟩ hb.2

def take (p : Wave r) (hb : b ∈ Ioc 0 r) : Wave b where
  toCurve := takeCurve p.toCurve hb.2
  U := fun t => p.U t-p.U b
  p := p.p
  n := p.n
  W := fun x => p.W (x+p.U b)
  S := fun x => p.S (x+p.U b)
  Uc := (p.Uc.mono (Icc_subset_Icc_right hb.2)).sub continuousOn_const
  pc := p.pc.mono (Icc_subset_Icc_right hb.2)
  nc := p.nc.mono (Icc_subset_Icc_right hb.2)
  zc := p.zc.mono (Icc_subset_Icc_right hb.2)
  zero := sub_self _
  p0 := p.p0
  n0 := p.n0
  speeds := fun _ ht => p.speeds _ ⟨ht.1,ht.2.trans hb.2⟩
  ratio := fun _ ht => p.ratio _ ⟨ht.1,ht.2.trans hb.2⟩
  companion := by
    intro t ht
    rw [sub_add_cancel]
    exact p.companion _ ⟨ht.1,ht.2.trans_le hb.2⟩
  value := by
    intro t ht
    rw [sub_add_cancel]
    exact p.value _ ⟨ht.1,ht.2.trans_le hb.2⟩
  slope := by
    intro x hx
    have h : x+p.U b ∈ Ioc 0 (p.U 0) := ⟨add_pos_of_pos_of_nonneg hx.1 (base p hb),le_sub_iff_add_le.mp hx.2⟩
    simpa only [mul_one,Function.comp_def] using (p.slope _ h).comp x ((hasDerivAt_id' x).add_const (p.U b))
  Ud := fun _ ht => (p.Ud _ ⟨ht.1,ht.2.trans_le hb.2⟩).sub_const _
  pd := by
    intro t ht
    rw [sub_add_cancel]
    exact p.pd _ ⟨ht.1,ht.2.trans_le hb.2⟩
  nd := by
    intro t ht
    rw [sub_add_cancel]
    exact p.nd _ ⟨ht.1,ht.2.trans_le hb.2⟩

def Guide.take (g : Guide q K) (hb : b ∈ Ioc 0 r) : Guide (q.take hb) (K-q.U b) where
  μ := g.μ
  model := takeCurve g.model hb.2
  level := fun _ ht => g.level _ ⟨ht.1,ht.2.trans_le hb.2⟩
  floor := fun _ ht hk => g.floor _ ⟨ht.1,ht.2.trans_le hb.2⟩ (sub_le_sub_iff_right _ |>.mp hk)
  at_cut := fun _ ht hk => g.at_cut _ ⟨ht.1,ht.2.trans_le hb.2⟩ (sub_left_inj.mp hk)
  away := fun _ ht hk => g.away _ ⟨ht.1,ht.2.trans_le hb.2⟩ (sub_le_sub_iff_right _ |>.mp hk)

end
end FourCycles.Response.Order.Wave
