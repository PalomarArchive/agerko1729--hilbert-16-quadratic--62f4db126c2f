module

public import FourCycles.PrimaryVariation
public import FourCycles.SignedCurve

@[expose] public section

/-!
# First variation across a secondary damping zero

Only the marked exterior is required to start at an ordinary turn.
For the opposite segment the comparison begins at positive duration,
where the signed trial gives three strict inequalities.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Response.Order

/-- The regular differential system away from duration zero. -/
structure Part (r : ℝ) where
  z : ℝ → ℝ
  a : ℝ → ℝ
  input : ℝ → ℝ
  zmem : ∀ t ∈ Ioc 0 r, z t ∈ Ioo 0 1
  zcont : ContinuousOn z (Ioc 0 r)
  xd : ∀ t ∈ Ioo 0 r, HasDerivAt (X ∘ z) (H (z t)+a t) t
  ad : ∀ t ∈ Ioo 0 r, HasDerivAt a (M (z t) (a t)+input t/4) t

variable {r b l t : ℝ}

private def Curve.part (p : Curve r) : Part r :=
  ⟨p.z,p.a,p.input,p.zmem,p.zcont,fun _ => p.xd,fun _ => p.ad⟩

private def Signed.part (p : Signed r) : Part r :=
  ⟨p.z,p.a,p.input,p.zmem,p.zcont,fun t ht => by
    have hz := p.zmem t (Ioo_subset_Ioc_self ht)
    rw [← Xz_mul hz (p.a t)]
    exact (Xd hz).comp t (p.zda ht),fun _ => p.ad⟩

namespace Part
variable (p q : Part r)

private def x := X ∘ p.z
private def below (t : ℝ) : Prop := p.z t ≤ q.z t ∧ p.a t ≤ q.a t

private theorem xcont : ContinuousOn p.x (Ioc 0 r) :=
  ContinuousOn.comp (fun _ h => (Xd h).continuousAt.continuousWithinAt) p.zcont p.zmem

private theorem forward (hl : 0 < l) (hb : b ∈ Ioo l r) (hs : p.below q l)
    (hi : ∀ t ∈ Ioc l b, p.input t ≤ q.input t) : p.below q b := by
  have hD : Icc l b ⊆ Ioo 0 r := fun _ h => ⟨hl.trans_le h.1,h.2.trans_lt hb.2⟩
  have hI : Icc l b ⊆ Ioc 0 r := hD.trans Ioo_subset_Ioc_self
  have hc (p : Part r) : ContinuousOn p.a (Icc l b) :=
    fun _ h => (p.ad _ (hD h)).continuousAt.continuousWithinAt
  let f := q.x - p.x
  let g := q.a - p.a
  obtain ⟨U,hU⟩ := isCompact_Icc.bddAbove_image (hc p).abs
  let K := max U 0 + 1
  have hk : 1 ≤ K := by unfold K; linarith only [le_max_right U 0]
  have ha (t : ℝ) (ht : t ∈ Icc l b) : |V (p.z t) (p.a t)| ≤ K := by
    have hu : |p.a t| ≤ U := hU ⟨t,ht,rfl⟩
    have hj := j_bounds (p.zmem t (hI ht))
    unfold K V
    rw [abs_le] at hu ⊢
    constructor <;> linarith only [hj.1,hj.2,hu.1,hu.2,le_max_left U 0]
  let C := 32*(K+1)^2+8*(K+1)+1
  have hC : 1 ≤ C := by unfold C; nlinarith
  have hf : inward l b C f g := by
    intro t ht hn he
    have h := hD (Ioc_subset_Icc_self ht)
    have hv := Ioo_subset_Ioc_self h
    have hq := q.zmem t hv
    have hp := p.zmem t hv
    refine ⟨_,(q.xd t h).sub (p.xd t h),?_⟩
    have hh := Hanti.antitoneOn hq hp ((Xmono.le_iff_le hq hp).mp (sub_nonpos.mp hn.le))
    have hc := mul_le_mul_of_nonpos_right hC hn.le
    change f t ≤ q.a t-p.a t at he
    linarith only [he,hh,hc]
  have hg : inward l b C g f := by
    intro t ht hn he
    have h := hD (Ioc_subset_Icc_self ht)
    have hv := Ioo_subset_Ioc_self h
    have hq := q.zmem t hv
    have hp := p.zmem t hv
    refine ⟨_,(q.ad t h).sub (p.ad t h),?_⟩
    have h₁ := ha t (Ioc_subset_Icc_self ht)
    have h₂ : |p.z t * V (p.z t) (p.a t)| ≤ K := by
      rw [abs_mul,abs_of_pos hp.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp.2.le).trans h₁
    have hw := M_comparison hq hp hk (abs_le.mp h₁).1 h₂ (sub_nonpos.mp hn.le) he
    change C*g t ≤ _ at hw
    linarith only [hw,hi t ht]
  have h₀ := hI (left_mem_Icc.mpr hb.1.le)
  have h₁ := hI (right_mem_Icc.mpr hb.1.le)
  have hz := Xmono.monotoneOn (p.zmem l h₀) (q.zmem l h₀) hs.1
  have hw := pair_nonneg hb.1.le ((q.xcont.mono hI).sub (p.xcont.mono hI))
    ((hc q).sub (hc p)) (sub_nonneg.mpr hz) (sub_nonneg.mpr hs.2) hf hg
  exact ⟨(Xmono.le_iff_le (p.zmem b h₁) (q.zmem b h₁)).mp (sub_nonneg.mp hw.1),sub_nonneg.mp hw.2⟩

private theorem terminal (hl : 0 < l) (hb : l < r) (hs : p.z l < q.z l)
    (hi : ∀ t ∈ Ioo l r, p.below q t) : p.z r < q.z r := by
  have sub : Icc l r ⊆ Ioc 0 r := fun _ h => ⟨hl.trans_le h.1,h.2⟩
  obtain ⟨s,hsm,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) (p.zcont.mono sub)
  have h₀ := sub (left_mem_Icc.mpr hb.le)
  have h₁ := sub (right_mem_Icc.mpr hb.le)
  apply (Xmono.lt_iff_lt (p.zmem r h₁) (q.zmem r h₁)).mp
  apply sub_pos.mp
  apply persist (c := 1/p.z s) hb.le ((q.xcont.mono sub).sub (p.xcont.mono sub))
    (sub_pos.mpr (Xmono (p.zmem l h₀) (q.zmem l h₀) hs))
  intro t ht
  have ht₀ := sub (Ioo_subset_Icc_self ht)
  have hu : t ∈ Ioo 0 r := ⟨ht₀.1,ht.2⟩
  refine ⟨_,(q.xd t hu).sub (p.xd t hu),?_⟩
  have he := feedback (p.zmem t ht₀) (q.zmem t ht₀) (p.zmem s (sub hsm)).1
    (hm (Ioo_subset_Icc_self ht)) (hi t ht).1
  change -(1/p.z s)*(X (q.z t)-X (p.z t)) ≤ _
  linarith only [he,(hi t ht).2]

private theorem order (hi : DoubleParams.PrimaryInput r p.input q.input)
    (hz : p.z r = q.z r)
    (hh : ∀ᶠ t in 𝓝[>] 0, p.below q t) (ht : t ∈ Ioo 0 r) :
    p.z t ≤ q.z t := by
  obtain ⟨u,hu,hu'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht.1) hh).exists
  let f := p.x - q.x
  have hs : Icc u r ⊆ Ioc 0 r := fun _ h => ⟨hu.1.trans_le h.1,h.2⟩
  have hr := hu.2.trans ht.2
  by_contra! hn
  have hd (t : ℝ) (ht : t ∈ Icc u r) : 0 < f t ↔ q.z t < p.z t := by
    change 0 < X (p.z t) - X (q.z t) ↔ _
    rw [sub_pos,Xmono.lt_iff_lt (q.zmem t (hs ht)) (p.zmem t (hs ht))]
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le)
    (show ContinuousOn f _ from (p.xcont.mono hs).sub (q.xcont.mono hs))
  have htc : t ∈ Icc u r := ⟨hu.2.le,ht.2.le⟩
  have hp := (hd b hb).mp (((hd t htc).mpr hn).trans_le (hmax htc))
  have h₁ : u < b := hb.1.lt_of_ne (fun e => hu'.1.not_gt (e.symm ▸ hp))
  have h₂ : b < r := hb.2.lt_of_ne (fun e => hz.not_gt (e ▸ hp))
  have hbr : b ∈ Ioo 0 r := ⟨hu.1.trans h₁,h₂⟩
  have ha : q.a b ≤ p.a b := by
    have he := (hmax.isLocalMax (Icc_mem_nhds h₁ h₂)).deriv_eq_zero
    have hf : deriv f b = _ := ((p.xd b hbr).sub (q.xd b hbr)).deriv
    have hn := Hanti (q.zmem b (hs hb)) (p.zmem b (hs hb)) hp
    linarith only [he,hf,hn]
  have hcontact : ∃ v ∈ Ioc u b, q.input v < p.input v := by
    by_contra! hn
    exact hp.not_ge (p.forward q hu.1 ⟨h₁,h₂⟩ hu' hn).1
  obtain ⟨v,hv,hgap⟩ := hcontact
  have hbelow (s : ℝ) (hs : s ∈ Ioo b r) : q.below p s := by
    apply q.forward p hbr.1 hs ⟨hp.le,ha⟩
    intro w hw
    exact (hi.switch v w (hu.1.trans hv.1) (hv.2.trans_lt hw.1) (hw.2.trans_lt hs.2) hgap.le).le
  exact hz.not_gt (q.terminal p hbr.1 h₂ hp hbelow)

end Part

theorem Signed.of_order (q : Signed r) (p : Varying r) (hr : 0 < r)
    (hi : p.Upward) (hle : ∀ t ∈ Ioo 0 r, p.z t ≤ q.z t) :
    q.T r < p.T r := by
  have hinit := q.initial p hr
  obtain ⟨u,hu,h₀⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hr) hinit).exists
  let D := p.T-q.T
  have hp : 0 < D u := sub_pos.mpr h₀.2.2
  have hbar := hi.barrier p
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt D
      (velocity t (p.T t) (p.z t)-velocity t (q.T t) (q.z t)) t :=
    (p.Td t ht).sub (q.Td t ht)
  have grow (t : ℝ) (ht : t ∈ Ioo 0 r) (hv : 0 < D t) : 0 < deriv D t := by
    have he := hle t ht
    have hs := p.zmem t (Ioo_subset_Ioc_self ht)
    have ht' := q.zmem t (Ioo_subset_Ioc_self ht)
    have hanti := (hbar t ht).antitoneOn ⟨le_rfl,hs.2⟩ ⟨he,ht'.2⟩ he
    have hpos : velocity t (q.T t) (q.z t) < velocity t (p.T t) (q.z t) :=
      sub_lt_sub_right (div_lt_div_of_pos_right (sub_pos.mp hv) (mul_pos zero_lt_two ht'.1)) _
    rw [(hd t ht).deriv]
    exact sub_pos.mpr (hpos.trans_le hanti)
  have hbound (v : ℝ) (hv : v ∈ Ioo u r) : D u ≤ D v := by
    have hsub : Icc u v ⊆ Ioo 0 r := fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hv.2⟩
    have hh (s : ℝ) (hs : s ∈ Icc u v) := (hd s (hsub hs)).differentiableAt.hasDerivAt.sub_const (D u)
    have h := Excursion.upcross hv.1 (fun s hs => (hh s hs).differentiableAt)
      (fun s hs he => by rw [(hh s hs).deriv]; exact grow _ (hsub hs) (hp.trans_eq (sub_eq_zero.mp he).symm))
      (sub_nonneg.mpr le_rfl)
    exact (sub_pos.mp h).le
  have hs : closure (Ioo u r) ⊆ Ioc 0 r := by
    rw [closure_Ioo hu.2.ne]; exact fun _ h => ⟨hu.1.trans_le h.1,h.2⟩
  have hcont : ContinuousOn D (closure (Ioo u r)) := (p.Tcont.sub q.Tcont).mono hs
  have hem : r ∈ closure (Ioo u r) := by rw [closure_Ioo hu.2.ne]; exact ⟨hu.2.le,le_rfl⟩
  exact sub_pos.mp (hp.trans_le (le_on_closure hbound continuousOn_const hcont hem))

theorem Signed.first_variation (q : Signed r) (p : Varying r) (hr : 0 < r)
    (hi : DoubleParams.PrimaryInput r p.input q.input) (hz : p.z r = q.z r) :
    q.T r < p.T r := by
  have hinit := q.initial p hr
  have hle (t : ℝ) (ht : t ∈ Ioo 0 r) : p.z t ≤ q.z t := by
    exact p.toCurve.part.order q.part hi hz
      (hinit.mono fun _ h => ⟨h.1.le,h.2.1.le⟩) ht
  exact q.of_order p hr (p.upward_of_mono hi.strict.monotoneOn) hle

end FourCycles.Response.Order
