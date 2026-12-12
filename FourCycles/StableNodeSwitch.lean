module

public import FourCycles.StableNodeSlope
public import FourCycles.MiddleSource

@[expose] public section

/-! # A single upward switch of the forcing inputs in the node chart -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable.Node
open Saddle
variable {p : Params} {x y : ℝ}

theorem zpos (hx : 0 < x) : 0 < zeta x := by unfold zeta;positivity

private theorem zder (hx : 0 < x) : HasDerivAt zeta (x*(2-x)/(1+x)^4) x := by
  have hi := hasDerivAt_id' x
  refine ((hi.pow 2).div ((hi.const_add 1).pow 3) (show (1+x)^3 ≠ 0 by positivity)).congr_deriv ?_
  dsimp
  field_simp
  ring

theorem zlow : MonotoneOn zeta (Ioc 0 2) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (fun x h => (zder h.1).continuousAt.continuousWithinAt)
    (fun x h => (zder (interior_subset h).1).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  obtain ⟨hx,hy⟩ := interior_subset hx
  rw [(zder hx).deriv]
  positivity

theorem zhigh : AntitoneOn zeta (Ici 2) := by
  have hd (x) (hx : x ∈ Ici (2:ℝ)) := zder (show 0 < x from zero_lt_two.trans_le hx)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x h => (hd x h).continuousAt.continuousWithinAt)
    (fun x h => (hd x (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have h : 2 ≤ x := interior_subset hx
  rw [(hd x h).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)

private theorem weighted {j k : ℝ} (hx : 2 ≤ x) (hxy : x < y) (h : j ≤ k) (hk : 0 ≤ k) :
    zeta y*j ≤ zeta x*k :=
  (mul_le_mul_of_nonneg_left h (zpos (zero_lt_two.trans_le (hx.trans hxy.le))).le).trans
    (mul_le_mul_of_nonneg_right (zhigh hx (hx.trans hxy.le) hxy.le) hk)

private theorem special (hx : 0 < x) (hxy : x < y) (hy : y < p.A)
    (h : triple p x < 0) : zeta y*triple p y ≤ zeta x*triple p x := by
  have hA := hxy.trans hy
  have hp := hx.trans hxy
  have hpos : 0 < x-a p*p.A := by
    unfold triple at h
    have hh := (div_neg_iff.mp h).resolve_right (fun he => ((by norm_num : Odd 3).pow_neg
      (sub_neg.mpr hA)).not_gt he.2)
    exact pos_of_mul_pos_left hh.1 (sq_nonneg _)
  have hf (u : ℝ) (hu : 0 < u) (hv : u < p.A) :
      zeta u*triple p u = -((u^2/(1+u))*(u-a p*p.A)/(p.A-u)^3) := by
    have := hv.ne
    have := hv.ne'
    unfold zeta triple
    field_simp
    ring
  have he : x^2/(1+x) ≤ y^2/(1+y) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by
    linarith only [mul_pos (sub_pos.mpr hxy) (show 0 < x+y+x*y by positivity)])
  rw [hf x hx hA,hf y hp hy,neg_le_neg_iff]
  exact div_le_div₀ (mul_nonneg (by positivity) (by linarith))
    (mul_le_mul he (by linarith) hpos.le (by positivity)) (by positivity)
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

private theorem weighted_fall (w : Domain p) (h : p.A*ξ p < x) (hxy : x < y)
    (hside : y < p.A ∨ p.A < x) (hx : 2 ≤ x) :
    zeta y*simple p y ≤ zeta x*simple p x ∧ zeta y*triple p y ≤ zeta x*triple p x := by
  have h₁ := zero_lt_two.trans_le hx
  have h₂ := h₁.trans hxy
  obtain ⟨hs,ht⟩ := both_fall w h hxy hside
  have hA := w.A
  have ha := w.apos
  rcases hside with hleft|hright
  · have hneg := hxy.trans hleft
    constructor
    · have he (u : ℝ) : zeta u*simple p u = -(grow (a p) u/(p.A-u)) := by
        unfold simple grow
        rw [←neg_sub p.A u,div_neg]
        ring
      rw [he x,he y,neg_le_neg_iff]
      have hg := g_mono ⟨ha,w.alt⟩ h₁ h₂ hxy
      exact div_le_div₀ (mul_nonneg (zpos h₂).le (add_pos h₂ ha).le) hg.le
        (sub_pos.mpr hleft) (by linarith)
    rcases le_or_gt 0 (triple p x) with hi|hi
    · exact weighted hx hxy ht.le hi
    exact special h₁ hxy hleft hi
  have hi : 0 < x-a p*p.A := by linarith only [hright,mul_lt_mul_of_pos_right w.alt hA]
  exact ⟨weighted hx hxy hs.le (by unfold simple;positivity),
    weighted hx hxy ht.le (by unfold triple;positivity)⟩

private theorem descent (w : Domain p) (he : -p.α < p.A*extra p)
    (h : p.A*ξ p < x) (hxy : x < y) (hside : y < p.A ∨ p.A < x)
    (hs : slope p x ≤ p.γ) (h₂ : y ≤ 2 ∨ 2 ≤ x) : slope p y < slope p x := by
  have hx := (mul_pos w.A w.xi.1).trans h
  have hy := hx.trans hxy
  have h₁ := hside.elim (fun h => (hxy.trans h).ne) (fun h => h.ne')
  have h₃ := hside.elim (fun h => h.ne) (fun h => (h.trans hxy).ne')
  have hf := neg_pos.mpr w.source
  have hg := pos_of_mul_pos_right (hf.trans he) w.A.le
  have hk := mul_neg_of_neg_of_pos w.theta w.apos
  rw [slope_eq w hx h₁] at hs ⊢
  rw [slope_eq w hy h₃]
  suffices hr : zeta y*block p y < zeta x*block p x by
    linarith only [mul_lt_mul_of_pos_left hr w.q]
  rcases h₂ with h₂|h₂
  · obtain ⟨hs',ht'⟩ := both_fall w h hxy hside
    have hb : block p y < block p x := by
      unfold block
      linarith only [mul_lt_mul_of_pos_left hs' hg,mul_lt_mul_of_pos_left ht' hf,
        mul_lt_mul_of_neg_left hxy hk]
    have hn : block p x ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [hs]) (mul_pos w.q (zpos hx))
    exact (mul_lt_mul_of_pos_left hb (zpos hy)).trans_le
      (mul_le_mul_of_nonpos_right (zlow ⟨hx,hxy.le.trans h₂⟩ ⟨hy,h₂⟩ hxy.le) hn)
  obtain ⟨hs',ht'⟩ := weighted_fall w h hxy hside h₂
  have ha := g_mono ⟨w.eta.1,w.eta.2.trans w.alt⟩ hx hy hxy
  unfold block
  unfold grow at ha
  linarith only [mul_lt_mul_of_neg_left ha hk,mul_le_mul_of_nonneg_left hs' hg.le,
    mul_le_mul_of_nonneg_left ht' hf.le]

theorem falls (w : Domain p) (he : -p.α < p.A*extra p)
    (h : p.A*ξ p < x) (hxy : x < y) (hside : y < p.A ∨ p.A < x)
    (hs : slope p x ≤ p.γ) : slope p y < slope p x := by
  by_cases hh : y ≤ 2 ∨ 2 ≤ x
  · exact descent w he h hxy hside hs hh
  push Not at hh
  have hv := descent w he h hh.2 (hside.imp_left (fun h => hh.1.trans h)) hs (.inl le_rfl)
  exact (descent w he (h.trans hh.2) hh.1 (hside.imp_right (fun h => h.trans hh.2))
    (hv.le.trans hs) (.inr le_rfl)).trans hv

theorem Domain.inputs (w : Domain p) {l n m r : ℝ} (hc : p.A*η p < l ∧ p.A*ξ p < l)
    (he : -p.α < p.A*extra p) (hr : SourceRows p l n m) (v : Waves p l n r) :
    DoubleParams.SourceInput r v.i.input v.e.input := by
  let L (t) := left p (v.e.U t)
  let R (t) := right p (v.i.U t)
  have lval (t) (ht : t ∈ Ioo 0 r) :
      L t ∈ Ico l p.A ∧ height p (L t) = v.e.U t ∧ v.e.input t = slope p (L t) := by
    have hh := Ioo_subset_Ioc_self (v.e.Umem ht)
    exact ⟨v.left_spec hr w.H hh,(Saddle.left_spec p w.H hr.low.1 hr.low.2 (v.he ▸ hh)).2.2.1,
      (v.e.value t ht).trans (congrFun v.se _)⟩
  have rval (t) (ht : t ∈ Ioo 0 r) :
      R t ∈ Ioc p.A n ∧ height p (R t) = v.i.U t ∧ v.i.input t = slope p (R t) := by
    have hh := Ioo_subset_Ioc_self (v.i.Umem ht)
    exact ⟨v.right_spec hr w.H hh,(Saddle.right_spec p w.H hr.high (v.hi ▸ hh)).2.2.1,
      (v.i.value t ht).trans (congrFun v.si _)⟩
  have bound (t) (ht : t ∈ Ioo 0 r) : v.e.input t < p.γ := by
    obtain ⟨h,_,hv⟩ := lval t ht
    rw [hv]
    exact low w he (hc.1.trans_le h.1) h.2
  refine ⟨fun t h => ((bound t h).trans (p.gamma_lt_quarter w.H.2.2.2)).le,?_⟩
  intro s t hs hst ht hv
  have hs' : s ∈ Ioo 0 r := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Ioo 0 r := ⟨hs.trans hst,ht⟩
  rcases lt_or_ge p.γ (v.i.input t) with hi|hi
  · exact (bound t ht').trans hi
  obtain ⟨hls,hu,hv'⟩ := lval s hs'
  obtain ⟨hlt,hw,hz⟩ := lval t ht'
  obtain ⟨hrs,hu',he'⟩ := rval s hs'
  obtain ⟨hrt,hw',hz'⟩ := rval t ht'
  have hleft : L s < L t := ((height_anti p w.H).lt_iff_gt
    ⟨hr.low.1.trans_le hlt.1,hlt.2.le⟩ ⟨hr.low.1.trans_le hls.1,hls.2.le⟩).mp (by
      rw [hu,hw]
      exact v.e.falling (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht') hst)
  have hright : R t < R s := ((height_mono p w.H).lt_iff_lt hrt.1.le hrs.1.le).mp (by
    rw [hu',hw']
    exact v.i.falling (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht') hst)
  have h₁ := falls w he (hc.2.trans_le hls.1) hleft (.inl hlt.2) (hv' ▸ (bound s hs').le)
  have h₂ := falls w he ((hc.2.trans hr.low.2).trans hrt.1) hright (.inr hrt.1) (hz' ▸ hi)
  rw [←hz,←hv'] at h₁
  rw [←he',←hz'] at h₂
  exact (h₁.trans_le hv).trans h₂

end FourCycles.One.Stable.Node
end
