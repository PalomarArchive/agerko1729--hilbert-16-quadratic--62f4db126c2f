module

public import FourCycles.StablePath
public import FourCycles.LimitEquilibrium

@[expose] public section

/-! # Uniform restoring signs for the quadratic path -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Excursion.Flight

theorem affine_tail {W : ℝ → ℝ} (v : Flight W) {i : ℝ} (hi : i ∈ Ico 0 v.h) :
    ∃ t ∈ Ioo i v.h, (t-i)/4 ≤ W t := by
  by_contra! hn
  let f := fun t => (t-i)/2 - v.n.speed t
  have hc : ContinuousOn f (Icc i v.h) :=
    (((continuous_id.sub continuous_const).div_const _).continuousOn).sub
      (v.n.cont.mono (Icc_subset_Icc_left hi.1))
  have h₁ : 0 ≤ f v.h := by unfold f;rw [v.n_rest];linarith [hi.2]
  have hs := positive_before hc h₁ (by
    intro t ht hh
    have ht' : t ∈ Ioo 0 v.h := ⟨hi.1.trans_lt ht.1,ht.2⟩
    have hd := ((((hasDerivAt_id' t).sub_const i).div_const 2).sub (v.n.speed_deriv ht')).deriv
    change deriv f t = _ at hd
    rw [hd,sub_neg,lt_div_iff₀ (v.n.pos _ ht')]
    unfold f at hh
    linarith only [hh,hn t ht])
  have he : 0 ≤ f i := ge_of_tendsto
    ((hc i (left_mem_Icc.mpr hi.2.le)).mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hi.2) Ioo_subset_Icc_self)))
    ((show ∀ᶠ t in 𝓝[>] i, t ∈ Ioo i v.h from Ioo_mem_nhdsGT hi.2).mono (fun t ht => (hs _ ht).le))
  have hi' : 0 < v.n.speed i := by
    rcases hi.1.eq_or_lt with rfl|h
    · exact v.n_pos
    exact v.n.pos _ ⟨h,hi.2⟩
  unfold f at he;linarith

theorem height_le_launch {W : ℝ → ℝ} (v : Flight W) (hw : ∀ t ∈ Ioo 0 v.h, 0 < W t) :
    v.h ≤ v.p.speed 0 := by
  have he := rises (f := fun t => -v.p.speed t-t) v.h_pos (v.p.cont.neg.sub continuousOn_id) (by
    intro t ht
    have hd := ((v.p.speed_deriv ht).neg.fun_sub (hasDerivAt_id' t)).deriv
    change deriv (fun t => -v.p.speed t-t) t = _ at hd
    rw [hd]
    have hv := v.p.pos _ ht
    have h := hw t ht
    field_simp;linarith)
  rw [v.p_rest] at he;linarith

end FourCycles.Excursion.Flight

namespace FourCycles.One.Stable
open Saddle
variable {p : Params} {b : Positive.Profile} {g : Drive} {x t : ℝ}

theorem beyond_index (hp : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hx : index p ≤ x) : F p x < 0 := by
  have h₀ := (div_pos hk hq).trans_le hx
  have h₁ : 1/(p.q*x) ≤ 1/p.k := one_div_le_one_div_of_le hk (by
    have := (div_le_iff₀ hq).mp hx
    linarith only [this])
  have h₂ := div_lt_div_of_pos_right (show 1-p.A<1 by linarith) (mul_pos hq h₀)
  have h₃ : 0 < p.A/((1+p.q)*x^2) := by positivity
  apply mul_neg_of_pos_of_neg (S_pos p h₀)
  unfold K;rw [neg_div];linarith only [h₁,h₂,h₃]

theorem J_early (hq : 0 < p.q) : StrictMonoOn (Saddle.J p) (Ioc 0 (index p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ hx => (J_deriv p hx.1).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro x hx
  rw [(J_deriv p hx.1).deriv,Jd]
  have h : x*p.q < p.k := (lt_div_iff₀ hq).mp hx.2
  have : 0 < p.k-p.q*x := by linarith
  have := S_pos p hx.1
  have := hx.1
  positivity

namespace Path
variable (w : Path p g)
include w

theorem gamma : p.γ ∈ Ioo 0 (1/4) := by rw [←Positive.gamma_eq];exact Positive.gamma_bounds w.q

theorem regular (hx : 0 < x) (ha : x ≠ p.A) :
    W p x = Power.Ω p x+p.α*Saddle.pole p x :=
  force_regular p w.H.1 w.k.ne' w.q.ne' (by linarith [w.q]) w.H.2.2.2 hx ha

theorem section_pos (s : Flights p) : 0 < Power.Ω p p.A := by
  have ha := w.H.1
  have hS := S_pos p ha
  have hJ : 0 < Saddle.J p p.A := div_pos hS (by positivity)
  rcases le_total (index p) p.A with h|h
  · have hF := beyond_index ha w.q w.k h
    unfold Power.Ω
    linarith only [mul_neg_of_pos_of_neg w.gamma.1 hF,mul_neg_of_neg_of_pos w.scale hS,
      mul_pos w.amplitude hJ]
  obtain ⟨t,ht,hδ⟩ := s.i.affine_tail ⟨le_rfl,s.i.h_pos⟩
  obtain ⟨hx,hxA,he⟩ := s.left t (Ioo_subset_Ioc_self ht)
  have hl := J_early w.q ⟨hx,(hxA.trans_le h).le⟩ ⟨ha,h⟩ hxA
  have hv : Saddle.S p (s.l t) < Saddle.S p p.A := Real.rpow_lt_rpow hx.le hxA w.k
  change (t-0)/4 ≤ W p (s.l t) at hδ
  rw [w.regular hx hxA.ne] at hδ
  rw [height_eq p (by linarith [w.q])] at he
  have hu := mul_neg_of_pos_of_neg w.pole (div_neg_of_pos_of_neg (S_pos p hx) (sub_neg.mpr hxA))
  change p.α*Saddle.pole p (s.l t) < 0 at hu
  unfold Power.Ω at hδ ⊢
  linarith only [hδ,hu,mul_lt_mul_of_neg_left hv w.scale,mul_lt_mul_of_pos_left hl w.amplitude,
    congrArg (fun z => p.γ*z) he,mul_lt_mul_of_pos_right w.gamma.2 ht.1]

theorem left_margin (h : Positive.Represents p b) (s : Flights p) :
    ∃ l ∈ Ioo 0 p.A, height p l < s.i.h ∧ ∀ x ∈ Ioc 0 l, 0 < W p x := by
  obtain ⟨t,ht,hh⟩ := s.common.not_ordered
  have ht₁ := ht.2.trans_le (min_le_left _ _)
  have ht₂ := ht.2.trans_le (min_le_right _ _)
  let l := s.l t
  let n := s.n t
  obtain ⟨hl,hlA,hlh⟩ := s.left _ ⟨ht.1,ht₂.le⟩
  obtain ⟨hn,hnh⟩ := s.right _ ⟨ht.1,ht₁.le⟩
  change 0 < l at hl
  change l < p.A at hlA
  change p.A < n at hn
  have hn' := w.H.1.trans hn
  have hv : F p l = F p n := by
    have he : height p l = height p n := hlh.trans hnh.symm
    rw [height_eq p (by linarith [w.q])] at he
    linarith only [he]
  change W p n ≤ W p l at hh
  have hsl := S_pos p hl
  have hsn := S_pos p hn'
  have he₁ : 0 < p.α*Saddle.pole p n := mul_pos w.pole (div_pos hsn (sub_pos.mpr hn))
  have he₂ : p.α*Saddle.pole p l < 0 := mul_neg_of_pos_of_neg w.pole
    (div_neg_of_pos_of_neg hsl (sub_neg.mpr hlA))
  have hnF : F p n < 0 := by
    apply beyond_index w.H.1 w.q w.k
    by_contra! hi
    have hj := J_early w.q ⟨hl,((hlA.trans hn).trans hi).le⟩ ⟨hn',hi.le⟩ (hlA.trans hn)
    have hS : Saddle.S p l < Saddle.S p n := Real.rpow_lt_rpow hl.le (hlA.trans hn) w.k
    rw [w.regular hl hlA.ne,w.regular hn' hn.ne',Power.Ω,Power.Ω,hv] at hh
    linarith only [hh,mul_lt_mul_of_neg_left hS w.scale,mul_lt_mul_of_pos_left hj w.amplitude,he₁,he₂]
  have hu : -p.γ*F p l < W p l := by
    have hj : 0 < Saddle.J p n := div_pos hsn (by positivity)
    rw [w.regular hn' hn.ne',Power.Ω] at hh
    rw [hv]
    linarith only [hh,mul_neg_of_neg_of_pos w.scale hsn,mul_pos w.amplitude hj,he₁]
  have hL : l < b.ρ := by
    rw [Positive.correction_force p w.q (sub_pos.mp w.k) w.H.1 hl hlA.ne,
      h.correction_eq,lt_add_iff_pos_right] at hu
    have hneg : (l-p.A)*(1+l) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by positivity)
    have hp' := (div_pos_iff.mp hu).resolve_left (fun h => hneg.not_gt h.2) |>.1
    exact sub_neg.mp (neg_of_mul_neg_right
      (neg_of_mul_neg_left (neg_of_mul_neg_right hp' hsl.le) (add_pos hl b.S_pos).le) b.u_pos.le)
  refine ⟨l,⟨hl,hlA⟩,hlh.trans_lt ht₂,?_⟩
  intro x hx
  have hxa := hx.2.trans_lt hlA
  have ht' := (height_anti p w.H).antitoneOn ⟨hx.1,hxa.le⟩ ⟨hl,hlA.le⟩ hx.2
  rw [height_eq p (by linarith [w.q])] at ht'
  have hF : F p x < 0 := by linarith only [hv,hnF,ht']
  rw [Positive.correction_force p w.q (sub_pos.mp w.k) w.H.1 hx.1 hxa.ne,h.correction_eq]
  exact add_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos w.gamma.1) hF)
    (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (S_pos p hx.1) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg b.u_pos (sub_neg.mpr (hx.2.trans_lt hL))) (add_pos hx.1 b.S_pos)))
      (mul_neg_of_neg_of_pos (sub_neg.mpr hxa) (by linarith [hx.1])))

theorem section_shift (s : Flights p) (ht : 0 ≤ t) : 0 < Power.Ω (g.shift p t) p.A := by
  have ha := w.H.1
  have h : Power.Ω (g.shift p t) p.A = Power.Ω p p.A+
      t*Saddle.S p p.A*(g.eval (-1)/(1+p.A)^2-g.quad) := by
    unfold Power.Ω Saddle.J
    rw [Drive.shifted_θ,Drive.shifted_β]
    change -p.γ*F p p.A-(p.θ+t*g.quad)*Saddle.S p p.A+
      (p.β+t*g.eval (-1)/(1+p.A))*(Saddle.S p p.A/(1+p.A)) = _
    field_simp;ring
  have hv : g.quad ≤ g.eval (-1)/(1+p.A)^2 := (le_div_iff₀ (by positivity)).mpr w.inc
  rw [h]
  exact add_pos_of_pos_of_nonneg (w.section_pos s)
    (mul_nonneg (mul_nonneg ht (S_pos p ha).le) (sub_nonneg.mpr hv))

theorem shifted_force (hx : 0 < x) (ha : x ≠ p.A) :
    W (g.shift p t) x = Power.Ω (g.shift p t) x+(g.shift p t).α*Saddle.pole p x :=
  force_regular (g.shift p t) w.H.1 w.k.ne' w.q.ne' (by simp;linarith [w.q]) w.H.2.2.2 hx ha

theorem positive_of_F (hx : 0 < x) (ht : t ∈ Icc 0 1) (he : F p x ≤ 0) :
    0 < Power.Ω (g.shift p t) x := by
  have h₁ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr w.gamma.1.le) he
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (w.theta_le ht) (S_pos p hx).le
  have hj : 0 < Saddle.J p x := div_pos (S_pos p hx) (by positivity)
  have h₃ := mul_pos (w.amplitude.trans_le (w.beta ht.1)) hj
  change 0 < -p.γ*F p x-(g.shift p t).θ*Saddle.S p x+(g.shift p t).β*Saddle.J p x
  linarith only [h₁,h₂,h₃]

theorem early_gap (ht : t ∈ Icc 0 1) {y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ index p) :
    Power.Ω (g.shift p t) x-p.γ*height p x < Power.Ω (g.shift p t) y-p.γ*height p y := by
  have h₁ : Saddle.S p x < Saddle.S p y := Real.rpow_lt_rpow hx.le hxy w.k
  have h₂ := J_early w.q ⟨hx,(hxy.trans_le hy).le⟩ ⟨hx.trans hxy,hy⟩ hxy
  change -p.γ*F p x-(g.shift p t).θ*Saddle.S p x+(g.shift p t).β*Saddle.J p x-p.γ*height p x <
    -p.γ*F p y-(g.shift p t).θ*Saddle.S p y+(g.shift p t).β*Saddle.J p y-p.γ*height p y
  rw [height_eq p (by linarith [w.q])]
  linarith only [mul_le_mul_of_nonpos_left h₁.le (w.theta_le ht),
    mul_lt_mul_of_pos_left h₂ (w.amplitude.trans_le (w.beta ht.1))]

theorem right_positive (ht : t ∈ Icc 0 1) (s : Flights p) (hx : p.A < x) :
    0 < W (g.shift p t) x := by
  have h₀ := w.H.1.trans hx
  rw [w.shifted_force h₀ hx.ne']
  have ha : 0 ≤ (g.shift p t).α := by rw [w.alpha_eq];exact mul_nonneg (sub_nonneg.mpr ht.2) w.pole.le
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg ha (div_pos (S_pos p h₀) (sub_pos.mpr hx)).le)
  rcases le_total (index p) x with hi|hi
  · exact w.positive_of_F h₀ ht (beyond_index w.H.1 w.q w.k hi).le
  have hh := w.early_gap ht w.H.1 hx hi
  rw [height_zero] at hh
  linarith only [hh,w.section_shift s ht.1,mul_pos w.gamma.1 (height_pos p w.H h₀ hx.ne')]

theorem left_ge (ht : 0 ≤ t) (hx : x ∈ Ioo 0 p.A) : W p x ≤ W (g.shift p t) x := by
  rcases ht.eq_or_lt with rfl|h
  · rw [Drive.zero]
  exact (g.left_strict h w.S hx).le

theorem earlier (h : Positive.Represents p b) (s : Flights p) (ht : 0 ≤ t)
    (hx : x ∈ Ioo 0 p.A) (he : W (g.shift p t) x ≤ 0) :
    ∃ y ∈ Ioo 0 x, p.γ*(height p y-height p x) < W (g.shift p t) y := by
  obtain ⟨l,hl,hh,hL⟩ := w.left_margin h s
  have hlt : l < x := lt_of_not_ge (fun hle => (hL x ⟨hx.1,hle⟩).not_ge ((w.left_ge ht hx).trans he))
  have h₀ := height_pos p w.H hx.1 hx.2.ne
  have h₁ := (height_anti p w.H (Ioo_subset_Ioc_self hl) (Ioo_subset_Ioc_self hx) hlt).trans hh
  obtain ⟨u,hu,hδ⟩ := s.i.affine_tail ⟨h₀.le,h₁⟩
  obtain ⟨h₂,h₃,h₄⟩ := s.left u ⟨h₀.trans hu.1,hu.2.le⟩
  have hv := ((height_anti p w.H).lt_iff_gt (Ioo_subset_Ioc_self hx) ⟨h₂,h₃.le⟩).mp (hu.1.trans_eq h₄.symm)
  refine ⟨s.l u,⟨h₂,hv⟩,?_⟩
  rw [h₄]
  change (u-height p x)/4 ≤ W p (s.l u) at hδ
  linarith only [hδ,mul_lt_mul_of_pos_right w.gamma.2 (sub_pos.mpr hu.1),w.left_ge ht ⟨h₂,h₃⟩]

theorem joined_positive (h : Positive.Represents p b) (s : Flights p) (hx : x ∈ Ioo 0 p.A) :
    0 < W (g.shift p 1) x := by
  by_contra! he
  have hT : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hg {y : ℝ} (hy : y ∈ Ioo 0 p.A) : W (g.shift p 1) y = Power.Ω (g.shift p 1) y := by
    rw [w.shifted_force hy.1 hy.2.ne,w.joined,zero_mul,add_zero]
  rcases le_total (index p) x with hi|hi
  · rw [hg hx] at he
    exact he.not_gt (w.positive_of_F hx.1 hT (beyond_index w.H.1 w.q w.k hi).le)
  obtain ⟨y,hy,hh⟩ := w.earlier h s hT.1 hx he
  rw [hg ⟨hy.1,hy.2.trans hx.2⟩] at hh
  rw [hg hx] at he
  linarith only [w.early_gap hT hy.1 hy.2 hi,he,hh]

end Path
end FourCycles.One.Stable
end
