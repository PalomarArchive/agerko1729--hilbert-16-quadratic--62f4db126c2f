module

public import FourCycles.StableBasis
public import FourCycles.StableRange
public import FourCycles.StableWaves

@[expose] public section

/-! # The first large-ratio range for attracting opposite roots (§9) -/

namespace FourCycles.One.Stable
open Set Filter
open scoped Topology
noncomputable section
variable {p : Params} {t x y ν c b : ℝ}

def cf (p : Params) := -p.θ*p.k
def cg (p : Params) := p.q*(scaleRatio p+p.θ/level p)
def ch (p : Params) := p.q*p.α/p.A

structure Mix (p : Params) : Prop extends Conditions p where
  high : threshold p ≤ p.p
  station : index p < p.A
  first : 0 < cf p
  second : 0 < cg p

theorem Mix.of_match {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : b.d < 0) (s : Saddle.Flights p) (ht : threshold p ≤ p.p) : Mix p := by
  obtain ⟨hi,hP⟩ := (sink_occupation h hd s).2.2.2 (.inr ht)
  have hp := Conditions.of_match h hd s
  have he := scaleRatio_eq h
  rw [←h.A] at he
  change scaleRatio p = b.u*(Pi b - 1) at he
  have hβ := mul_lt_mul_of_pos_left (show 1/level p < Pi b-1 by linarith) b.u_pos
  rw [←he,h.u_eq,←mul_div_assoc,mul_one,neg_div] at hβ
  refine ⟨hp,ht,hi,?_,mul_pos hp.q (by linarith only [hβ])⟩
  unfold cf
  rw [←h.u_eq]
  exact mul_pos b.u_pos hp.k

namespace Mix
variable (w : Mix p)
include w

theorem third : 0 < ch p := div_pos (mul_pos w.q w.alpha) w.A
theorem idx : 0 < index p := div_pos w.k w.q
theorem radius : Cert.rad (index p) ≤ p.A := by
  convert! (threshold_eq w.toConditions.range w.q w.k).mp w.high using 1
  unfold Cert.rad;ring

theorem initial : Saddle.F p p.A < 0 := by
  have hz := div_le_div_of_nonneg_left w.k.le w.q (show p.q ≤ 1+p.q by linarith)
  have hh := hz.trans_lt w.station
  have hA := w.A
  have hq := w.q
  have hk := w.k
  rw [div_lt_iff₀ (by positivity : 0 < 1+p.q)] at hh
  rw [initial_F w.toConditions.range w.q w.k]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Saddle.S_pos p hA) (by linarith only [hh]))
    (by positivity)

theorem negative (ht : 0 < t) (he : t ≠ p.A) : Saddle.F p t < 0 := by
  have hh := Saddle.height_pos p w.toConditions.range ht he
  rw [Saddle.height_eq p (by linarith [w.q] : p.q ≠ -1)] at hh
  linarith only [hh,w.initial]

theorem frac_index : p.q = 1/(index p+1) ∧ p.k = index p/(index p+1) := by
  have hq := w.q
  have hk := w.k
  unfold index
  constructor <;> field_simp <;> unfold Params.k <;> ring

theorem weight (ht : 0 < t) (he : t ≠ p.A) :
    -Saddle.F p t/Saddle.heightD p t =
      (index p+1)/(index p*(index p+2))*(t*Cert.num (index p) p.A t/((t-p.A)*(1+t))) := by
  have hm := w.idx
  have hS := Saddle.S_pos p ht
  unfold Saddle.F Saddle.K Saddle.heightD
  rw [w.frac_index.1,w.frac_index.2]
  unfold Cert.num
  field_simp; ring

theorem upper_num (ht : p.A < t) : 0 < Cert.num (index p) p.A t := by
  have hm := w.idx
  have hx := w.A.trans ht
  have ha := sub_pos.mpr ht
  have he := div_pos (neg_pos.mpr (w.negative hx ht.ne')) (Saddle.heightD_right p hx ht)
  rw [w.weight hx ht.ne'] at he
  have hg := pos_of_mul_pos_right he (by positivity)
  rw [div_pos_iff_of_pos_right (by positivity),mul_pos_iff_of_pos_left hx] at hg
  exact hg

theorem value (ht : 0 < t) (he : t ≠ p.A) :
    Saddle.slope p t = p.γ + cf p*Cert.f (index p) p.A t + cg p*Cert.g (index p) p.A t +
      ch p*(Cert.g (index p) p.A t+Cert.h (index p) p.A t) := by
  have hm := w.idx
  have ha := w.A
  have hg := sub_pos.mpr w.station
  rw [formula w.toConditions ht he]
  unfold R N Q
  rw [diff w.toConditions ht]
  unfold cf cg ch scaleRatio Cert.f Cert.g Cert.h frac
  rw [level_eq w.toConditions.range w.q w.k,w.frac_index.1,w.frac_index.2]
  field_simp; ring

theorem rate (ht : 0 < t) (he : t ≠ p.A) :
    deriv (Saddle.slope p) t = cf p*Cert.df (index p) p.A t + cg p*Cert.dg (index p) p.A t +
      ch p*(Cert.dg (index p) p.A t+Cert.dh (index p) p.A t) := by
  have hf := (Cert.f_d w.station ht).const_mul (cf p)
  have hg := Cert.g_d (m := index p) ht he
  have hh := Cert.h_d (m := index p) ht he
  have hv := ((hf.const_add p.γ).add (hg.const_mul (cg p))).add ((hg.add hh).const_mul (ch p))
  apply HasDerivAt.deriv
  apply hv.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht,eventually_ne_nhds he] with y hy ha
  exact w.value hy ha

theorem test (ht : 0 < t) (he : t ≠ p.A) (col : Cert.Columns (index p) p.A t c b) :
    0 < Cert.test (index p) p.A t c (cf p*b) (Saddle.slope p t-p.γ) (deriv (Saddle.slope p) t) := by
  have hv := add_pos (add_pos (mul_pos w.first (col.tf w.station ht))
    (mul_pos w.second (col.tg ht he))) (mul_pos w.third (col.th ht he))
  rw [w.value ht he,w.rate ht he]
  convert! hv using 1
  unfold Cert.test; ring

theorem df_nonneg (ht : Cert.rad (index p) ≤ t) : 0 ≤ Cert.df (index p) p.A t := by
  let m := index p
  have hm : 0 < m := w.idx
  have ha := w.A
  have hg : 0 < p.A-m := sub_pos.mpr w.station
  have hc : 0 < 3*(p.A-m)+(m*p.A+2*m+1) := by positivity
  have hv : 0 < Cert.rad m := by unfold Cert.rad; positivity
  have hx := hv.trans_le ht
  have hh : (3*(p.A-m)+(m*p.A+2*m+1))*Cert.rad m - 2*(m*p.A+2*m+1) =
      2*(m+1)*(p.A-Cert.rad m) := by unfold Cert.rad;field_simp;ring
  have h₁ : 0 ≤ 2*(m+1)*(p.A-Cert.rad m) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr w.radius)
  have h₂ := mul_le_mul_of_nonneg_left ht hc.le
  change _*Cert.rad m ≤ _ at h₂
  have h₃ : 0 ≤ (3*(p.A-m)+(m*p.A+2*m+1))*t - 2*(m*p.A+2*m+1) := by linarith only [h₁,h₂,hh]
  exact div_nonneg (mul_nonneg hx.le h₃) (mul_nonneg hg.le (by positivity))

theorem increasing (ht : 0 < t) (he : t ≠ p.A) (hr : Cert.rad (index p) ≤ t)
    (hg : 0 < Cert.dg (index p) p.A t) : 0 < deriv (Saddle.slope p) t := by
  rw [w.rate ht he]
  exact add_pos (add_pos_of_nonneg_of_pos (mul_nonneg w.first.le (w.df_nonneg hr))
    (mul_pos w.second hg)) (mul_pos w.third (add_pos hg (Cert.dh_pos w.idx w.A ht he)))

theorem right_increasing (first : Cert.First (index p) p.A) (ht : p.A < t) :
    0 < deriv (Saddle.slope p) t := by
  have hv : 0 < Cert.rad (index p) := by have := w.idx;unfold Cert.rad;positivity
  obtain ⟨x,hx,hx'⟩ := exists_between hv
  obtain ⟨c,b,hc,_,hcol⟩ := first.columns w.idx w.radius ⟨hx,hx'⟩ ht
  exact w.increasing (w.A.trans ht) ht.ne' (w.radius.trans ht.le)
    (hcol.dg_right w.idx w.station ht hc (w.upper_num ht))

theorem signed_rate (ht : 0 < t) (he : t ≠ p.A) :
    (-Saddle.F p t)*(deriv (Saddle.slope p) t / Saddle.heightD p t) =
      ((index p+1)/(index p*(index p+2)))*
        (Cert.test (index p) p.A t c (cf p*b) (Saddle.slope p t-p.γ) (deriv (Saddle.slope p) t)
          / ((t-p.A)*(1+t))-(c*(Saddle.slope p t-p.γ)-cf p*b)) := by
  rw [show (-Saddle.F p t)*(deriv (Saddle.slope p) t / Saddle.heightD p t) =
    (-Saddle.F p t/Saddle.heightD p t)*deriv (Saddle.slope p) t by ring,w.weight ht he]
  unfold Cert.test
  have hm := w.idx
  field_simp;ring

theorem not_peak (first : Cert.First (index p) p.A) (h : Peak p ν x y) : False := by
  have hm := w.idx
  have hy := w.A.trans h.right
  have hx := h.left.1
  have hY := neg_pos.mpr (w.negative hy h.right.ne')
  have hdf := div_pos (w.right_increasing first h.right) (Saddle.heightD_right p hy h.right)
  have hd := pos_of_mul_pos_right (hdf.trans_le h.curvature) h.nu.1.le
  have hdx := Saddle.heightD_left p hx h.left.2
  have hsign : deriv (Saddle.slope p) x < 0 :=
    (div_pos_iff.mp hd).resolve_left (fun h => hdx.not_gt h.2) |>.1
  have hr : x < Cert.rad (index p) := by
    by_contra! ht
    have hi : index p < Cert.rad (index p) := by
      rw [Cert.rad,lt_div_iff₀ (by positivity)]
      linarith only [mul_pos (sub_pos.mpr first.bound) (by positivity : 0 < 1+index p)]
    exact hsign.not_gt (w.increasing hx h.left.2.ne ht (Cert.dg_pos hm (hi.trans_le ht) h.left.2))
  obtain ⟨c,b,_,hl,hu⟩ := first.columns hm w.radius ⟨hx,hr⟩ h.right
  have hu' := div_pos (w.test hy h.right.ne' hu)
    (mul_pos (sub_pos.mpr h.right) (by positivity : 0 < 1+y))
  have hl' := div_neg_of_pos_of_neg (w.test hx h.left.2.ne hl)
    (mul_neg_of_neg_of_pos (sub_neg.mpr h.left.2) (by positivity : 0 < 1+x))
  have hlarge : -Saddle.F p x*(deriv (Saddle.slope p) x/Saddle.heightD p x) <
      -Saddle.F p y*(deriv (Saddle.slope p) y/Saddle.heightD p y) := by
    rw [w.signed_rate (c := c) (b := b) hx h.left.2.ne,
      w.signed_rate (c := c) (b := b) hy h.right.ne']
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have he := congrArg (fun z => c*(z-p.γ)-cf p*b) h.eqn
    linarith only [hu',hl',he]
  have hheight := h.height
  rw [Saddle.height_eq p (by linarith [w.q] : p.q ≠ -1)] at hheight
  have hh : ν*(-Saddle.F p y) < -Saddle.F p x := by
    linarith only [hheight,mul_pos (sub_pos.mpr h.nu.2) (neg_pos.mpr w.initial)]
  linarith only [mul_le_mul_of_nonneg_left h.curvature hY.le,
    mul_lt_mul_of_pos_right hh hd, hlarge]

end Mix

theorem first_curvature {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    (ht : threshold p ≤ p.p) (first : Cert.First (index p) p.A)
    {m : Plane} {r : ℝ} {H : p.saddleRange} (d : Saddle.RayData p H m r)
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hn : deriv (rayReturn p.field m) r = 1) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  obtain ⟨v⟩ := flights d hm hy
  have w := Mix.of_match h hd v ht
  have hq : p.q ≠ -1 := by linarith [w.q]
  let a := d.waves hq hn
  have hs := rows d hm hy w.alpha
  apply curvature w.toConditions d hm hy hn hq
  apply ordered_large a hs w.toConditions h hd ht
  intro l ν i j hcrest
  exact w.not_peak first (peak a hs w.toConditions hcrest)

end
end FourCycles.One.Stable
