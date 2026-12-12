module

public import FourCycles.RadialRoots
public import FourCycles.SourceLimit

@[expose] public section

/-!
# Preservation of the critical ratio during radial deformation

The leading coefficient and index are fixed. The lower bound on
the ratio of root magnitudes follows from the sum and product
of the roots, without differentiating either root.
-/
noncomputable section
open Set
namespace FourCycles.Perko.Chart.Roots
open Return Response
variable {c : Chart} (w : c.Roots)

theorem weak_hit (hb : c.B < 0) (H : w.params.saddleRange)
    (weak : w.params.α = 0 → ∀ s : Saddle.Flights w.params, s.i.duration < s.e.duration)
    {m : Plane} {r : ℝ} (hm : c.field.eval m = 0) (hy : m.2 = w.r) (hr : 0 < r)
    (hf : c.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    deriv (rayReturn c.field m) r < 1 := by
  let p := w.params
  have hpos : 0 < m.2 := hy.symm ▸ w.hr
  have he := w.change.equilibrium hm
  have hy' : (w.change.map m).2 = p.A := by rw [w.ordinate,hy];rfl
  have hpos' := hy'.symm ▸ H.1
  have hα : p.α = 0 := by
    rw [Params.nullcline_of_mark hpos' he,p.field_nullcline hpos'.ne',hy'] at he
    have he' : p.R p.A = 0 := congrArg Prod.fst he
    simp only [Params.α,he',neg_zero,zero_div]
  obtain ⟨L,_,hs,hno,hd⟩ := hit_loop hm hpos hr hf
  have hs' : Surrounds (range (w.change.tour L).z) (w.change.map m) := by
    rw [w.change.tour_range]
    exact Conjugacy.surrounds_map _ hs
  obtain ⟨a⟩ := Saddle.nonempty_twoArcs_of_range H.1 H.2.2.2 (w.change.tour L) hpos' hs'
  have h := sub_pos.mpr (weak hα (a.paired H))
  rw [a.paired_duration H,a.integral_eq (w.change.tour_primitive L hno),w.reverse_integral hb] at h
  rw [hd,Real.exp_lt_one_iff]
  exact neg_pos.mp h

end FourCycles.Perko.Chart.Roots

namespace FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {t : ℝ} (w : (p.expanded a t).Roots)

theorem expansion_limit (hP : 0 < 1+2*p.q) (h₂ : 2*p.q < 1)
    (ha : 1 < a.2) (ht : t ∈ Icc 0 (p.weakTime a)) (hsize : 1+2*p.q ≤ (4-2*p.q)*(-p.K)) :
    w.params.p ≤ w.params.pStar := by
  let P := 1+2*p.q
  let T := P/(5-P)
  have h₀ : 0 < P := hP
  have hu : P < 2 := by unfold P;linarith
  have hd : 0 < 5-P := by linarith
  have he : T*(5-P)=P := div_mul_cancel₀ _ hd.ne'
  have hT : 0 < T := div_pos h₀ hd
  have hb : T ≤ -p.K := (div_le_iff₀ hd).mpr (by unfold P;linarith only [hsize])
  obtain ⟨hr,hm,_⟩ := expansion_bounds w hP ha ht
  have hmul : 2*w.r*t ≤ (w.r-1)*(w.r-p.K) := by
    linarith only [expansion_factor w hP w.r,mul_nonneg (mul_nonneg ht.1 hP.le) (sub_nonneg.mpr hm)]
  have hsum : w.r-w.s = 1+p.K+(2-P)*t := by
    unfold P;linarith only [expansion_sum w]
  have hmain : P*w.r^2+P*w.r*(T-1)+(2-P)*T ≤ 2*w.r*w.s := by
    linarith only [mul_le_mul_of_nonneg_left hmul (sub_pos.mpr hu).le,congrArg (2*w.r*·) hsum,
      mul_le_mul_of_nonneg_left hb (add_nonneg (mul_pos h₀ w.hr).le (sub_pos.mpr hu).le)]
  have hcoef : 0 ≤ P-2*T := by linarith only [he,mul_pos hT (show 0 < 3-P by linarith)]
  have hbound : T*w.r ≤ w.s := by
    apply (mul_le_mul_iff_right₀ w.hr).mp
    linarith only [hmain,mul_nonneg hcoef (sq_nonneg (w.r-1)),
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ P-4*T+P*T by linarith only [he,hT])]
  have hratio : w.params.p = w.r/(w.r+w.s) := by
    have := w.hr
    have := w.hs
    change (w.r/w.s)/(1+w.r/w.s) = _
    field_simp
    ring
  have hlim : w.params.pStar = (5-P)/5 := by change 2*(1+(1-p.q))/5 = _;unfold P;ring
  rw [hratio,hlim,div_le_div_iff₀ (add_pos w.hr w.hs) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hbound hd.le,congrArg (·*w.r) he]

end FourCycles.DoubleParams

namespace FourCycles.Saddle.LowIndex
open DoubleParams
variable {p : Params} (hi : LowIndex p)
include hi

theorem transport {v : Params} (hq : v.q = p.q) (hC : v.C = p.C) (hA : 0 < v.A) : LowIndex v := by
  have hk : v.k = p.k := by unfold Params.k;rw [hq]
  refine ⟨⟨hA,hk.symm ▸ hi.reg.2.1,hq.symm ▸ hi.reg.2.2.1,hq.symm ▸ hi.reg.2.2.2⟩,
    hq.symm ▸ hi.lo,hq.symm ▸ hi.hi,hC.symm ▸ hi.C,?_⟩
  simpa only [Params.θ,hk,hq,hC] using hi.θ

theorem radial_count (hlim : p.p ≤ p.pStar) {m : Plane} (hm : p.field.eval m = 0) (hy : p.A < m.2)
    (test : ∀ c : Params, c.q = p.q → c.C = p.C → LowIndex c → c.p ≤ c.pStar → c.α < 0 → WaveTest c) :
    (p.field.nest m).encard ≤ 2 := by
  let d := p.negativeDouble
  have hP : 0 < 1+2*p.q := by linarith [hi.lo]
  let w := p.initialRoots hi.reg.1 hP.ne'
  have hwp : w.params = p := p.initial_params _ _
  let a := w.change.map.symm m
  have he : w.change.map a = m := w.change.map.apply_symm_apply _
  have ha : a.2=m.2/p.A := by
    have h := w.ordinate a
    rw [he] at h
    change m.2=a.2/(1/p.A) at h
    have ht := hi.reg.1
    field_simp at h ⊢
    linarith only [h]
  have hm' : d.field.eval a = 0 := by
    apply w.change.symm.equilibrium
    rwa [hwp]
  have hu : 1 < a.2 := by rw [ha,lt_div_iff₀ hi.reg.1,one_mul];exact hy
  have hK : d.K < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hi.reg.1
  have hsize : 1+2*d.q ≤ (4-2*d.q)*(-d.K) := by
    have hx := (div_le_iff₀ (show 0 < 1+p.A by linarith [hi.reg.1])).mp hlim
    change 1+2*p.q ≤ (4-2*p.q)*(-(-1/p.A))
    rw [neg_div,neg_neg,one_div,←div_eq_mul_inv,le_div_iff₀ hi.reg.1]
    unfold Params.pStar Params.k at hx
    linarith only [hx]
  have hc : (d.field.nest a).encard ≤ 2 := by
    have ha' := zero_lt_one.trans hu
    apply expansion_two ha' (weakTime_pos hK hu).le
    intro t ht x hx hh hn
    obtain ⟨v⟩ := expansion_roots hK hP ha' ht.1
    obtain ⟨hr,hm,heq⟩ := expansion_bounds v hP hu ht
    let A := d.recenter a t
    have hya : (A.map a).2 = a.2 := add_zero _
    have hB : (d.expanded a t).B < 0 := neg_one_lt_zero
    have he' := (d.expand_stationary a t).mpr hm'
    have hmark := A.equilibrium he'
    have hq : v.params.q = p.q := rfl
    have hC : v.params.C = p.C := by change p.C/(-1)^2 = _;norm_num
    have hp := hi.transport hq hC (div_pos v.hr v.hs)
    have hs := expansion_limit v hP (show 2*p.q < 1 by linarith [hi.hi]) hu ht hsize
    have hhit := recenter_hit hh
    obtain ⟨hd,hdd⟩ := recenter_deriv he' ha' hx hh
    rw [hd] at hn
    have hlt : v.r < a.2 := hm.lt_of_ne fun h =>
      hn.not_gt (v.weak_hit hB hp.reg (fun he => hp.weak_repels he (.inl hs)) hmark (hya.trans h.symm) hx hhit)
    have ht' : t < d.weakTime a := ht.2.lt_of_ne (mt heq.mpr hlt.ne)
    rw [hd,hdd]
    exact ⟨ht',v.neutral_hit hB hp.reg hp.index (test _ hq hC hp hs) hmark (hlt.trans_eq hya.symm) hx hhit⟩
  have ht := w.change.nest_count a
  rw [he,hwp] at ht
  exact ht.symm.trans_le hc

end FourCycles.Saddle.LowIndex
