module

public import FourCycles.RadialContinuation
public import FourCycles.SourceRotation

@[expose] public section

/-!
# Opposite roots during radial expansion

The two roots are real and opposite throughout the expansion.
Until the marked trace vanishes, the positive root lies between
one and the marked ordinate. A lower bound on the ratio of
root magnitudes is preserved when (1+2q)(1+bound) ≤ 4.
-/
noncomputable section
open Set
namespace FourCycles.DoubleParams

def weakTime (p : DoubleParams) (a : Plane) := (a.2-1)*(a.2-p.K)/(2*a.2)
variable {p : DoubleParams} {a : Plane} {t : ℝ}

theorem weakTime_pos (hK : p.K < 0) (hm : 1 < a.2) : 0 < p.weakTime a := by
  have := zero_lt_one.trans hm
  have := hK.trans this
  unfold weakTime
  positivity

theorem expansion_roots (hK : p.K < 0) (hP : 0 < 1+2*p.q) (hm : 0 < a.2)
    (ht : 0 ≤ t) : Nonempty (p.expanded a t).Roots := by
  let c := p.expanded a t
  let u := -(1+2*c.q)*c.g
  have hu : 0 < u := by
    have hc : c.g < 0 := sub_neg.mpr ((div_neg_of_neg_of_pos hK hP).trans_le (mul_nonneg ht hm.le))
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hP) hc
  let d := Real.sqrt (c.d^2+4*u)
  have hd : d^2 = c.d^2+4*u := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ d := Real.sqrt_nonneg _
  let r := (d+c.d)/2
  let s := (d-c.d)/2
  have hr : 0 < r := by unfold r;nlinarith only [hd,hp,hu]
  have hs : 0 < s := by unfold s;nlinarith only [hd,hp,hu]
  refine ⟨⟨r,s,hr,hs,neg_ne_zero.mpr one_ne_zero,?_,?_⟩⟩
  · change c.d = -1*(s-r)
    unfold s r
    ring
  change (1+2*c.q)*c.g = -1*s*r
  unfold s r u at *
  linarith only [hd]

variable (w : (p.expanded a t).Roots)

theorem expansion_sum : w.r-w.s = 1+p.K+(1-2*p.q)*t := by
  have := w.sum
  change 1+p.K+(1-2*p.q)*t = -1*(w.s-w.r) at this
  linarith only [this]

theorem expansion_product (hP : 0 < 1+2*p.q) :
    w.r*w.s = -p.K+(1+2*p.q)*t*a.2 := by
  have h := w.prod
  change (1+2*p.q)*(p.K/(1+2*p.q)-t*a.2) = -1*w.s*w.r at h
  rw [mul_sub,mul_div_cancel₀ _ hP.ne'] at h
  linarith only [h]

theorem expansion_factor (hP : 0 < 1+2*p.q) (y : ℝ) :
    (y-w.r)*(y+w.s) = (y-1)*(y-p.K)-t*(2*y+(1+2*p.q)*(a.2-y)) := by
  linear_combination -y*(expansion_sum w) - expansion_product w hP

theorem expansion_bounds (hP : 0 < 1+2*p.q) (ha : 1 < a.2) (ht : t ∈ Icc 0 (p.weakTime a)) :
    1 ≤ w.r ∧ w.r ≤ a.2 ∧ (w.r = a.2 ↔ t = p.weakTime a) := by
  have h₁ := expansion_factor w hP 1
  have h₂ := expansion_factor w hP a.2
  have hr : 1 ≤ w.r := sub_nonpos.mp (nonpos_of_mul_nonpos_left (show (1-w.r)*(1+w.s) ≤ 0 by
    rw [h₁,sub_self,zero_mul,zero_sub]
    have := ht.1
    exact neg_nonpos.mpr (by positivity)) (by linarith [w.hs]))
  have hpos : 0 < 2*a.2 := by linarith
  have h₃ : (a.2-w.r)*(a.2+w.s) = (p.weakTime a-t)*(2*a.2) := by
    rw [sub_mul (p.weakTime a),weakTime,div_mul_cancel₀ _ hpos.ne']
    linarith only [h₂]
  have hh : 0 < a.2+w.s := by linarith [w.hs]
  have hm : w.r ≤ a.2 := sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (h₃.symm ▸ mul_nonneg (sub_nonneg.mpr ht.2) hpos.le) hh)
  refine ⟨hr,hm,?_⟩
  constructor
  · intro he
    rw [he,sub_self,zero_mul] at h₃
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h₃.symm).resolve_right hpos.ne')).symm
  intro he
  have heq : p.weakTime a-t = 0 := sub_eq_zero.mpr he.symm
  rw [heq,zero_mul] at h₃
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right hh.ne')).symm

theorem expansion_ratio (hP : 0 < 1+2*p.q) (ha : 1 < a.2) (ht : t ∈ Icc 0 (p.weakTime a))
    {T : ℝ} (hT : T ∈ Ioc 0 1) (hsize : -p.K*T ≤ 1) (hindex : (1+2*p.q)*(1+T) ≤ 4) :
    T ≤ w.params.A := by
  obtain ⟨hr,hm,_⟩ := expansion_bounds w hP ha ht
  have he := expansion_sum w
  have hb : (2*p.q-1)*t*T ≤ (1-T)*(w.r-1) := by
    rcases le_or_gt (2*p.q) 1 with hi | hi
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) ht.1) hT.1.le).trans
        (mul_nonneg (sub_nonneg.mpr hT.2) (sub_nonneg.mpr hr))
    have heq := expansion_factor w hP w.r
    have hmul : 2*w.r*t ≤ (w.r-1)*(w.r-p.K) := by
      linarith only [heq,mul_nonneg (mul_nonneg ht.1 hP.le) (sub_nonneg.mpr hm)]
    have hu : (w.r-p.K)*T ≤ (1+T)*w.r := by linarith only [hsize,hr]
    have hle : 2*t*T ≤ (w.r-1)*(1+T) := by
      apply le_of_mul_le_mul_left _ w.hr
      linarith only [mul_le_mul_of_nonneg_right hmul hT.1.le,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr)]
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hi.le),
      mul_le_mul_of_nonneg_left hindex (sub_nonneg.mpr hr)]
  change T ≤ w.r/w.s
  rw [le_div_iff₀ w.hs]
  linarith only [hsize,congrArg (·*T) he,hb]

theorem radial_two (hK : p.K < 0) (hq : 1/3 ≤ p.q) (hQ : p.q < 1) (hC : 0 < p.C)
    (he : p.field.eval a = 0) (ha : 1 < a.2)
    (test : ∀ t ∈ Ico 0 (p.weakTime a), ∀ w : (p.expanded a t).Roots,
      w.params.indefinite → w.params.α < 0 → Saddle.WaveTest w.params) :
    (p.field.nest a).encard ≤ 2 := by
  have hy := zero_lt_one.trans ha
  have hP : 0 < 1+2*p.q := by linarith
  apply expansion_two hy (weakTime_pos hK ha).le
  intro t ht x hx hh hn
  obtain ⟨w⟩ := expansion_roots hK hP hy ht.1
  obtain ⟨hr,hm,heq⟩ := expansion_bounds w hP ha ht
  let A := p.recenter a t
  have hya : (A.map a).2 = a.2 := add_zero _
  have hB : (p.expanded a t).B < 0 := neg_one_lt_zero
  have he' := (p.expand_stationary a t).mpr he
  have hmark := A.equilibrium he'
  have hp : w.params.indefinite :=
    ⟨div_pos w.hr w.hs,div_pos hC (sq_pos_of_ne_zero hB.ne),by change 0 < p.q;linarith,hQ⟩
  have hhit := recenter_hit hh
  obtain ⟨hd,hdd⟩ := recenter_deriv he' hy hx hh
  rw [hd] at hn
  have hlt : w.r < a.2 := hm.lt_of_ne fun h =>
    hn.not_gt (w.terminal_hit hB hp hq hmark (hya.trans h.symm) hx hhit)
  have ht' : t < p.weakTime a := ht.2.lt_of_ne (mt heq.mpr hlt.ne)
  rw [hd,hdd]
  exact ⟨ht',w.neutral_hit hB (w.params.saddleRange_of_cases (.inl hp))
    (by change p.q ≠ -1;linarith) (test _ ⟨ht.1,ht'⟩ w hp) hmark (hlt.trans_eq hya.symm) hx hhit⟩

end FourCycles.DoubleParams

namespace FourCycles.Params
variable {p : Params} {m : Plane}

/-- A uniform profile test across the radial deformation suffices.
The index and the leading quadratic coefficient remain fixed. -/
theorem source_radial_two (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    (hm : p.field.eval m = 0) (hy : p.A < m.2)
    (test : ∀ c : Params, c.q = p.q → c.C = p.C → min p.A (p.k/(1+p.q)) ≤ c.A →
      c.indefinite → c.α < 0 → Saddle.WaveTest c) : (p.field.nest m).encard ≤ 2 := by
  let d := p.negativeDouble
  have hP : 0 < 1+2*p.q := by linarith
  let w := p.initialRoots hp.1 hP.ne'
  have hwp : w.params = p := p.initial_params _ _
  let a := w.change.map.symm m
  have he : w.change.map a = m := w.change.map.apply_symm_apply _
  have ha : a.2=m.2/p.A := by
    have h := w.ordinate a
    rw [he] at h
    change m.2=a.2/(1/p.A) at h
    have ht := hp.1
    field_simp at h ⊢
    linarith only [h]
  have hm' : d.field.eval a = 0 := by
    apply w.change.symm.equilibrium
    rwa [hwp]
  have hu : 1 < a.2 := by rw [ha,lt_div_iff₀ hp.1,one_mul];exact hy
  have hK : d.K < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hp.1
  have hk : 0 < p.k := Saddle.k_pos p hp
  have hq' : 0 < 1+p.q := by linarith
  let T := min p.A (p.k/(1+p.q))
  have hT : T ∈ Ioc 0 1 := ⟨lt_min hp.1 (div_pos hk hq'),
    (min_le_right _ _).trans ((div_le_one hq').mpr (by unfold k;linarith))⟩
  have hsize : -d.K*T ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show T ≤ p.A from min_le_left _ _) (neg_pos.mpr hK).le
    have ht := hp.1.ne'
    simpa only [d,negativeDouble,neg_mul,div_mul_cancel₀ _ ht,neg_neg] using h
  have hindex : (1+2*p.q)*(1+T) ≤ 4 := by
    have h := (le_div_iff₀ hq').mp (show T ≤ p.k/(1+p.q) from min_le_right _ _)
    unfold k at h
    linarith only [h,hT.1]
  have hr := DoubleParams.radial_two hK hq hp.2.2.2 hp.2.1 hm' hu (by
    intro t ht z
    refine test z.params rfl ?_ (DoubleParams.expansion_ratio z hP hu (Ico_subset_Icc_self ht) hT hsize hindex)
    change p.C/(-1)^2 = p.C
    norm_num)
  have ht := w.change.nest_count a
  rw [he,hwp] at ht
  exact ht.symm.trans_le hr

theorem source_nonpositive_two (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    (hm : p.field.eval m = 0) (hy : p.A < m.2) (hA : p.k/(1+p.q) ≤ p.A) :
    (p.field.nest m).encard ≤ 2 := by
  apply source_radial_two hp hq hm hy
  intro c hc _ ht hi ha
  rw [min_eq_right hA] at ht
  exact Saddle.nonpositive_test hi ha (hc.symm ▸ hq) (by simpa only [k,hc] using ht)

theorem source_no_four_nonpositive (hp : p.indefinite) (ha : p.α < 0) (hq : 1/3 ≤ p.q)
    (hA : p.k/(1+p.q) ≤ p.A) : ¬p.field.upperFour := by
  rintro ⟨m,hm,_,hf⟩
  have he := ((disk_marks p.field).subset_good (Perko.Chart.strong_mark hf)).1
  have hy := (source_remaining hp ha hq hm hf).2.1
  have hv := (hf.trans (p.field.hyperbolic_count m)).trans (source_nonpositive_two hp hq he hy hA)
  norm_num at hv

end FourCycles.Params
