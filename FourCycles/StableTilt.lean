module

public import FourCycles.StableRight
public import FourCycles.StableLeft
public import FourCycles.StableShift

@[expose] public section

/-! # Exclusion by the slope test on a displaced line (§9) -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
variable {p : Params} {ν x y t l n m r i j δ : ℝ} {b : Positive.Profile}

def tilt (p : Params) : Prop :=
  2 < index p → p.γ*Peak.shiftCoeff (index p) ≤ (-p.θ)*index p*(index p+2)

def offset (p : Params) (ν x y : ℝ) := p.γ*((-F p x)/ν+F p y)
def quot (p : Params) (δ t : ℝ) := (H p t-δ)^3/D1 p t

namespace Mix
variable (w : Mix p)
include w

theorem gamma : 0 < p.γ := by
  rw [←Positive.gamma_eq]
  exact (Positive.gamma_bounds w.q).1

theorem tilt_of_single (hc : 1+4*p.k*p.C ≤ 0) : tilt p := by
  intro hm
  let m := index p
  have hv : 0 < m-2 := sub_pos.mpr hm
  have h₁ : 0 < m := w.idx
  have h₂ : 0 < 2*m-1 := by linarith
  have h₃ := w.gamma
  have hθ := w.theta
  have hγ : p.γ = (m+2)/(m+3)^2 := by
    rw [←Positive.gamma_eq,Positive.γ,w.frac_index.1]
    change _ = (index p+2)/(index p+3)^2
    have := w.idx
    field_simp;ring
  have hbound : (m+1)^3 ≤ 4*m*(-p.θ)*(m+3)^2 := by
    rw [w.frac_index.2] at hc
    change 1+4*(m/(m+1))*p.C ≤ 0 at hc
    have hh : m+1+4*m*p.C ≤ 0 := by field_simp at hc;linarith only [hc]
    rw [theta_eq,hγ,w.frac_index.2]
    change _ ≤ 4*m*(-(p.C+(m+2)/(m+3)^2/(m/(m+1))))*(m+3)^2
    field_simp
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg (m+3))]
  change p.γ*Peak.shiftCoeff m ≤ (-p.θ)*m*(m+2)
  rw [hγ,Peak.shiftCoeff]
  have hf : 4*(m+1)*(m-2) ≤ (2*m-1)^2 := by linarith
  have hl := mul_le_mul_of_nonneg_right hbound (show 0 ≤ (m+1)*(m-2) by positivity)
  have hr := mul_le_mul_of_nonneg_left hf (show 0 ≤ m*(-p.θ)*(m+3)^2 by positivity)
  have he : 0 < m*2-1 := by linarith
  field_simp
  linarith only [hl,hr]

theorem quot_d (ht : 0 < t) (he : t ≠ p.A) (hd : 0 < D1 p t) :
    HasDerivAt (quot p δ)
      (((H p t-δ)*D2 p t-3*D1 p t^2)*heightD p t*(H p t-δ)^2/D1 p t^2) t := by
  apply ((((w.Hd ht he).sub_const δ).pow 3).div (w.Dd ht he) hd.ne').congr_deriv
  norm_num;ring

theorem tail_left (hx : x ∈ Ioo 0 p.A) (he : 0 < D1 p x) (ht : t ∈ Ioc 0 x) :
    0 < D1 p t := by
  rcases ht.2.eq_or_lt with rfl | hh
  · exact he
  apply sub_pos.mpr
  by_contra! hs
  exact (sub_pos.mp he).not_gt (upward w.toConditions ht.1 hh hx.2 le_rfl hs)

theorem left_quot (h : Positive.Represents p b) (hd : b.d < 0) (s : Flights p)
    (hm : 2 ≤ index p) (hx : x ∈ Ioo 0 2) (he : 0 < D1 p x) :
    MonotoneOn (quot p 0) (Ioc 0 x) := by
  have hxa := (hx.2.trans_le hm).trans w.station
  have hl (t : ℝ) (ht : t ∈ Ioc 0 x) := w.tail_left ⟨hx.1,hxa⟩ he ht
  have hh (t : ℝ) (ht : t ∈ Ioc 0 x) := w.quot_d (δ := 0) ht.1 (ht.2.trans_lt hxa).ne (hl t ht)
  apply (strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun t ht => (hh t ht).continuousAt.continuousWithinAt) ?_).monotoneOn
  intro t ht'
  have ht := interior_subset ht'
  rw [(hh t ht).deriv,sub_zero]
  have hf := w.left_minor h hd s hm ⟨ht.1,ht.2.trans_lt hx.2⟩
  have hg := heightD_left p ht.1 (ht.2.trans_lt hxa)
  have hu := mul_pos_of_neg_of_neg (sub_neg.mpr hf) hg
  have hv := hl t ht
  have hi := w.left_pos ⟨ht.1,ht.2.trans_lt hxa⟩ hv.le
  positivity

theorem right_second (hm : 2 ≤ index p) (ht : p.A < t) : 0 < D2 p t :=
  div_pos (large_rise w.toConditions w.high ((hm.trans w.station.le).trans ht.le)
    ht.ne' (hm.trans w.station.le)) (heightD_right p (w.A.trans ht) ht)

theorem right_test (hm : 2 ≤ index p) (ht : p.A < t) (hp : 1+2*index p < t)
    (hr : δ < roof p t) (hs : 0 < D1 p t) :
    0 < H p t-δ ∧ 3*D1 p t^2 < (H p t-δ)*D2 p t := by
  have hd := w.right_second hm ht
  have hh := (w.right_minor hm ht hp hs).trans (mul_lt_mul_of_pos_right
    (sub_lt_sub_left hr (H p t)) hd)
  exact ⟨pos_of_mul_pos_left ((by positivity : 0 < 3*D1 p t^2).trans hh) hd.le,hh⟩

theorem right_quot (hm : 2 ≤ index p) (ht : p.A < x) (hp : 1+2*index p < x)
    (hr : δ < roof p x) (hxy : x ≤ y) (he : 0 < D1 p y) : quot p δ x ≤ quot p δ y := by
  have h₀ (t : ℝ) (h : t ∈ Icc x y) := ht.trans_le h.1
  have h₁ (t : ℝ) (h : t ∈ Icc x y) := w.Dd (w.A.trans (h₀ t h)) (h₀ t h).ne'
  have hv : AntitoneOn (D1 p) (Icc x y) := by
    apply (strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t h => (h₁ t h).continuousAt.continuousWithinAt) ?_).antitoneOn
    intro t h'
    have h := interior_subset h'
    rw [(h₁ t h).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (w.right_second hm (h₀ t h)))
      (heightD_right p (w.A.trans (h₀ t h)) (h₀ t h))
  have h₂ (t : ℝ) (h : t ∈ Icc x y) := he.trans_le (hv h (right_mem_Icc.mpr hxy) h.2)
  have h₃ (t : ℝ) (h : t ∈ Icc x y) := w.quot_d (δ := δ) (w.A.trans (h₀ t h)) (h₀ t h).ne' (h₂ t h)
  have hg : MonotoneOn (quot p δ) (Icc x y) := by
    apply (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t h => (h₃ t h).continuousAt.continuousWithinAt) ?_).monotoneOn
    intro t h'
    have h := interior_subset h'
    have hh := h₂ t h
    obtain ⟨hl,hu⟩ := w.right_test hm (h₀ t h) (hp.trans_le h.1)
      (hr.trans_le (w.roof_mono (w.A.trans ht) h.1)) hh
    have := heightD_right p (w.A.trans (h₀ t h)) (h₀ t h)
    have := sub_pos.mpr hu
    rw [(h₃ t h).deriv]
    positivity
  exact hg (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

end Mix

theorem Peak.below_roof (h : Peak p ν x y) (w : Mix p) (ht : tilt p) (hm : 2 < index p)
    (hu : (kr p x/kr p y-1)*TailRates.factor (index p) p.A y < Peak.shiftCoeff (index p)) :
    offset p ν x y < roof p y := by
  have hp := w.idx
  have ha := w.A
  have hy := w.A.trans h.right
  have hν := h.nu.1
  have hY := neg_pos.mpr (w.negative hy h.right.ne')
  have hg := w.gamma
  have hh := (h.rates w (hm.trans w.station).le).2
  rw [div_le_iff₀ (mul_pos hν hY)] at hh
  have hi : -F p x/ν ≤ kr p x/kr p y*(-F p y) :=
    (div_le_iff₀ hν).mpr (by linarith only [hh])
  have hz : offset p ν x y ≤ p.γ*(kr p x/kr p y-1)*(-F p y) := by
    unfold offset
    linarith only [mul_le_mul_of_nonneg_left hi hg.le]
  have he := (mul_lt_mul_of_pos_left hu hg).trans_le (ht hm)
  let t := S p y*(index p+1)*y/(index p*(index p+2)*(y+index p*p.A))
  have hS := S_pos p hy
  have hT : 0 < t := by unfold t;positivity
  have he' := mul_lt_mul_of_pos_right he hT
  apply hz.trans_lt
  rw [w.Fval hy]
  convert! he' using 1
  · unfold t TailRates.factor
    field_simp
  unfold t roof
  field_simp

theorem offset_eq (hν : 0 < ν) :
    ν*(H p y-offset p ν x y)-H p x = ν*W p y-W p x := by
  unfold H offset;field_simp;ring

theorem Peak.start (h : Peak p ν x y) (w : Mix p) (u : Positive.Represents p b)
    (hd : b.d < 0) (s : Flights p) (hm : 2 ≤ index p)
    (hr : offset p ν x y < roof p y) :
    quot p 0 x < ν^3*quot p (offset p ν x y) y := by
  have hν := h.nu.1
  let δ := offset p ν x y
  have hs := h.signs w (hm.trans w.station.le)
  have hx : 0 < D1 p x := sub_pos.mpr hs.2.2.2
  have he : D1 p y = D1 p x := by unfold D1;rw [h.eqn]
  have hl := w.left_minor u hd s hm ⟨h.left.1,hs.2.2.1⟩
  have hp := w.left_pos h.left hx.le
  obtain ⟨hy,hv⟩ := w.right_test hm h.right (h.past w hm) hr (he.symm ▸ hx)
  have hcurv : D2 p y ≤ ν*D2 p x := h.curvature
  have hlt : H p x < ν*(H p y-offset p ν x y) := by
    apply lt_of_mul_lt_mul_right _ hs.2.1.le
    rw [he] at hv
    linarith only [hl,hv,mul_le_mul_of_nonneg_left hcurv hy.le]
  unfold quot
  rw [sub_zero,he,←mul_div_assoc,←mul_pow,div_lt_div_iff_of_pos_right hx]
  exact pow_lt_pow_left₀ hlt hp.le (by norm_num)

theorem Peak.excludes_later (h : Peak p ν x y) (w : Mix p) (u : Positive.Represents p b)
    (hd : b.d < 0) (s : Flights p) (hm : 2 ≤ index p)
    (hr : offset p ν x y < roof p y) {x' y' : ℝ}
    (hx : x' ∈ Ioc 0 x) (hy : y ≤ y')
    (he : H p x' = ν*(H p y'-offset p ν x y)) (hu : Saddle.slope p y' ≤ Saddle.slope p x') :
    False := by
  have hν := h.nu.1
  have hs := h.signs w (hm.trans w.station.le)
  have hp : 0 < D1 p x := sub_pos.mpr hs.2.2.2
  have hv := w.tail_left h.left hp hx
  have hgt : D1 p x' ≤ D1 p y' := sub_le_sub_left hu p.γ
  have h₁ := w.left_quot u hd s hm ⟨h.left.1,hs.2.2.1⟩ hp hx (right_mem_Ioc.mpr h.left.1) hx.2
  have h₂ := w.right_quot hm h.right (h.past w hm) hr hy (hv.trans_le hgt)
  have h₃ := (h₁.trans_lt (h.start w u hd s hm hr)).trans_le
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  unfold quot at h₃
  rw [sub_zero,←mul_div_assoc,←mul_pow,←he] at h₃
  have hf := w.left_pos ⟨hx.1,hx.2.trans_lt h.left.2⟩ hv.le
  exact h₃.not_ge (div_le_div_of_nonneg_left (by positivity) hv hgt)

theorem crest_shift (w : Mix p) (u : Positive.Represents p b)
    (hd : b.d < 0) (s : Flights p) (hm : 2 ≤ index p)
    (a : Waves p l n r) (hr : Rows p l n m) (h : a.e.Crest a.i t ν i j)
    (hh : offset p ν (Saddle.left p i) (Saddle.right p j) < roof p (Saddle.right p j)) :
    False := by
  let x := Saddle.left p i
  let y := Saddle.right p j
  have hp : Peak p ν x y := peak a hr w.toConditions h
  have hν := h.nu
  have hi : i ∈ Ioc 0 (a.e.U 0) := ⟨(a.e.Umem h.mem).1.trans h.left.1,h.left.2⟩
  have hj : j ∈ Ioc 0 (a.i.U 0) := ⟨(a.i.Umem h.mem).1.trans h.right.1,h.right.2⟩
  obtain ⟨z,hz,hl,hk,he,hu⟩ := h.later
  have hix := le_add_of_nonneg_right (a := i) hz
  have hjy := le_add_of_nonneg_right (a := j) (div_nonneg hz hν.le)
  have hl' : i+z ∈ Ioc 0 (height p l) := ⟨hi.1.trans_le hix,hl.trans_eq a.he⟩
  have hk' : j+z/ν ∈ Ioc 0 (height p n) := ⟨hj.1.trans_le hjy,hk.trans_eq a.hi⟩
  let x' := Saddle.left p (i+z)
  let y' := Saddle.right p (j+z/ν)
  have hw := w.toConditions.range
  obtain ⟨hx₁,hx₂,hx₃,_⟩ := left_spec p hw hr.low.1 hr.low.2 hl'
  obtain ⟨hy₁,_,hy₃,_⟩ := right_spec p hw hr.high hk'
  have hv := hr.low.1.trans_le hx₁
  have hix' := (left_spec p hw hr.low.1 hr.low.2 (a.he ▸ hi)).2.2.1
  have hjy' := (right_spec p hw hr.high (a.hi ▸ hj)).2.2.1
  have hx : x' ≤ x := by
    by_contra! hlt
    have he := height_anti p hw ⟨hp.left.1,hp.left.2.le⟩ ⟨hv,hx₂.le⟩ hlt
    unfold x at he
    rw [hx₃,hix'] at he
    exact hix.not_gt he
  have hy : y ≤ y' := by
    by_contra! hlt
    have he := height_mono p hw hy₁.le hp.right.le hlt
    unfold y at he
    rw [hy₃,hjy'] at he
    exact hjy.not_gt he
  rw [a.we,a.wi] at he
  rw [a.se,a.si] at hu
  refine hp.excludes_later w u hd s hm hh ⟨hv,hx⟩ hy ?_ hu
  have hg : offset p ν x y = offset p ν x' y' := by
    have hX : height p x' = height p x+z := hx₃.trans (congrArg (·+z) hix'.symm)
    have hY : height p y' = height p y+z/ν := hy₃.trans (congrArg (·+z/ν) hjy'.symm)
    rw [height_eq p (by linarith [w.q] : p.q ≠ -1)] at hX hY
    unfold offset
    congr 1
    field_simp at hY ⊢
    linarith only [hX,hY]
  rw [hg]
  change W p x' = ν*W p y' at he
  linarith only [offset_eq (p := p) (x := x') (y := y') hν, he]

theorem high_curvature (h : Positive.Represents p b) (hd : b.d < 0)
    (ht : threshold p ≤ p.p) (hhi : 15/7 ≤ index p) (hs : tilt p)
    {m : Plane} {r : ℝ} {H : p.saddleRange} (d : Saddle.RayData p H m r)
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hn : deriv (rayReturn p.field m) r = 1) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  obtain ⟨v⟩ := flights d hm hy
  have w := Mix.of_match h hd v ht
  have hq : p.q ≠ -1 := by linarith [w.q]
  let a := d.waves hq hn
  have hrows := rows d hm hy w.alpha
  apply curvature w.toConditions d hm hy hn hq
  apply ordered_large a hrows w.toConditions h hd ht
  intro l ν i j hc
  have hi : 2 < index p := by linarith
  have hpk := peak a hrows w.toConditions hc
  exact crest_shift w h hd v hi.le a hrows hc
    (hpk.below_roof w hs hi (hpk.large_shift w hhi))

end
end FourCycles.One.Stable
