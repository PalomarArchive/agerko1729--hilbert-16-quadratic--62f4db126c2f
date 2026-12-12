module

public import FourCycles.OneWork

@[expose] public section

/-!
# The work test for low indices, Lemma 7.8

For m = k/q ≥ 2 and A ≤ m we rescale the two paired positions
to have equal heights at the reference radius m. An elementary
moment bound controls the change of their relative weights in
the endpoint derivative. This avoids differentiating with
respect to the frequency in the hyperbolic parametrization.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params}

def index (p : Params) := p.k/p.q

structure Pair (p : Params) (l n : ℝ) : Prop where
  pos : 0 < l
  lower : l < p.A
  upper : p.A < n
  equal : height p l = height p n

namespace Pair
variable {l n : ℝ} (h : Pair p l n)

include h
theorem high : 0 < n := h.pos.trans (h.lower.trans h.upper)
theorem final (hp : p.saddleRange) : left p (height p l) = l ∧ right p (height p l) = n :=
  ⟨left_inv p hp h.pos h.lower.le, by rw [h.equal,right_inv p hp h.upper.le]⟩

theorem earlier (hp : p.saddleRange) {t : ℝ} (ht : t ∈ Ioc 0 (height p l)) :
    Pair p (left p t) (right p t) ∧ height p (left p t) = t := by
  obtain ⟨h₁,h₂,h₃,_⟩ := left_spec p hp h.pos h.lower ht
  obtain ⟨h₄,_,h₅,_⟩ := right_spec p hp h.upper (h.equal ▸ ht)
  exact ⟨⟨h.pos.trans_le h₁,h₂,h₄,h₃.trans h₅.symm⟩,h₃⟩

theorem earlier_lt (hp : p.saddleRange) {t : ℝ} (ht : t ∈ Ioo 0 (height p l)) :
    l < left p t ∧ right p t < n := by
  obtain ⟨h',he⟩ := h.earlier hp ⟨ht.1,ht.2.le⟩
  constructor
  · by_contra! ho
    have hu := (height_anti p hp).antitoneOn ⟨h'.pos,h'.lower.le⟩ ⟨h.pos,h.lower.le⟩ ho
    rw [he] at hu
    exact ht.2.not_ge hu
  · by_contra! ho
    have hu := (height_mono p hp).monotoneOn h.upper.le h'.upper.le ho
    rw [← h.equal,← h'.equal,he] at hu
    exact ht.2.not_ge hu

theorem values (hq : -1 < p.q) : F p l = F p n := by
  have he := h.equal
  rw [height_eq p hq.ne'] at he
  linarith only [he]

theorem cont (hp : p.saddleRange) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (f ∘ left p) (Icc 0 (height p l)) ∧
    ContinuousOn (f ∘ right p) (Icc 0 (height p l)) := by
  have hr := right_cont p hp h.upper
  rw [← h.equal] at hr
  constructor
  · apply hf.comp (left_cont p hp h.pos h.lower)
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h'
    · rw [left_zero p hp]; exact hp.1
    exact (h.earlier hp ⟨h',ht.2⟩).1.pos
  · apply hf.comp hr
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h'
    · rw [right_zero p hp]; exact hp.1
    exact (h.earlier hp ⟨h',ht.2⟩).1.high

end Pair

def relative (p : Params) := J p ∘ right p / J p ∘ left p

private theorem logD (hp : p.saddleRange) (hq : 0 < p.q) (hA : p.A = index p)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ p.A) :
    -F p x*(Jd p x/heightD p x)/(J p x) = -p.k/(1+p.q) +
      (1-3*p.q)/(p.k*(1+p.q)) * (x*(x-p.A)/(1+x)^2) := by
  have hs := S_pos p hx
  have hk := hp.2.1
  unfold F K Jd heightD J
  field_simp
  rw [hA]
  unfold index
  field_simp
  unfold Params.k
  ring

theorem relative_cont (hp : p.saddleRange) {l n : ℝ} (h : Pair p l n) :
    ContinuousOn (relative p) (Icc 0 (height p l)) := by
  have hJ : ContinuousOn (J p) (Ioi 0) := fun _ hx => (J_deriv p hx).continuousAt.continuousWithinAt
  obtain ⟨hc,hc'⟩ := h.cont hp hJ
  apply hc'.div hc
  intro x hx
  change J p (left p x) ≠ 0
  rcases hx.1.eq_or_lt with rfl | ht
  · rw [left_zero p hp]; exact (J_pos p hp.1).ne'
  exact (J_pos p (h.earlier hp ⟨ht,hx.2⟩).1.pos).ne'

theorem relative_rate (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (ha : p.A = index p) {l n x : ℝ} (h : Pair p l n) (hx : x ∈ Ioo 0 (height p l)) :
    ∃ d, 0 < d ∧ HasDerivAt (relative p) ((1-3*p.q)*d) x := by
  have hF : F p p.A ≤ 0 := by
    apply initial_nonpos hp hq hk
    rw [ha]
    exact div_le_div_of_nonneg_left hk.le hq (by linarith)
  obtain ⟨h',he⟩ := h.earlier hp ⟨hx.1,hx.2.le⟩
  let L := left p x
  let N := right p x
  have hl : 0 < L := h'.pos
  have hn : 0 < N := h'.high
  have hjl := J_pos p hl
  have hjn := J_pos p hn
  have hL := (J_deriv p hl).comp x (left_spec p hp h.pos h.lower ⟨hx.1,hx.2.le⟩).2.2.2
  have hR := (J_deriv p hn).comp x (right_spec p hp h.upper ⟨hx.1,hx.2.le.trans h.equal.le⟩).2.2.2
  have hder := hR.div hL hjl.ne'
  change HasDerivAt (relative p) _ x at hder
  have hEq : F p L = F p N := h'.values (by linarith)
  have hFL : 0 < -F p L := by
    rw [height_eq p (by linarith)] at he
    linarith only [hF,he,hx.1]
  let z := N*(N-p.A)/(1+N)^2 - L*(L-p.A)/(1+L)^2
  have hz : 0 < z := sub_pos.mpr
    ((div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hl (sub_neg.mpr h'.lower)) (by positivity)).trans
      (div_pos (mul_pos hn (sub_pos.mpr h'.upper)) (by positivity)))
  have h₁ := logD hp hq ha hl h'.lower.ne
  have h₂ := logD hp hq ha hn h'.upper.ne'
  rw [← hEq] at h₂
  have hh : -F p L*(Jd p N/heightD p N/J p N-Jd p L/heightD p L/J p L) =
      (1-3*p.q)/(p.k*(1+p.q))*z := by
    unfold z; linear_combination h₂-h₁
  refine ⟨J p N/J p L/(-F p L) * (z/(p.k*(1+p.q))),by positivity,?_⟩
  convert! hder using 1
  change _ = (Jd p N/heightD p N*J p L - J p N*(Jd p L/heightD p L))/(J p L)^2
  rw [show (1-3*p.q)*(J p N/J p L/(-F p L)*(z/(p.k*(1+p.q)))) =
    J p N/J p L/(-F p L)*((1-3*p.q)/(p.k*(1+p.q))*z) by ring,← hh]
  have hne : F p L ≠ 0 := (neg_pos.mp hFL).ne
  field_simp

theorem relative_mono (hp : p.saddleRange) (hq : 0 < p.q) (hq' : p.q ≤ 1/3)
    (ha : p.A = index p) {l n : ℝ} (h : Pair p l n) :
    MonotoneOn (relative p) (Icc 0 (height p l)) := by
  have hk : 0 < p.k := by unfold Params.k; linarith
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (relative_cont hp h)
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d,_,hd⟩ := relative_rate hp hq hk ha h hx
    exact hd.differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨d,hpos,hd⟩ := relative_rate hp hq hk ha h hx
  rw [hd.deriv]
  exact mul_nonneg (by linarith) hpos.le

def wing (p : Params) (R U y : ℝ) := J p y*(y+U)*((y-R)/(y-p.A))
def ratioU (p : Params) (U l n : ℝ) := (J p n/J p l)*((n+U)/(l+U))

theorem Pair.wing_difference {l n R U : ℝ} (h : Pair p l n) (hu : 0 < U) :
    wing p R U n-wing p R U l =
      J p l*(l+U)*(ratioU p U l n*(1-(R-p.A)/(n-p.A))-(1+(R-p.A)/(p.A-l))) := by
  have := J_pos p h.pos
  have := add_pos h.pos hu
  have hn := sub_pos.mpr h.upper
  have hl := sub_pos.mpr h.lower
  have hl' := sub_neg.mpr h.lower
  unfold wing ratioU
  field_simp [hl'.ne]
  ring

theorem Pair.ge {l n : ℝ} (h : Pair p l n) (hp : p.saddleRange)
    (hm : MonotoneOn (relative p) (Icc 0 (height p l))) : 1 ≤ J p n/J p l := by
  have hh := (height_pos p hp h.pos h.lower.ne).le
  have h' := hm (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp only [relative,Pi.div_apply,Function.comp_apply,left_zero p hp,right_zero p hp,
    div_self (J_pos p hp.1).ne',(h.final hp).1,(h.final hp).2] at h'
  exact h'

theorem Pair.ratio_gt {l n U : ℝ} (h : Pair p l n) (hp : p.saddleRange) (hu : 0 < U)
    (hm : MonotoneOn (relative p) (Icc 0 (height p l))) : 1 < ratioU p U l n := by
  have hr : 1 < (n+U)/(l+U) := (one_lt_div (add_pos h.pos hu)).mpr (by linarith [h.lower,h.upper])
  have hh := mul_le_mul_of_nonneg_right (h.ge hp hm) (zero_lt_one.trans hr).le
  exact hr.trans_le (by simpa only [ratioU,one_mul] using hh)

private theorem benchmark_gap {l n R U : ℝ} (h : Pair p l n) (hp : p.saddleRange) (hu : 0 < U)
    (hm : MonotoneOn (relative p) (Icc 0 (height p l)))
    (he : wing p R U n ≤ wing p R U l) {t : ℝ} (ht : t ∈ Ioo 0 (height p l)) :
    wing p R U (right p t) < wing p R U (left p t) := by
  obtain ⟨h',he'⟩ := h.earlier hp ⟨ht.1,ht.2.le⟩
  obtain ⟨hl,hn⟩ := h.earlier_lt hp ht
  let L := left p t
  let N := right p t
  let e := ratioU p U l n
  let e' := ratioU p U L N
  let d := R-p.A
  have hd : 0 < n-p.A := sub_pos.mpr h.upper
  have hd' : 0 < p.A-l := sub_pos.mpr h.lower
  have hnd : 0 < N-p.A := sub_pos.mpr h'.upper
  have hld : 0 < p.A-L := sub_pos.mpr h'.lower
  have hW := sub_nonpos.mpr he
  rw [h.wing_difference hu] at hW
  have hW' : e*(1-d/(n-p.A)) ≤ 1+d/(p.A-l) :=
    sub_nonpos.mp (nonpos_of_mul_nonpos_right hW (mul_pos (J_pos p h.pos) (add_pos h.pos hu)))
  have he₀ : 1 < e := h.ratio_gt hp hu hm
  have he₁ : 0 < e' := mul_pos (div_pos (J_pos p h'.high) (J_pos p h'.pos))
    (div_pos (add_pos h'.high hu) (add_pos h'.pos hu))
  have hd₀ : 0 < d := by
    by_contra! hq
    have h₁ := div_nonpos_of_nonpos_of_nonneg hq hd.le
    have h₂ := div_nonpos_of_nonpos_of_nonneg hq hd'.le
    linarith only [mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans he₀).le h₁,h₂,hW',he₀]
  have he₂ : e' ≤ e := by
    have hj := hm ⟨ht.1.le,ht.2.le⟩ (right_mem_Icc.mpr (ht.1.trans ht.2).le) ht.2.le
    simp only [relative,Pi.div_apply,Function.comp_apply,(h.final hp).1,(h.final hp).2] at hj
    have hb : (N+U)/(L+U) ≤ (n+U)/(l+U) := by
      apply div_le_div₀ (add_pos h.high hu).le (by linarith) (add_pos h.pos hu) (by linarith)
    exact mul_le_mul hj hb (div_pos (add_pos h'.high hu) (add_pos h'.pos hu)).le
      (div_pos (J_pos p h.high) (J_pos p h.pos)).le
  apply sub_neg.mp
  rw [h'.wing_difference hu]
  apply mul_neg_of_pos_of_neg (mul_pos (J_pos p h'.pos) (add_pos h'.pos hu))
  apply sub_neg.mpr
  change e'*(1-d/(N-p.A)) < 1+d/(p.A-L)
  have hN := div_lt_div_of_pos_left hd₀ hnd (show N-p.A < n-p.A by linarith)
  have hL := div_lt_div_of_pos_left hd₀ hld (show p.A-L < p.A-l by linarith)
  by_cases hv : 1-d/(n-p.A) < 0
  · linarith only [mul_neg_of_pos_of_neg he₁ (show 1-d/(N-p.A)<0 by linarith only [hv,hN]),
      div_pos hd₀ hld]
  linarith only [hW',hN,hL,mul_lt_mul_of_pos_left hN he₁,
    mul_le_mul_of_nonneg_right he₂ (le_of_not_gt hv)]

theorem benchmark_test {l n R U : ℝ} (h : Pair p l n) (hp : p.saddleRange) (hu : 0 < U)
    (hm : MonotoneOn (relative p) (Icc 0 (height p l)))
    {f : ℝ → ℝ} (df : ∀ y, 0 < y → HasDerivAt f ((S p y)^2*(y-R)*(y+U)/y^3) y)
    (hwork : f l ≤ f n) : wing p R U l < wing p R U n := by
  by_contra! he
  obtain ⟨hc,hc'⟩ := h.cont hp (fun y hy => (df y hy).continuousAt.continuousWithinAt)
  have hd (y : ℝ) (hy : 0 < y) (hne : y ≠ p.A) :
      HasDerivAt f (wing p R U y*heightD p y) y := by
    convert! df y hy using 1
    unfold wing J heightD
    field_simp
  have h₀ := height_pos p hp h.pos h.lower.ne
  have hh := rises h₀ (hc.sub hc') (by
    intro t ht
    obtain ⟨h',_⟩ := h.earlier hp ⟨ht.1,ht.2.le⟩
    have hl := (hd _ h'.pos h'.lower.ne).comp t
      (left_spec p hp h.pos h.lower ⟨ht.1,ht.2.le⟩).2.2.2
    have hn := (hd _ h'.high h'.upper.ne').comp t
      (right_spec p hp h.upper ⟨ht.1,ht.2.le.trans h.equal.le⟩).2.2.2
    rw [mul_assoc,mul_inv_cancel₀ (heightD_ne p h'.pos h'.lower.ne),mul_one] at hl
    rw [mul_assoc,mul_inv_cancel₀ (heightD_ne p h'.high h'.upper.ne'),mul_one] at hn
    change 0 < deriv (f ∘ left p - f ∘ right p) t
    rw [(hl.sub hn).deriv,sub_pos]
    exact benchmark_gap h hp hu hm he ht)
  simp only [Pi.sub_apply,Function.comp_apply,left_zero p hp,right_zero p hp,(h.final hp).1,
    (h.final hp).2,sub_self,sub_pos] at hh
  exact hwork.not_gt hh

/-! ## Transport to the reference radius -/

def move (p : Params) (M : ℝ) := { p with A := M }

theorem move_range (hp : p.saddleRange) {M : ℝ} (hM : 0 < M) : (move p M).saddleRange :=
  ⟨hM,hp.2⟩

theorem Pair.of_equal {l n : ℝ} (hp : p.saddleRange) (hl : 0 < l) (hln : l < n)
    (h : height p l = height p n) : Pair p l n := by
  have hl' : l < p.A := by
    by_contra! hh
    exact h.not_lt (height_mono p hp hh (hh.trans hln.le) hln)
  have hn' : p.A < n := by
    by_contra! hh
    exact h.symm.not_lt (height_anti p hp ⟨hl,hl'.le⟩ ⟨hl.trans hln,hh⟩ hln)
  exact ⟨hl,hl',hn',h⟩

theorem moment_upper (hp : p.saddleRange) (hq : 0 < p.q)
    {l n : ℝ} (hl : 0 < l) (hln : l < n) : mass p n - mass p l +
      l*n*(moment' p n -moment' p l) < (l+n)*(moment p n-moment p l) := by
  let f := fun x => (l+n)*moment p x - mass p x - l*n*moment' p x
  have hder {x : ℝ} (hx : 0 < x) : HasDerivAt f ((x-l)*(n-x)*S p x/x^3) x := by
    convert! (((momentD hq.ne' hx).const_mul (l+n)).sub (massD hp.2.1 hx)).sub
      ((momentD' (by linarith) hx).const_mul (l*n)) using 1
    unfold rate; field_simp; ring
  have h : f l < f n := by
    apply rises hln (fun x hx => (hder (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := hl.trans hx.1
    rw [(hder hx').deriv]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      (S_pos p hx')) (pow_pos hx' 3)
  unfold f at h
  linarith only [h]

theorem potential_mean {x : ℝ} (hp : p.saddleRange) (hq : 0 < p.q) (hx : 0 < x) :
    F p x = p.A*(moment p x+moment' p x) - (mass p x+moment p x) := by
  unfold F K moment moment' mass
  field_simp [hp.2.1]
  ring

theorem scaled_potential {x M u : ℝ} (hp : p.saddleRange) (hq : 0 < p.q)
    (hx : 0 < x) (hu : 0 < u) :
    F (move p M) (u*x) = S p u/u^2 *
      (M*(u*moment p x+moment' p x) - u*(u*mass p x+moment p x)) := by
  unfold F K
  change (u*x)^p.k*(-1/p.k + (1-M)/(p.q*(u*x))-M/((1+p.q)*(u*x)^2)) = _
  rw [Real.mul_rpow hu.le hx.le]
  unfold mass moment moment' S
  field_simp [hp.2.1]
  ring

private theorem enlarge {A M r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hM : A ≤ M) (hA : A*(1+t) = 1+r) : ∃ u : ℝ, 1 ≤ u ∧ M*(u+t) = u*(1+u*r) := by
  have hA' : 0 < A := pos_of_mul_pos_left (by rw [hA]; positivity) (by linarith : 0 ≤ 1+t)
  have hM' := hA'.trans_le hM
  let z := M*(1+t)/r
  have hz : z*r = M*(1+t) := div_mul_cancel₀ _ hr.ne'
  let f := fun u => u*(1+u*r)-M*(u+t)
  have hh := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ 1+t)
  have hz' : 1 ≤ z := (le_div_iff₀ hr).mpr (by linarith only [hh,hA])
  have h₁ : f 1 ≤ 0 := by unfold f; linarith only [hA,hh]
  have h₂ : 0 ≤ f z := by
    unfold f
    rw [hz]
    linarith only [hz',mul_nonneg (mul_pos hM' ht).le (sub_nonneg.mpr hz')]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hz' hf.continuousOn ⟨h₁,h₂⟩
  exact ⟨u,hu.1,(sub_eq_zero.mp he).symm⟩

private theorem endpoint_weight {l n A M r t u : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hu : 1 ≤ u) (hln : l < n) (hm : r+l*n*t < l+n)
    (hA : A*(1+t) = 1+r) (hM : M*(u+t) = u*(1+u*r)) :
    (M-u*l)*(n-A)*(1+u*l)*(1+n) ≤ (A-l)*(u*n-M)*(1+l)*(1+u*n) := by
  have hu' : 0 < u := by linarith
  have h₁ := sub_pos.mpr hln
  have h₂ := sub_nonneg.mpr hu
  have h₃ : 0 < l+n-r-l*n*t := by linarith
  rw [← sub_nonneg, show (A-l)*(u*n-M)*(1+l)*(1+u*n)-(M-u*l)*(n-A)*(1+u*l)*(1+n) =
      u*(n-l)*(u-1)*(r*u+t+u+1)*(l+n-r-l*n*t)/((1+t)*(t+u)) by
        rw [(eq_div_iff (by positivity : 1+t ≠ 0)).mpr hA,
          (eq_div_iff (by positivity : u+t ≠ 0)).mpr hM]
        field_simp
        ring]
  positivity

theorem Pair.enlarge {l n M : ℝ} (h : Pair p l n) (hp : p.saddleRange)
    (hq : 0 < p.q) (hk : 0 < p.k) (hm : p.A ≤ M) :
    ∃ u : ℝ, 1 ≤ u ∧ Pair (move p M) (u*l) (u*n) ∧
      (M-u*l)*(n-p.A)*(1+u*l)*(1+n) ≤ (p.A-l)*(u*n-M)*(1+l)*(1+u*n) := by
  let a := mass p n - mass p l
  let b := moment p n - moment p l
  let c := moment' p n - moment' p l
  have hln := h.lower.trans h.upper
  have ha : 0 < a := sub_pos.mpr (div_lt_div_of_pos_right (Real.rpow_lt_rpow h.pos.le hln hk) hk)
  obtain ⟨hc,hbc,_⟩ := moment_bounds h.pos hln (by linarith) hq.ne'
  change 0 < c at hc
  have hb : 0 < b := (mul_pos h.pos hc).trans hbc
  let r := a/b
  let t := c/b
  have hr : 0 < r := div_pos ha hb
  have ht : 0 < t := div_pos hc hb
  have hF := h.values (by linarith)
  rw [potential_mean hp hq h.pos,potential_mean hp hq h.high] at hF
  have hA : p.A*(1+t) = 1+r := by
    unfold t r; field_simp
    unfold a b c; linarith only [hF]
  have hmo : r+l*n*t < l+n := by
    unfold r t; field_simp
    unfold a b c; linarith only [moment_upper hp hq h.pos hln]
  obtain ⟨u,hu,he⟩ := One.enlarge hr ht hm hA
  refine ⟨u,hu,?_,endpoint_weight hr ht hu hln hmo hA he⟩
  have hu' := zero_lt_one.trans_le hu
  apply Pair.of_equal (move_range hp (hp.1.trans_le hm)) (mul_pos hu' h.pos)
    (mul_lt_mul_of_pos_left hln hu')
  have he' : F (move p M) (u*l) = F (move p M) (u*n) := by
    rw [scaled_potential hp hq h.pos hu',scaled_potential hp hq h.high hu']
    congr 1
    unfold t r at he
    field_simp at he
    unfold a b c at he
    linarith only [he]
  have hq' : (move p M).q ≠ -1 := by change p.q ≠ -1; linarith
  rw [height_eq _ hq']
  dsimp only
  rw [he']

private theorem wing_scale {x M u R U : ℝ} (hx : 0 < x) (hu : 0 < u)
    (he : x ≠ p.A) (he' : u*x ≠ M) :
    wing (move p M) (u*R) (u*U) (u*x) =
      S p u*u^2*((1+x)*(x-p.A)/((1+u*x)*(u*x-M)))*wing p R U x := by
  unfold wing J
  change (u*x)^p.k/(1+u*x)*(u*x+u*U)*((u*x-u*R)/(u*x-M)) = _
  rw [Real.mul_rpow hu.le hx.le]
  unfold S
  field_simp

theorem work_low (hp : p.saddleRange) {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : 0 < b.d) (hq' : p.q ≤ 1/3) (hA : p.A ≤ index p) : workIncreasing p b := by
  intro l n hl hlA hAn he hw
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  let M := index p
  let v := move p M
  have hM : 0 < M := hp.1.trans_le hA
  have hv : v.saddleRange := move_range hp hM
  have pair : Pair p l n := ⟨hl,hlA,hAn,he⟩
  have hn := pair.high
  obtain ⟨u,hu,hpair,hwt⟩ := pair.enlarge hp hq hk hA
  change Pair v (u*l) (u*n) at hpair
  have hu' := zero_lt_one.trans_le hu
  have hs := S_pos p hu'
  have hbu := b.u_pos
  let f := fun x => (S p u)^2/b.u * work p b (x/u)
  have hf : f (u*l) ≤ f (u*n) := by
    unfold f
    rw [mul_div_cancel_left₀ _ hu'.ne',mul_div_cancel_left₀ _ hu'.ne']
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hder (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((S v x)^2*(x-u*b.ρ)*(x+u*b.S)/x^3) x := by
    have hd := ((work_deriv (b := b) hp (div_pos hx hu')).comp x
      ((hasDerivAt_id x).div_const u)).const_mul ((S p u)^2/b.u)
    convert! hd using 1
    rw [show S p (x/u) = S v x / S p u by
      change (x/u)^p.k = x^p.k/u^p.k; rw [Real.div_rpow hx.le hu'.le]]
    field_simp
  have hb := benchmark_test hpair hv (mul_pos hu' b.S_pos)
    (relative_mono hv hq hq' rfl hpair) hder hf
  have hl' : u*l < M := hpair.lower
  have hn' : M < u*n := hpair.upper
  let c := fun y => (1+y)*(y-p.A)/((1+u*y)*(u*y-M))
  have hc : 0 < c n := div_pos (mul_pos (by positivity) (sub_pos.mpr hAn))
    (mul_pos (by positivity) (sub_pos.mpr hn'))
  have hw' : c n ≤ c l := by
    unfold c
    rw [show (1+l)*(l-p.A)/((1+u*l)*(u*l-M)) =
      (1+l)*(p.A-l)/((1+u*l)*(M-u*l)) by
        rw [show u*l-M = -(M-u*l) by ring,show l-p.A = -(p.A-l) by ring,mul_neg,mul_neg,neg_div_neg_eq],
      div_le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hn'))
        (mul_pos (by positivity) (sub_pos.mpr hl'))]
    linarith only [hwt]
  rw [wing_scale hl hu' hlA.ne hl'.ne,wing_scale hn hu' hAn.ne' hn'.ne'] at hb
  have hwing : wing p b.ρ b.S l < wing p b.ρ b.S n := by
    have ha : p.A < b.ρ := h.A ▸ sub_pos.mp hd
    have hlw : 0 < wing p b.ρ b.S l := mul_pos (mul_pos (J_pos p hl) (add_pos hl b.S_pos))
      (div_pos_of_neg_of_neg (sub_neg.mpr (hlA.trans ha)) (sub_neg.mpr hlA))
    have hh : c l * wing p b.ρ b.S l < c n * wing p b.ρ b.S n := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ S p u*u^2 by positivity)
      simpa only [c,mul_assoc] using hb
    exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hw' hlw.le).trans_lt hh) hc.le
  rw [represented_force h hl hlA.ne,represented_force h hn hAn.ne',pair.values (by linarith)]
  unfold Positive.Profile.Q
  rw [h.A]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hwing b.u_pos) _

theorem low_work_unique {b : Positive.Profile} (h : Positive.Represents p b) (hp : p.saddleRange)
    (hd : 0 < b.d) (hq' : p.q ≤ 1/3) (hA : p.A ≤ index p) (hA' : p.k/(1+p.q) ≤ p.A)
    {m : Plane} (hr : RegularNest p m) : (p.field.nest m).Subsingleton :=
  hr.of_duration (.inr (work_duration h hp (initial_nonpos hp (h.q ▸ b.q_pos)
    (sub_pos.mpr (h.q ▸ b.q_lt)) hA') hd (work_low hp h hd hq' hA)))

end
end FourCycles.One
