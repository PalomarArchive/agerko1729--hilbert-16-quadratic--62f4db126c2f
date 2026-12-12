module

public import FourCycles.FrequencyRoot
public import FourCycles.HighSource

@[expose] public section

/-!
# The two normalized work moments (§7.2)

In log coordinates both moments are ratios of hyperbolic sines.
The removable singularity at m = 1 is the logarithmic primitive.
-/

namespace FourCycles.SinhPair
open Real Set Filter FourCycles.One FourCycles.Saddle
open scoped Topology
noncomputable section

def P (j x : ℝ) := if j = 0 then x else sinh (j*x)/j
theorem P_eq {j x : ℝ} (hj : j ≠ 0) : P j x = sinh (j*x)/j := ite_eq_right hj
theorem P_abs (j x : ℝ) : P |j| x = P j x := by
  rcases le_or_gt 0 j with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_neg h,P_eq (neg_ne_zero.mpr h.ne),P_eq h.ne,neg_mul,sinh_neg,neg_div_neg_eq]

theorem P_pos {j x : ℝ} (hx : 0 < x) (hj : 0 ≤ j) : 0 < P j x := by
  rcases hj.eq_or_lt with rfl | hj
  · simpa only [P,ite_eq_left] using hx
  rw [P_eq hj.ne']
  exact div_pos (sinh_pos_iff.mpr (mul_pos hj hx)) hj

theorem P_deriv {j x : ℝ} (hx : 0 < x) (hj : 0 ≤ j) :
    HasDerivAt (P j) (P j x*a x j/x) x := by
  rcases hj.eq_or_lt with rfl | hj
  · have he : P 0 = id := by funext t; simp [P]
    rw [he,show a x 0=1 from ite_eq_left rfl,id_eq,mul_one,div_self hx.ne']
    exact hasDerivAt_id _
  have hs := sinh_pos_iff.mpr (mul_pos hj hx)
  rw [P_eq hj.ne',a_eq hj,show P j = fun t => sinh (j*t)/j from funext (fun _ => P_eq hj.ne')]
  convert! (((hasDerivAt_sinh (j*x)).comp x ((hasDerivAt_id x).const_mul j)).div_const j) using 1
  unfold G H; field_simp

variable {p : Params} {l n : ℝ}

def factor (p : Params) (l n : ℝ) := 2*(Z p l n / Y l n)^2/p.q

theorem moments (hq : 0 < p.q) (hk : 0 < p.k) (hl : 0 < l) (hn : 0 < n) :
    let x := X p l n
    let y := Y l n
    let z := factor p l n
    I₀ p n-I₀ p l = z * P 2 x ∧
    I₁ p n-I₁ p l = z*y * P |m p-1| x ∧
    I₂ p n-I₂ p l = z*y^2 * P (2*m p) x := by
  let x := X p l n
  let y := Y l n
  let z := Z p l n
  let v := exp (m p*x)
  let u := exp x
  have hm : 0 < m p := div_pos hk hq
  have hm' : m p*p.q=p.k := div_mul_cancel₀ _ hq.ne'
  have hy : 0 < y := exp_pos _
  have hz : 0 < z := exp_pos _
  have hv : 0 < v := exp_pos _
  have hu : 0 < u := exp_pos _
  obtain ⟨he,hf,hg,hh⟩ := exponents hq hl hn
  change n = y*(v*u) at he
  change l = y/(v*u) at hf
  change S p n = z*v at hg
  change S p l = z/v at hh
  change I₀ p n-I₀ p l = 2*(z/y)^2/p.q * P 2 x ∧
    I₁ p n-I₁ p l = 2*(z/y)^2/p.q*y * P |m p-1| x ∧
    I₂ p n-I₂ p l = 2*(z/y)^2/p.q*y^2 * P (2*m p) x
  refine ⟨?_,?_,?_⟩
  · have he' : sinh (2*x) = (u^2-(u^2)⁻¹)/2 := by
      rw [sinh_eq,exp_neg,show 2*x=x+x by ring,exp_add,pow_two]
    rw [I₀,I₀,hg,hh,he,hf,P_eq (by norm_num),he']
    field_simp; ring
  · have hmq : 1-2*p.q=(m p-1)*p.q := by unfold Params.k at hm'; linarith only [hm']
    rw [P_abs,I₁,I₁,hmq]
    by_cases h : m p-1=0
    · have hk' : p.k=1/2 := by
        rw [h,zero_mul] at hmq
        unfold Params.k; linarith only [hmq]
      have he' : z^2=y := by
        unfold z Z y Y
        rw [hk',pow_two,← exp_add]
        congr 1; ring
      rw [h,zero_mul,ite_eq_left rfl,ite_eq_left rfl,P,ite_eq_left rfl,div_pow,he']
      unfold x X
      field_simp
    have hnz := mul_ne_zero h hq.ne'
    have he' : sinh ((m p-1)*x) = (v/u-(v/u)⁻¹)/2 := by
      rw [sinh_eq,exp_neg,show (m p-1)*x=m p*x-x by ring,exp_sub]
    rw [ite_eq_right hnz,ite_eq_right hnz,hg,hh,he,hf,P_eq h,he']
    field_simp
  · have he' : sinh (2*m p*x) = (v^2-(v^2)⁻¹)/2 := by
      rw [sinh_eq,exp_neg,show 2*m p*x=m p*x+m p*x by ring,exp_add,pow_two]
    rw [I₂,I₂,hg,hh,← hm',P_eq (by positivity),he']
    field_simp

def w (p : Params) (l n : ℝ) := Y l n*P |m p-1| (X p l n)/P 2 (X p l n)
def E (p : Params) (l n : ℝ) := (Y l n)^2*P (2*m p) (X p l n)/P 2 (X p l n)

theorem normalized (hq : 0 < p.q) (hk : 0 < p.k) (hl : 0 < l) (hln : l < n) :
    0 < I₀ p n-I₀ p l ∧ 0 < w p l n ∧ 0 < E p l n ∧
    I₁ p n-I₁ p l = w p l n*(I₀ p n-I₀ p l) ∧
    I₂ p n-I₂ p l = E p l n*(I₀ p n-I₀ p l) := by
  have hx := X_pos hq hl hln
  have hm : 0 < m p := div_pos hk hq
  have hz : 0 < factor p l n := by unfold factor Z Y; positivity
  have hy : 0 < Y l n := exp_pos _
  have hv := P_pos hx (show (0:ℝ) ≤ 2 by norm_num)
  have hw := P_pos hx (abs_nonneg (m p-1))
  have hE := P_pos hx (show 0 ≤ 2*m p by positivity)
  obtain ⟨he,he₁,he₂⟩ := moments hq hk hl (hl.trans hln)
  rw [he,he₁,he₂]
  unfold w E
  refine ⟨by positivity,by positivity,by positivity,?_,?_⟩ <;> field_simp

theorem w_le (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (hA : m p ≤ p.A) (h : Pair p l n) : w p l n ≤ p.A := by
  have hq' : 0 < p.q := by linarith
  let f := fun t => I₁ p t - p.A*I₀ p t
  have hf {t : ℝ} (ht : 0 < t) : HasDerivAt f (J p t * heightD p t) t := by
    convert! (I₁_deriv ht).sub ((I₀_deriv hp ht).const_mul p.A) using 1
    unfold J heightD; field_simp
  have ht := height_pos p hp h.pos h.lower.ne
  obtain ⟨hc₁,hc₂⟩ := h.cont hp (fun _ hz => (hf hz).continuousAt.continuousWithinAt)
  have hh := Excursion.rises ht (hc₁.sub hc₂) (by
    intro t ht
    have hj := (h.earlier hp ⟨ht.1,ht.2.le⟩).1
    have hd := high_pair hp hk hq hA hj
    have hu := sub_pos.mpr (Real.rpow_lt_rpow hj.pos.le (hj.lower.trans hj.upper) hk)
    have hneg := (div_neg_iff.mp hd).resolve_left (fun hv => hv.2.not_gt hu)
    have h₁ := (left_spec p hp h.pos h.lower ⟨ht.1,ht.2.le⟩).2.2.2
    have h₂ := (right_spec p hp h.upper ⟨ht.1,ht.2.le.trans_eq h.equal⟩).2.2.2
    change 0 < deriv (f ∘ left p - f ∘ right p) t
    rw [(((hf hj.pos).comp t h₁).sub ((hf hj.high).comp t h₂)).deriv,
      mul_inv_cancel_right₀ (heightD_left p hj.pos hj.lower).ne,
      mul_inv_cancel_right₀ (heightD_right p hj.high hj.upper).ne',sub_pos]
    exact sub_neg.mp hneg.1)
  simp only [Pi.sub_apply,Function.comp_apply,left_zero p hp,right_zero p hp,
    (h.final hp).1,(h.final hp).2,sub_self] at hh
  obtain ⟨hv,_,_,he,_⟩ := normalized hq' hk h.pos (h.lower.trans h.upper)
  apply le_of_mul_le_mul_right _ hv
  unfold f at hh
  linarith only [he,hh]

theorem w_scale {M u : ℝ} (hl : 0 < l) (hn : 0 < n) (hu : 0 < u) :
    w (move p M) (u*l) (u*n) = u*w p l n := by
  have hx : X (move p M) (u*l) (u*n) = X p l n := by
    unfold X
    rw [log_mul hu.ne' hn.ne',log_mul hu.ne' hl.ne']
    change p.q*_ = _
    ring
  have hy : Y (u*l) (u*n) = u*Y l n := by
    unfold Y
    rw [log_mul hu.ne' hn.ne',log_mul hu.ne' hl.ne',
      show (log u+log n+(log u+log l))/2=log u+(log n+log l)/2 by ring,exp_add,exp_log hu]
  unfold w
  rw [hx,hy,show m (move p M)=m p from rfl]
  ring

theorem scale_radius (hp : p.saddleRange) (hq : 0 < p.q) (h : Pair p l n)
    {M u : ℝ} (hu : 1 ≤ u) (h' : Pair (move p M) (u*l) (u*n)) : M ≤ p.A*u^2 := by
  have hu' := zero_lt_one.trans_le hu
  have hA := hp.1
  let b := moment p n-moment p l
  let c := moment' p n-moment' p l
  obtain ⟨hc,hbc,_⟩ := moment_bounds h.pos (h.lower.trans h.upper) (by linarith) hq.ne'
  change 0 < c at hc
  have hb : 0 < b := (mul_pos h.pos hc).trans hbc
  have he := h.values (by linarith)
  have hf := h'.values (show -1 < p.q by linarith)
  rw [potential_mean hp hq h.pos,potential_mean hp hq h.high] at he
  rw [scaled_potential hp hq h.pos hu',scaled_potential hp hq h.high hu'] at hf
  have hg := mul_left_cancel₀ (div_pos (S_pos p hu') (sq_pos_of_pos hu')).ne' hf
  have hid : (p.A*u^2-M)*(u*b+c) = u*(u-1)*(u*p.A+1)*b := by
    unfold b c
    linear_combination hg - u^2*he
  have hv : 0 ≤ (p.A*u^2-M)*(u*b+c) := by rw [hid]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hv (by positivity))

theorem w_sqrt (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (hA : p.A ≤ m p) (h : Pair p l n) : w p l n ≤ sqrt (m p*p.A) := by
  have hq' : 0 < p.q := by linarith
  have hm : 0 < m p := div_pos hk hq'
  have ha := hp.1
  have hw := (normalized hq' hk h.pos (h.lower.trans h.upper)).2.1
  obtain ⟨u,hu,h',_⟩ := h.enlarge hp hq' hk hA
  have hu' := zero_lt_one.trans_le hu
  have hv := w_le (move_range hp hm) hq hk (show m (move p (m p)) ≤ (move p (m p)).A from le_rfl) h'
  rw [w_scale h.pos h.high hu'] at hv
  change u*w p l n ≤ m p at hv
  have hg := scale_radius hp hq' h hu h'
  apply (le_sqrt hw.le (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu')
  linarith only [pow_le_pow_left₀ (mul_pos hu' hw).le hv 2,mul_le_mul_of_nonneg_left hg hm.le]

end
end FourCycles.SinhPair
