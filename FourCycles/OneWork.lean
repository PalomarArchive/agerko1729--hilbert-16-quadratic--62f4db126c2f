module

public import FourCycles.CorrectedRoots
public import FourCycles.Work
public import FourCycles.SaddleFlight

@[expose] public section

/-!
# Work and dilation in the positive chart, §7.2

An upper bound for the height controls the possible decrease of J.
Consequently J divided by height is increasing in the ordinate on
the left wing. For a source with F(A) ≤ 0 this gives the required
dilation directly.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params}

theorem initial_F (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) :
    F p p.A = S p p.A * (p.k-(1+p.q)*p.A) / (p.k*p.q*(1+p.q)*p.A) := by
  have hA := hp.1
  unfold F K
  field_simp
  unfold Params.k
  ring

theorem initial_nonpos (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hA : p.k/(1+p.q) ≤ p.A) : F p p.A ≤ 0 := by
  have hA' := hp.1
  rw [initial_F hp hq hk]
  rw [div_le_iff₀ (by linarith : 0 < 1+p.q)] at hA
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (S_pos p hA').le (by linarith only [hA])) (by positivity)

theorem height_upper (hp : p.saddleRange) (hq : 0 < p.q)
    {x : ℝ} (hx : 0 < x) (hxA : x < p.A) :
    height p x < -(p.A-x)*(moment p x+moment' p x) := by
  let f := fun t => height p t + (p.A-t)*(moment p t+moment' p t)
  have hq₁ : 0 < 1+p.q := by linarith
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt f (-(moment p t+moment' p t)) t := by
    convert! (height_derivative p hp ht).add (((hasDerivAt_const t p.A).sub (hasDerivAt_id t)).mul
      ((momentD hq.ne' ht).add (momentD' hq₁.ne' ht))) using 1
    simp only [Pi.add_apply,Pi.sub_apply,id_eq,heightD]
    field_simp
    ring
  have h : f x < f p.A := by
    apply rises hxA (fun y hy => (hd (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    intro y hy
    have h := hx.trans hy.1
    have hyS := S_pos p h
    rw [(hd h).deriv,neg_pos]
    exact add_neg (div_neg_of_pos_of_neg hyS (mul_neg_of_pos_of_neg h (neg_neg_of_pos hq)))
      (div_neg_of_neg_of_pos (neg_neg_of_pos hyS) (by positivity))
  unfold f at h
  rw [height_zero p] at h
  linarith only [h]

theorem weight_dilate (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    {x : ℝ} (hx : 0 < x) (hxA : x < p.A) :
    J p x*heightD p x < Jd p x*height p x := by
  have h₁ := J_pos p hx
  have h₂ := heightD_left p hx hxA
  have h₃ := height_pos p hp hx hxA.ne
  rcases le_or_gt 0 (Jd p x) with h | h
  · exact (mul_neg_of_pos_of_neg h₁ h₂).trans_le (mul_nonneg h h₃.le)
  have h₄ := mul_lt_mul_of_neg_left (height_upper hp hq hx hxA) h
  apply lt_of_lt_of_le _ h₄.le
  apply sub_pos.mp
  have hs := S_pos p hx
  have hd := sub_pos.mpr hxA
  have hq₁ : 0 < 1+p.q := by linarith
  rw [show Jd p x*(-(p.A-x)*(moment p x+moment' p x))-J p x*heightD p x =
    (S p x)^2*(p.A-x)/(x^3*(1+x)^2) *
      (1+p.k/(1+p.q)+x*(1+1/(1+p.q)+p.k/p.q)) by
    unfold Jd J moment moment' heightD
    field_simp
    ring]
  positivity

theorem ratio_increasing (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) :
    StrictMonoOn (fun y => J p y / height p y) (Ioo 0 p.A) := by
  have hd {x : ℝ} (hx : x ∈ Ioo 0 p.A) :=
    (J_deriv p hx.1).div (height_derivative p hp hx.1) (height_pos p hp hx.1 hx.2.ne).ne'
  intro x hx y hy hxy
  apply rises hxy (fun t ht => (hd ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩).continuousAt.continuousWithinAt)
  intro t ht
  have ht' : t ∈ Ioo 0 p.A := ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  change 0 < deriv (J p / height p) t
  rw [(hd ht').deriv]
  exact div_pos (sub_pos.mpr (weight_dilate hp hq hk ht'.1 ht'.2))
    (sq_pos_of_pos (height_pos p hp ht'.1 ht'.2.ne))

variable {b : Positive.Profile}

theorem represented_force (h : Positive.Represents p b) {x : ℝ} (hx : 0 < x) (hne : x ≠ p.A) :
    W p x = -p.γ*F p x + b.u * (J p x*(x+b.S)*b.Q x) := by
  rw [Positive.correction_force p (h.q ▸ b.q_pos) (h.q ▸ b.q_lt) (h.A ▸ b.A_pos) hx hne,
    h.correction_eq,Positive.Profile.Q, h.A]
  unfold J
  field_simp

theorem represented_ratio (h : Positive.Represents p b) (hp : p.saddleRange)
    (hF : F p p.A ≤ 0) (hd : 0 < b.d) :
    StrictMonoOn (fun y => W p y / height p y) (Ioo 0 p.A) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hγ : 0 < p.γ := by rw [← Positive.gamma_eq]; exact (Positive.gamma_bounds hq).1
  have he (x : ℝ) (hx : x ∈ Ioo 0 p.A) :
      W p x / height p x = p.γ + (-p.γ*F p p.A)/height p x +
        b.u*((J p x / height p x)*(x+b.S)*b.Q x) := by
    have hv := height_pos p hp hx.1 hx.2.ne
    have hFx : F p x = F p p.A-height p x := by rw [height_eq p (by linarith)]; ring
    rw [represented_force h hx.1 hx.2.ne,hFx]
    field_simp
    ring
  intro x hx y hy hxy
  have h₁ := height_pos p hp hx.1 hx.2.ne
  have h₂ := height_pos p hp hy.1 hy.2.ne
  have ht := height_anti p hp ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ hxy
  have ha : 0 ≤ -p.γ*F p p.A := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hγ.le) hF
  have hb' : -p.γ*F p p.A/height p x ≤ -p.γ*F p p.A/height p y :=
    div_le_div_of_nonneg_left ha h₂ ht.le
  have hx' : x < b.A := h.A.symm ▸ hx.2
  have hy' : y < b.A := h.A.symm ▸ hy.2
  have hu := ratio_increasing hp hq hk hx hy hxy
  have hyo := div_pos (J_pos p hy.1) h₂
  have hv : (J p x / height p x)*(x+b.S) < (J p y / height p y)*(y+b.S) :=
    (mul_lt_mul_of_pos_right hu (add_pos hx.1 b.S_pos)).trans
      (mul_lt_mul_of_pos_left (by linarith) hyo)
  have hw := (mul_lt_mul_of_pos_right hv (zero_lt_one.trans (b.Q_left_gt hx' hd))).trans
    (mul_lt_mul_of_pos_left (b.Q_left_inc hxy hy' hd) (mul_pos hyo (add_pos hy.1 b.S_pos)))
  change W p x/height p x < W p y/height p y
  rw [he x hx,he y hy]
  linarith only [hb',mul_lt_mul_of_pos_left hw b.u_pos]

theorem flight_ratio (h : Positive.Represents p b) (hp : p.saddleRange)
    (hF : F p p.A ≤ 0) (hd : 0 < b.d) (z : Flights p) :
    StrictAntiOn (fun t => W p (z.l t)/t) (Ioc 0 z.i.h) := by
  intro x hx y hy hxy
  obtain ⟨hx₁,hx₂,he₁⟩ := z.left x hx
  obtain ⟨hy₁,hy₂,he₂⟩ := z.left y hy
  have hu : z.l y < z.l x := by
    by_contra! hle
    have he := (height_anti p hp).antitoneOn ⟨hx₁,hx₂.le⟩ ⟨hy₁,hy₂.le⟩ hle
    rw [he₁,he₂] at he
    exact hxy.not_ge he
  simpa only [he₁,he₂] using represented_ratio h hp hF hd ⟨hy₁,hy₂⟩ ⟨hx₁,hx₂⟩ hu

/-! ## A common primitive of the corrected forces -/

def I₀ (p : Params) (x : ℝ) := -(S p x)^2 / (2*p.q*x^2)
def I₁ (p : Params) (x : ℝ) :=
  if 1-2*p.q = 0 then Real.log x else (S p x)^2 / ((1-2*p.q)*x)
def I₂ (p : Params) (x : ℝ) := (S p x)^2/(2*p.k)
def work (p : Params) (b : Positive.Profile) (x : ℝ) :=
  b.u*(I₂ p x +(b.S-b.ρ)*I₁ p x-b.S*b.ρ*I₀ p x)

theorem I₀_deriv (hp : p.saddleRange) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (I₀ p) ((S p x)^2/x^3) x := by
  have hq := hp.2.2.1
  convert! ((S_deriv p hx).pow 2).neg.div (((hasDerivAt_id x).pow 2).const_mul (2*p.q))
    (show 2*p.q*x^2 ≠ 0 by positivity) using 1
  simp only [Sd,id_eq,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  unfold Params.k
  ring

theorem I₁_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt (I₁ p) ((S p x)^2/x^2) x := by
  by_cases h : 1-2*p.q=0
  · have he : I₁ p = Real.log := by funext y; unfold I₁; rw [ite_eq_left h]
    rw [he,show (S p x)^2/x^2 = x⁻¹ by
      rw [S,show p.k = 1/2 by unfold Params.k; linarith only [h],← Real.sqrt_eq_rpow,
        Real.sq_sqrt hx.le]
      field_simp]
    exact Real.hasDerivAt_log hx.ne'
  have he : I₁ p = fun x => (S p x)^2/((1-2*p.q)*x) := by
    funext y; unfold I₁; rw [ite_eq_right h]
  rw [he]
  convert! ((S_deriv p hx).pow 2).div ((hasDerivAt_id x).const_mul (1-2*p.q))
    (mul_ne_zero h hx.ne') using 1
  simp only [Sd,id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  unfold Params.k
  ring

theorem I₂_deriv (hp : p.saddleRange) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (I₂ p) ((S p x)^2/x) x := by
  have hk := hp.2.1
  convert! ((S_deriv p hx).pow 2).div_const (2*p.k) using 1
  simp only [Sd,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

theorem work_deriv (hp : p.saddleRange) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (work p b) (b.u*(S p x)^2*(x-b.ρ)*(x+b.S)/x^3) x := by
  convert! (((I₂_deriv hp hx).add ((I₁_deriv (p := p) hx).const_mul (b.S-b.ρ))).sub
    ((I₀_deriv hp hx).const_mul (b.S*b.ρ))).const_mul b.u using 1
  field_simp
  ring

theorem work_entry (hp : p.saddleRange) {l n : ℝ} (hl : 0 < l) (hln : l < n) (hn : n ≤ b.ρ) :
    work p b n < work p b l := by
  have h := rises hln (fun x hx =>
    (work_deriv (b := b) hp (hl.trans_le hx.1)).neg.continuousAt.continuousWithinAt) (by
      intro x hx
      have hx' := hl.trans hx.1
      rw [(work_deriv (b := b) hp hx').neg.deriv,neg_pos]
      have hs := S_pos p hx'
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos b.u_pos (sq_pos_of_pos hs)) (sub_neg.mpr (hx.2.trans_le hn)))
        (add_pos hx' b.S_pos)) (pow_pos hx' 3))
  exact neg_lt_neg_iff.mp h

theorem work_force (h : Positive.Represents p b) (hp : p.saddleRange)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ p.A) :
    HasDerivAt (work p b) ((W p x+p.γ*F p x)*heightD p x) x := by
  convert! work_deriv (b := b) hp hx using 1
  rw [represented_force h hx hne,Positive.Profile.Q,h.A]
  unfold J heightD
  field_simp
  ring

def netWork (p : Params) (b : Positive.Profile) :=
  work p b ∘ right p - work p b ∘ left p

theorem net_zero (hp : p.saddleRange) : netWork p b 0 = 0 := by
  simp only [netWork,Pi.sub_apply,Function.comp_apply,right_zero p hp,left_zero p hp,sub_self]

theorem net_at (hp : p.saddleRange) (z : Flights p) {t : ℝ} (ht : t ∈ Ioc 0 (min z.i.h z.e.h)) :
    left p t = z.l t ∧ right p t = z.n t := by
  obtain ⟨hl,hlA,he₁⟩ := z.left t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  obtain ⟨hAn,he₂⟩ := z.right t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  exact ⟨(congrArg (left p) he₁.symm).trans (left_inv p hp hl hlA.le),
    (congrArg (right p) he₂.symm).trans (right_inv p hp hAn.le)⟩

theorem net_cont (hp : p.saddleRange) (z : Flights p) :
    ContinuousOn (netWork p b) (Icc 0 (min z.i.h z.e.h)) := by
  let d := min z.i.h z.e.h
  have hd := lt_min z.i.h_pos z.e.h_pos
  obtain ⟨hl,hlA,he₁⟩ := z.left d ⟨hd,min_le_left _ _⟩
  obtain ⟨hAn,he₂⟩ := z.right d ⟨hd,min_le_right _ _⟩
  have hc : ContinuousOn (work p b) (Ioi 0) :=
    fun _ hx => (work_deriv hp hx).continuousAt.continuousWithinAt
  have h₁ := left_cont p hp hl hlA
  have h₂ := right_cont p hp hAn
  rw [he₁] at h₁
  rw [he₂] at h₂
  apply ContinuousOn.sub (hc.comp h₂ ?_) (hc.comp h₁ ?_)
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · rw [right_zero p hp]; exact hp.1
    rw [(net_at hp z ⟨h,ht.2⟩).2]
    exact hp.1.trans (z.right t ⟨h,ht.2.trans (min_le_right _ _)⟩).1
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · rw [left_zero p hp]; exact hp.1
    rw [(net_at hp z ⟨h,ht.2⟩).1]
    exact (z.left t ⟨h,ht.2.trans (min_le_left _ _)⟩).1

theorem net_deriv (h : Positive.Represents p b) (hp : p.saddleRange) (z : Flights p)
    {t : ℝ} (ht : t ∈ Ioc 0 (min z.i.h z.e.h)) :
    HasDerivAt (netWork p b) (W p (z.n t) - W p (z.l t)) t := by
  obtain ⟨hl,hlA,he₁⟩ := z.left t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  obtain ⟨hAn,he₂⟩ := z.right t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  obtain ⟨hL,hR⟩ := net_at hp z ht
  have h₁ := Saddle.left_deriv p hp hl hlA
  have h₂ := Saddle.right_deriv p hp hAn
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hn := hp.1.trans hAn
  have hL' := work_force h hp hl hlA.ne
  have hR' := work_force h hp hn hAn.ne'
  rw [← hL] at hL'
  rw [← hR] at hR'
  have he := (hR'.comp t h₂).sub (hL'.comp t h₁)
  have hq := h.q ▸ b.q_pos
  rw [height_eq p (by linarith)] at he₁ he₂
  have hF : F p (z.n t) = F p (z.l t) := by linarith only [he₁,he₂]
  rw [hL,hR,hF,mul_assoc,mul_inv_cancel₀ (heightD_ne p hn hAn.ne'),mul_one,
    mul_assoc,mul_inv_cancel₀ (heightD_ne p hl hlA.ne),mul_one,add_sub_add_right_eq_sub] at he
  exact he

/-- From any positive source shift, the accumulated difference is negative
somewhere in the open common interval. -/
theorem net_entry (h : Positive.Represents p b) (hp : p.saddleRange)
    (hd : 0 < b.d) (z : Flights p) :
    ∃ t ∈ Ioo 0 (min z.i.h z.e.h), netWork p b t < 0 := by
  let d := min z.i.h z.e.h
  have hd' := lt_min z.i.h_pos z.e.h_pos
  obtain ⟨hAn,he⟩ := z.right d ⟨hd',min_le_right _ _⟩
  have hr : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hAn hr)
  let t := height p y
  have ht : 0 < t := height_pos p hp (hp.1.trans hy) hy.ne'
  have ht' : t < d := (height_mono p hp hy.le hAn.le (lt_of_lt_of_le hy' (min_le_left _ _))).trans_eq he
  obtain ⟨hl,hlA,_⟩ := z.left t ⟨ht,ht'.le.trans (min_le_left _ _)⟩
  have hR : right p t = y := right_inv p hp hy.le
  refine ⟨t,⟨ht,ht'⟩,?_⟩
  change work p b (right p t) - work p b (left p t) < 0
  rw [hR,(net_at hp z ⟨ht,ht'.le⟩).1,sub_neg]
  exact work_entry hp hl (hlA.trans hy) (hy'.le.trans (min_le_right _ _))

/-- Reduction to an endpoint inequality between work and force. -/
def workIncreasing (p : Params) (b : Positive.Profile) : Prop :=
  ∀ l n, 0 < l → l < p.A → p.A < n → height p l = height p n →
    work p b l ≤ work p b n → W p l < W p n

private def initialWork (h : Positive.Represents p b) (hp : p.saddleRange) (z : Flights p)
    {d : ℝ} (hm : d ≤ min z.i.h z.e.h) (hf : ∀ t ∈ Ioo 0 d, netWork p b t < 0) :
    z.i.Work z.e d where
  left := hm.trans (min_le_left _ _)
  right := hm.trans (min_le_right _ _)
  primitive := -netWork p b
  cont := (net_cont hp z).neg.mono (Icc_subset_Icc_right hm)
  start := by simp [net_zero hp]
  positive x hx := neg_pos.mpr (hf x hx)
  rate x hx := by
    have he := (net_deriv h hp z ⟨hx.1,hx.2.le.trans hm⟩).neg
    rwa [neg_sub] at he

theorem work_cut (h : Positive.Represents p b) (hp : p.saddleRange) (hd : 0 < b.d)
    (hi : workIncreasing p b) (z : Flights p) :
    ∃ c ∈ Ioo 0 (min z.i.h z.e.h), Nonempty (z.i.Work z.e c) ∧ netWork p b c = 0 ∧
      ∀ x ∈ Ioo c (min z.i.h z.e.h), W p (z.l x) < W p (z.n x) := by
  let d := min z.i.h z.e.h
  have hd' := lt_min z.i.h_pos z.e.h_pos
  have hc {t : ℝ} (ht : t ∈ Ioc 0 d) (hf : 0 ≤ netWork p b t) :
      W p (z.l t) < W p (z.n t) := by
    obtain ⟨hl,hlA,he₁⟩ := z.left t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
    obtain ⟨hAn,he₂⟩ := z.right t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
    obtain ⟨h₁,h₂⟩ := net_at hp z ht
    change 0 ≤ work p b (right p t)-work p b (left p t) at hf
    rw [h₁,h₂,sub_nonneg] at hf
    exact hi _ _ hl hlA hAn (he₁.trans he₂.symm) hf
  have grow {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ d) (hf : 0 ≤ netWork p b x) :
      0 < netWork p b y := by
    have ht {t : ℝ} (ht : t ∈ Icc x y) : t ∈ Ioc 0 d := ⟨hx.trans_le ht.1,ht.2.trans hy⟩
    apply upcross hxy (fun t hmem => (net_deriv h hp z (ht hmem)).differentiableAt) _ hf
    intro t hmem hzero
    rw [(net_deriv h hp z (ht hmem)).deriv,sub_pos]
    exact hc (ht hmem) hzero.ge
  have hn : ∃ y ∈ Ioo 0 d, 0 ≤ netWork p b y := by
    by_contra! hf
    exact (lt_irrefl d) ((initialWork h hp z le_rfl hf).before_turn z.common.symm hd')
  obtain ⟨x,hx,hfx⟩ := net_entry h hp hd z
  obtain ⟨y,hy,hfy⟩ := hn
  obtain ⟨c,hc',hfc⟩ := isPreconnected_Ioo.intermediate_value hx hy
    ((net_cont (b := b) hp z).mono Ioo_subset_Icc_self) ⟨hfx.le,hfy⟩
  have before (t : ℝ) (ht : t ∈ Ioo 0 c) : netWork p b t < 0 :=
    lt_of_not_ge (fun he => (grow ht.1 ht.2 hc'.2.le he).ne' hfc)
  refine ⟨c,hc',⟨initialWork h hp z hc'.2.le before⟩,hfc,?_⟩
  intro t ht
  exact hc ⟨hc'.1.trans ht.1,ht.2.le⟩ (grow hc'.1 ht.1 ht.2.le hfc.ge).le

theorem shift_residue (h : Positive.Represents p b) (hd : 0 < b.d) : p.α < 0 := by
  have hA := h.A ▸ b.A_pos
  apply neg_of_mul_neg_right _ (by linarith : 0 ≤ 1+p.A)
  rw [h.shift_eq]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos b.u_pos) hd)
    (add_pos hA b.S_pos)

theorem work_duration (h : Positive.Represents p b) (hp : p.saddleRange)
    (hF : F p p.A ≤ 0) (hd : 0 < b.d) (hi : workIncreasing p b) (z : Flights p) :
    z.e.duration < z.i.duration := by
  obtain ⟨c,hc,⟨u⟩,_,ha⟩ := work_cut h hp hd hi z
  refine u.duration_ratio z.common.symm hc.1 (fun x hx => (ha x hx).le)
    (fun x hx => z.restoring_left (shift_residue h hd).le _ ⟨hc.1.trans hx.1,hx.2.le⟩) ?_
  exact (flight_ratio h hp hF hd z).antitoneOn.mono (fun x hx => ⟨hc.1.trans hx.1,hx.2.le⟩)

end
end FourCycles.One
