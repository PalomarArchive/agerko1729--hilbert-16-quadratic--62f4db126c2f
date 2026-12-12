module

public import FourCycles.WingComparison
public import FourCycles.CommonWidths

@[expose] public section

/-!
# Growth of the exterior flight duration in the normal chart

The exterior force has slope less than one quarter. We compare
two ordinary exterior flights at equal accumulated damping. A
small change of the horizontal constant creates a singular term
in the flight equation, controlled by a correction proportional
to physical elapsed time.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory Restoration
open scoped Topology

noncomputable section

namespace Exterior

open Saddle

variable {p : Params}

theorem saddleRange (hp : p.admissible) : p.saddleRange :=
  p.saddleRange_of_positive hp.1 hp.2.1.1 (by linarith [hp.2.1.2.1])

/-- Slope bound of Lemma 5.4, also for weak coefficient inequalities. -/
theorem slope_bound (ha : 0 < p.A) (hq : 0 < p.q) (hk : p.q < 1)
    (ht : 0 < p.θ) (hb : 0 < p.β) (hα : 0 ≤ p.α) (hf : p.f p.p ≤ p.θ/p.β)
    {y : ℝ} (hy : p.A < y) : slope p y < p.γ := by
  have hk' : 0 < p.k := sub_pos.mpr hk
  have hy' := ha.trans hy
  have hpz : p.p < z y := z_order ha hy
  have hz : z y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hh : p.f (z y) < p.θ/p.β := by
    rcases lt_or_ge (z y) p.k with h|h
    · apply lt_of_lt_of_le _ hf
      apply div_lt_div_of_pos_right _ hk'
      exact mul_lt_mul (by linarith) (by linarith) (sub_pos.mpr h) (by linarith)
    · have he : p.f (z y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.le) (sub_nonpos.mpr h)) hk'.le
      exact he.trans_lt (div_pos ht hb)
  have hs := S_pos p hy'
  have hd : 0 < Sd p y := div_pos (mul_pos hk' hs) hy'
  have he : Jd p y = Sd p y * p.f (z y) := by
    unfold Jd Sd Params.f z
    field_simp
    unfold Params.k
    ring
  have hn : poleD p y < 0 := by
    unfold poleD
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity))
      (mul_pos hy' (sq_pos_of_pos (sub_pos.mpr hy)))
  have hu := (lt_div_iff₀ hb).mp hh
  have hr : regularD p y < 0 := by
    rw [regularD,he]
    linarith only [mul_lt_mul_of_pos_right hu hd,mul_nonpos_of_nonneg_of_nonpos hα hn.le]
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hr (heightD_right p hy' hy))

def residual (p : Params) (y : ℝ) := W p y - height p y / 4

theorem decreasing (hp : p.admissible) : StrictAntiOn (residual p) (Ioi p.A) := by
  have hq := hp.2.1.1
  have hθ := hp.2.1.2.2.2
  have hr := saddleRange hp
  have hder (y : ℝ) (hy : p.A < y) :
      HasDerivAt (residual p) (slope p y * heightD p y - heightD p y/4) y :=
    (W_deriv_all p hr (by linarith) (hp.1.trans hy) hy.ne').sub
      ((height_derivative p hr (hp.1.trans hy)).div_const 4)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (hder _ ht).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  rw [(hder _ hy).deriv]
  have h := slope_bound hp.1 hq (by linarith [hp.2.1.2.1]) hθ (hθ.trans hp.2.2.2.1)
    hp.2.2.1.le hp.2.2.2.2.2.le hy
  have ht := heightD_right p (hp.1.trans hy) hy
  have hq' := p.gamma_lt_quarter hr.2.2.2
  linarith only [mul_lt_mul_of_pos_right (h.trans hq') ht]

private theorem incr {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ g t) : f a ≤ f b := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g hab hc hd
  have he : 0 * (b-a) ≤ f b - f a := (le_div_iff₀ (sub_pos.mpr hab)).mp (e ▸ hp _ ht)
  linarith

/-- Cooperative comparison up to the first return. The error budget
is a uniform bound on the time correction, not on its derivative. -/
private theorem cooperative {X Z E : ℝ → ℝ} {T a : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hx : ContinuousOn X (Icc 0 T))
    (hz : ContinuousOn Z (Icc 0 T)) (he : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt X (Z t+X t/2) t)
    (hg : ∀ t ∈ Ioo 0 T, 0 ≤ X t → a ≤ Z t → ∃ d, 0 ≤ d ∧ HasDerivAt (Z+E) d t)
    (hb : ∀ t ∈ Icc 0 T, a + E t < Z 0)
    (h₀ : X 0 = 0) (h₁ : E 0 = 0) : a*T ≤ X T := by
  have step (b : ℝ) (ht : b ∈ Ioc 0 T) (hu : ∀ s ∈ Ioo 0 b, a ≤ Z s) :
      a*b ≤ X b ∧ a < Z b := by
    have pos (s : ℝ) (hs : s ∈ Ioo 0 b) : 0 ≤ X s := by
      have dc : Continuous (fun x : ℝ => Real.exp (-x/2)) := by fun_prop
      let f := fun t => Real.exp (-t/2) * X t
      have c : ContinuousOn f (Icc 0 s) :=
        dc.continuousOn.mul (hx.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2)))
      have d (t : ℝ) (h : t ∈ Ioo 0 s) : HasDerivAt f (Real.exp (-t/2)*Z t) t := by
        convert! (((hasDerivAt_id t).neg.div_const 2).exp.mul
          (hd t ⟨h.1,(h.2.trans hs.2).trans_le ht.2⟩)) using 1
        simp only [Pi.neg_apply,id_eq]
        ring
      have h := incr hs.1 c d (fun t h =>
        mul_nonneg (Real.exp_pos _).le (ha.le.trans (hu _ ⟨h.1,h.2.trans hs.2⟩)))
      simp only [f,h₀,mul_zero] at h
      exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)
    have sub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have sub' (s : ℝ) (hs : s ∈ Ioo 0 b) : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
    obtain ⟨t,hh,h⟩ := exists_hasDerivAt_eq_slope X _ ht.1 (hx.mono sub) (fun t h => hd t (sub' _ h))
    have h' := (eq_div_iff (sub_pos.mpr ht.1).ne').mp h
    have hi := mul_le_mul_of_nonneg_right (show a ≤ Z t+X t/2 by linarith [pos t hh,hu t hh]) ht.1.le
    constructor
    · rw [h₀,sub_zero,sub_zero] at h'
      linarith
    have d (s : ℝ) (hs : s ∈ Ioo 0 b) := hg s (sub' _ hs) (pos _ hs) (hu _ hs)
    have hh := incr ht.1 ((hz.add he).mono sub) (g := deriv (Z+E))
      (fun t h => (d t h).choose_spec.2.differentiableAt.hasDerivAt)
      (fun t h => (d t h).choose_spec.2.deriv.symm ▸ (d t h).choose_spec.1)
    simp only [Pi.add_apply,h₁,add_zero] at hh
    linarith [hb _ ⟨ht.1.le,ht.2⟩]
  refine (step _ ⟨hT,le_rfl⟩ ?_).1
  intro x hh
  by_contra! hu
  let K := Icc 0 T ∩ Z ⁻¹' Iic a
  have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t,ht,hmin⟩ := hc.exists_isMinOn ⟨x,Ioo_subset_Icc_self hh,hu.le⟩ continuousOn_id
  have hpos : 0 < t := ht.1.1.lt_of_ne (by
    intro eq
    have hn : Z t ≤ a := ht.2
    rw [←eq] at hn
    linarith [hb 0 ⟨le_rfl,hT.le⟩])
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : a ≤ Z s := by
    by_contra! hn
    exact hs.2.not_ge (hmin ⟨⟨hs.1.le,hs.2.le.trans ht.1.2⟩,hn.le⟩)
  exact (step t ⟨hpos,ht.1.2⟩ hi).2.not_ge ht.2

def speed (p : Params) (z : Plane) := Saddle.S p z.2 * (z.1*z.2 + p.A*p.t) / z.2^2

theorem speed_cont (p : Params) (z : Plane) (hz : 0 < z.2) : ContinuousAt (speed p) z := by
  have hc := (S_deriv p hz).continuousAt.comp_of_eq continuousAt_snd (show z.2 = z.2 from rfl)
  exact (hc.mul ((continuousAt_fst.mul continuousAt_snd).add continuousAt_const)).div
    (continuousAt_snd.pow 2) (pow_ne_zero _ hz.ne')

theorem speed_at (p : Params) (z : Plane) (hz : z.2 = p.A) :
    speed p z = S p p.A / p.A * (z.1+p.t) := by
  rw [speed,hz]
  by_cases he : p.A = 0
  · simp [he]
  field_simp

variable {b : ℝ} {h : Trajectory (shift p b)} {t : ℝ}

theorem Q_eq (s : ℝ) : h.Q s = h.x s * h.y s + p.A*p.t := by
  simp only [Trajectory.Q,Params.field_eval,Trajectory.x,Trajectory.y,Params.t,shift,div_eq_mul_inv]

theorem speed_eq (s : ℝ) : speed p (h.z s) = S p (h.y s) * h.Q s / h.y s^2 := by
  rw [Q_eq]
  rfl

theorem speed_deriv (hp : p.admissible) (s : ℝ) (hs : s ∈ Icc 0 h.T) (hne : h.y s ≠ p.A) :
    HasDerivAt (fun t => speed p (h.z t))
      (p.h (h.y s) * (speed p (h.z s) - W p (h.y s)) + b * (S p (h.y s) / h.y s)) s := by
  have hq := (saddleRange hp).2.2.2
  have hy : 0 < h.y s := h.upper s hs
  have dv := ((h.x_rate s hs).mul (h.y_rate s hs)).add_const (p.A*p.t)
  have he := (((S_deriv p hy).comp s (h.y_rate s hs)).mul dv).div
    ((h.y_rate s hs).pow 2) (pow_ne_zero _ hy.ne')
  convert! he using 1
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold speed W Sd Params.h
  rw [p.R_expand hy.ne',Q_eq,Trajectory.P,Params.field_eval]
  simp only [Trajectory.x,Trajectory.y,shift] at hy hne ⊢
  unfold Params.t
  field_simp [hq,mul_comm p.q 2]
  unfold Params.k
  ring

theorem shift_bound (hp : p.admissible) {y : ℝ} (hy : p.A < y) :
    0 < S p y / y ∧ S p y / y ≤ S p p.A / p.A := by
  have he (t : ℝ) (ht : 0 < t) : S p t / t = t^(-p.q) := by
    rw [show -p.q = p.k-1 by unfold Params.k; ring,Real.rpow_sub ht,Real.rpow_one]
    rfl
  rw [he y (hp.1.trans hy),he p.A hp.1]
  exact ⟨Real.rpow_pos_of_pos (hp.1.trans hy) _,
    Real.rpow_le_rpow_of_nonpos hp.1 hy.le (neg_nonpos.mpr hp.2.1.1.le)⟩

end Exterior

namespace Passages

open Exterior

variable {p : Params} {b : ℝ} {h : Trajectory (shift p b)} {t : ℝ} (u : Passages h t)

def elapsed (_ : Passages h t) (x : ℝ) :=
  Real.log (scale p p.A) - Real.log (scale p (h.y x)*h.w x)
def duration (_ : Passages h t) := -Real.log (h.w t)

theorem elapsed_start : u.elapsed 0 = 0 := by simp [elapsed,u.starts,h.start]

theorem elapsed_end (hp : p.admissible) : u.elapsed t = u.duration := by
  have ha : scale p p.A ≠ 0 := (Real.rpow_pos_of_pos hp.1 _).ne'
  rw [elapsed,u.hits,Real.log_mul ha (h.positive _ (Ioo_subset_Icc_self u.cross)).ne',duration]
  ring

theorem duration_pos (hb : (shift p b).admissible) : 0 < u.duration :=
  neg_pos.mpr (Real.log_neg (h.positive _ (Ioo_subset_Icc_self u.cross)) (u.mid hb).1)

include u in
theorem damp (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < p.h (h.y s) := by
  have hy : 0 < h.y s := h.upper _ ⟨hs.1.le,(hs.2.trans u.cross.2).le⟩
  have ha := u.above _ hs
  unfold Params.h
  positivity

theorem elapsed_rate (hb : (shift p b).admissible) (s : ℝ) (hs : s ∈ Icc 0 t) :
    HasDerivAt u.elapsed (p.h (h.y s)) s := by
  let e := (u.wings hb).e
  have hpos := (e.pos _ hs).ne'
  have he := ((e.rate _ hs).log hpos).const_sub (Real.log (scale p p.A))
  simp only [mul_div_cancel_right₀ _ hpos,neg_neg] at he
  exact he

def elapsedInv (hp : p.admissible) (hb : (shift p b).admissible) :
    DoubleParams.Pullback u.elapsed 0 t 0 u.duration := Classical.choice (by
  have hc : ContinuousOn u.elapsed (Icc 0 t) :=
    fun s hs => (u.elapsed_rate hb s hs).continuousAt.continuousWithinAt
  have hm : StrictMonoOn u.elapsed (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    exact fun s hs => (u.elapsed_rate hb _ (Ioo_subset_Icc_self hs)).deriv.symm ▸ u.damp s hs
  exact DoubleParams.Pullback.of_mono u.cross.1.le hc hm u.elapsed_start (u.elapsed_end hp))

variable (hp : p.admissible) (hb : (shift p b).admissible)

def time := (u.elapsedInv hp hb).x
def Y (s : ℝ) := h.y (u.time hp hb s)
def M (s : ℝ) := Saddle.height p (u.Y hp hb s)
def v (s : ℝ) := speed p (h.z (u.time hp hb s))

theorem time_start : u.time hp hb 0 = 0 := by
  have hx := (u.elapsedInv hp hb).left 0 ⟨le_rfl,u.cross.1.le⟩
  rwa [u.elapsed_start] at hx

theorem time_end : u.time hp hb u.duration = t :=
  u.elapsed_end hp ▸ (u.elapsedInv hp hb).left _ ⟨u.cross.1.le,le_rfl⟩

theorem m_start : u.M hp hb 0 = 0 := by simp [M,Y,u.time_start,u.starts,Saddle.height_zero]
theorem m_end : u.M hp hb u.duration = 0 := by simp [M,Y,u.time_end,u.hits,Saddle.height_zero]

theorem range_time {s : ℝ} (hs : s ∈ Icc 0 u.duration) : u.time hp hb s ∈ Icc 0 h.T :=
  Icc_subset_Icc_right u.cross.2.le ((u.elapsedInv hp hb).closed hs)

theorem range_Y {s : ℝ} (hs : s ∈ Ioo 0 u.duration) : p.A < u.Y hp hb s :=
  u.above _ ((u.elapsedInv hp hb).interior hs)

theorem m_nonneg {s : ℝ} (hs : s ∈ Icc 0 u.duration) : 0 ≤ u.M hp hb s := by
  rcases hs.1.eq_or_lt with he|hl
  · simp [←he,u.m_start]
  rcases hs.2.eq_or_lt with he|hr
  · simp [he,u.m_end]
  have hy := u.range_Y hp hb ⟨hl,hr⟩
  have hh := Saddle.height_mono p (saddleRange hp) (mem_Ici.mpr le_rfl) hy.le hy
  rw [Saddle.height_zero] at hh
  exact hh.le

theorem m_cont : ContinuousOn (u.M hp hb) (Icc 0 u.duration) := by
  intro s hs
  have ht := u.range_time hp hb hs
  have hu := (Saddle.height_derivative p (saddleRange hp) (h.upper _ ht)).continuousAt
  exact (hu.comp_of_eq (h.y_rate _ ht).continuousAt rfl).comp_continuousWithinAt ((u.elapsedInv hp hb).cont _ hs)

theorem v_cont : ContinuousOn (u.v hp hb) (Icc 0 u.duration) := by
  intro s hs
  have ht := u.range_time hp hb hs
  have hu := speed_cont p _ (h.upper _ ht)
  exact (hu.comp (h.solution _ ht).continuousAt).comp_continuousWithinAt ((u.elapsedInv hp hb).cont _ hs)

theorem time_rate {s : ℝ} (hs : s ∈ Ioo 0 u.duration) :
    HasDerivAt (u.time hp hb) (p.h (u.Y hp hb s))⁻¹ s :=
  (u.elapsedInv hp hb).deriv hs (u.elapsed_rate hb _ ((u.elapsedInv hp hb).closed (Ioo_subset_Icc_self hs)))
    (u.damp _ ((u.elapsedInv hp hb).interior hs)).ne'

theorem m_rate {s : ℝ} (hs : s ∈ Ioo 0 u.duration) : HasDerivAt (u.M hp hb) (u.v hp hb s) s := by
  have ht := u.range_time hp hb (Ioo_subset_Icc_self hs)
  have hy : 0 < h.y (u.time hp hb s) := h.upper _ ht
  have hd := (Saddle.height_derivative p (saddleRange hp) hy).comp _ (h.y_rate _ ht)
  convert! hd.comp s (u.time_rate hp hb hs) using 1
  have he : p.A < h.y (u.time hp hb s) := u.range_Y hp hb hs
  unfold v Y
  rw [speed_eq]
  unfold Saddle.heightD Params.h
  field_simp [(sub_pos.mpr he).ne']

theorem v_rate {s : ℝ} (hs : s ∈ Ioo 0 u.duration) :
    HasDerivAt (u.v hp hb) (u.v hp hb s - Saddle.W p (u.Y hp hb s) +
      b * (Saddle.S p (u.Y hp hb s) / u.Y hp hb s) / p.h (u.Y hp hb s)) s := by
  have ht := u.range_time hp hb (Ioo_subset_Icc_self hs)
  have ha := u.range_Y hp hb hs
  have hd := (speed_deriv hp _ ht ha.ne').comp s (u.time_rate hp hb hs)
  have he : p.h (u.Y hp hb s) ≠ 0 := (u.damp _ ((u.elapsedInv hp hb).interior hs)).ne'
  convert! hd using 1
  unfold v Y at *
  field_simp

def response (s : ℝ) := u.v hp hb s - u.M hp hb s / 2

theorem response_cont : ContinuousOn (u.response hp hb) (Icc 0 u.duration) :=
  (u.v_cont hp hb).sub ((u.m_cont hp hb).div_const _)

theorem response_start : u.response hp hb 0 = speed p (h.z 0) := by
  simp [response,u.m_start,v,u.time_start]

theorem response_rate {s : ℝ} (hs : s ∈ Ioo 0 u.duration) :
    HasDerivAt (u.response hp hb) (u.response hp hb s/2-residual p (u.Y hp hb s) +
      b * (Saddle.S p (u.Y hp hb s) / u.Y hp hb s) / p.h (u.Y hp hb s)) s := by
  convert! (u.v_rate hp hb hs).sub ((u.m_rate hp hb hs).div_const 2) using 1
  unfold response Exterior.residual M
  ring

def correction (s : ℝ) := |b| * (Saddle.S p p.A / p.A) * u.time hp hb s

theorem corrected_response {s : ℝ} (hs : s ∈ Ioo 0 u.duration) :
    ∃ d, u.response hp hb s/2-residual p (u.Y hp hb s) ≤ d ∧
      HasDerivAt (u.response hp hb + u.correction hp hb) d s := by
  have hd := (u.response_rate hp hb hs).add
    ((u.time_rate hp hb hs).const_mul (|b| * (Saddle.S p p.A / p.A)))
  refine ⟨_,?_,hd⟩
  let y := u.Y hp hb s
  have hy : p.A < y := u.range_Y hp hb hs
  obtain ⟨h₁,h₂⟩ := shift_bound hp hy
  have hz : 0 ≤ b * (Saddle.S p y / y) + |b| * (Saddle.S p p.A / p.A) := by
    linarith only [mul_le_mul_of_nonneg_right (neg_abs_le b) h₁.le,
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)]
  have hv : 0 < p.h y := u.damp _ ((u.elapsedInv hp hb).interior hs)
  have he := div_nonneg hz hv.le
  rw [add_div] at he
  change _ ≤ _ + b * (Saddle.S p y/y)/p.h y + (|b| *(Saddle.S p p.A/p.A))/p.h y
  linarith only [he]

variable {r : ℝ} {k : Trajectory (shift p 0)} (i : Passages k r)

/-- A quantitative duration comparison. The launch-speed gap must
exceed the uniform error from the changed force. -/
theorem gain {a : ℝ} (ha : 0 < a)
    (hgap : a+|b| *(Saddle.S p p.A/p.A)*h.T < speed p (h.z 0) - speed p (k.z 0)) :
    i.duration < u.duration ∧ a*i.duration ≤ u.M hp hb i.duration := by
  have h₀ : (shift p 0).admissible := by simpa using hp
  let T := min i.duration u.duration
  have ht : 0 < T := lt_min (i.duration_pos h₀) (u.duration_pos hb)
  have hti : T ≤ i.duration := min_le_left _ _
  have htu : T ≤ u.duration := min_le_right _ _
  have sub₁ : Icc 0 T ⊆ Icc 0 i.duration := Icc_subset_Icc_right hti
  have sub₂ : Icc 0 T ⊆ Icc 0 u.duration := Icc_subset_Icc_right htu
  have int₁ : Ioo 0 T ⊆ Ioo 0 i.duration := Ioo_subset_Ioo_right hti
  have int₂ : Ioo 0 T ⊆ Ioo 0 u.duration := Ioo_subset_Ioo_right htu
  let X := u.M hp hb - i.M hp h₀
  let Z := u.response hp hb - i.response hp h₀
  let E := u.correction hp hb
  have hx : ContinuousOn X (Icc 0 T) := ((u.m_cont hp hb).mono sub₂).sub ((i.m_cont hp h₀).mono sub₁)
  have hz : ContinuousOn Z (Icc 0 T) :=
    ((u.response_cont hp hb).mono sub₂).sub ((i.response_cont hp h₀).mono sub₁)
  have he : ContinuousOn E (Icc 0 T) := continuousOn_const.mul ((u.elapsedInv hp hb).cont.mono sub₂)
  have hc : a*T ≤ X T := by
    apply cooperative ht ha hx hz he
    · intro s hs
      convert! (u.m_rate hp hb (int₂ hs)).sub (i.m_rate hp h₀ (int₁ hs)) using 1
      simp only [X,Z,Pi.sub_apply,response]
      ring
    · intro s hs hX hZ
      let y := u.Y hp hb s
      let z := i.Y hp h₀ s
      have hy : p.A < y := u.range_Y hp hb (int₂ hs)
      have hz : p.A < z := i.range_Y hp h₀ (int₁ hs)
      have hyz : z ≤ y := by
        by_contra! hlt
        exact (Saddle.height_mono p (saddleRange hp) hy.le hz.le hlt).not_ge (sub_nonneg.mp hX)
      have hd := (decreasing hp).antitoneOn hz hy hyz
      obtain ⟨d,hd',dh⟩ := u.corrected_response hp hb (int₂ hs)
      have di := i.response_rate hp h₀ (int₁ hs)
      simp only [zero_mul,zero_div,add_zero] at di
      have df := dh.sub di
      rw [show u.response hp hb + u.correction hp hb - i.response hp h₀ = Z+E by unfold Z E; abel] at df
      refine ⟨_,?_,df⟩
      change a ≤ u.response hp hb s - i.response hp h₀ s at hZ
      dsimp only [y,z] at hd
      linarith
    · intro s hs
      have hh := (u.range_time hp hb (sub₂ hs)).2
      have hk : 0 ≤ |b| * (Saddle.S p p.A / p.A) :=
        mul_nonneg (abs_nonneg _) (div_pos (Saddle.S_pos p hp.1) hp.1).le
      simp only [Z,E,Pi.sub_apply,response_start,correction]
      linarith [mul_le_mul_of_nonneg_left hh hk]
    · simp [X,m_start]
    · simp [E,correction,time_start]
  have hf : i.duration < u.duration := by
    by_contra! hn
    have hm := i.m_nonneg hp h₀ ⟨ht.le,hti⟩
    have hg : u.M hp hb T = 0 := by rw [show T = u.duration from min_eq_right hn,m_end]
    simp only [X,Pi.sub_apply,hg] at hc
    linarith [mul_pos ha ht]
  refine ⟨hf,?_⟩
  simpa only [T,min_eq_left hf.le,X,Pi.sub_apply,m_end,sub_zero] using hc

include u hp hb in
theorem quantitative {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hgap : a+|b| *(Saddle.S p p.A/p.A)*h.T < speed p (h.z 0) - speed p (k.z 0))
    (hbound : ∀ s ∈ Icc 0 h.T, -B ≤ speed p (h.z s)) :
    h.w t ≤ k.w r / (1+a*i.duration/B) := by
  obtain ⟨hl,hv⟩ := u.gain hp hb i ha hgap
  have h₀ := i.duration_pos (by simpa using hp)
  have he : Icc i.duration u.duration ⊆ Icc 0 u.duration := Icc_subset_Icc_left h₀.le
  obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_slope (u.M hp hb) (u.v hp hb) hl
    ((u.m_cont hp hb).mono he) (fun t ht => u.m_rate hp hb ⟨h₀.trans ht.1,ht.2⟩)
  have hy := hbound _ (u.range_time hp hb (he (Ioo_subset_Icc_self hs)))
  change -B ≤ u.v hp hb s at hy
  rw [hd,u.m_end,le_div_iff₀ (sub_pos.mpr hl)] at hy
  have hx : a*i.duration/B ≤ u.duration-i.duration :=
    (div_le_iff₀ hB).mpr (by linarith only [hy,hv])
  have hu := h.positive _ (Ioo_subset_Icc_self u.cross)
  have hi := k.positive _ (Ioo_subset_Icc_self i.cross)
  have ee : Real.exp (u.duration-i.duration) = k.w r / h.w t := by
    rw [duration,duration,neg_sub_neg,Real.exp_sub,Real.exp_log hi,Real.exp_log hu]
  have hz : 1+a*i.duration/B ≤ k.w r / h.w t := by
    rw [←ee]
    linarith [Real.add_one_le_exp (u.duration-i.duration)]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ hu] at hz
  linarith

include i in
theorem same_order {g : Trajectory (shift p 0)} {s : ℝ}
    (j : Passages g s) (hp : p.admissible) (hstart : k.x 0 < g.x 0) :
    g.w s < k.w r := by
  have hb : (shift p 0).admissible := by simpa using hp
  have ha : 0 < speed p (g.z 0) - speed p (k.z 0) := by
    rw [speed_at p _ j.starts,speed_at p _ i.starts]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (add_lt_add_left hstart _) (div_pos (Saddle.S_pos p hp.1) hp.1))
  obtain ⟨a,ha,hu⟩ := exists_between ha
  have he := (j.gain hp hb i ha (by simpa using hu)).1
  exact (Real.log_lt_log_iff (g.positive _ (Ioo_subset_Icc_self j.cross))
    (k.positive _ (Ioo_subset_Icc_self i.cross))).mp (neg_lt_neg_iff.mp he)

end Passages

end
end FourCycles.Variation
