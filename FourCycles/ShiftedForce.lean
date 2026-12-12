module

public import FourCycles.ShiftedSource

@[expose] public section

/-! # Folding amplitudes and forces at a sliding section (§7.2) -/

namespace FourCycles.Source.Shift
open Set Filter Saddle Response
open scoped Topology
noncomputable section

def position (p : Params) (s x : ℝ) := x/scale p s+Saddle.height p s

def force (p : Params) (s t : ℝ) :=
  if s=0 then p.γ*(p.A/(1+p.q)+t) else scale p s*leftForce p (position p s t)

variable {p : Params} {b : Positive.Profile} {s x : ℝ}

theorem position_pos (hp : p.saddleRange) (hs : s ∈ Ioc 0 p.A) (hx : 0 < x) :
    0 < position p s x := add_pos_of_pos_of_nonneg (div_pos hx (scale_pos hs.1)) (height_nonneg hp hs)

theorem position_d (p : Params) (s x : ℝ) :
    HasDerivAt (position p s) (1/scale p s) x :=
  ((hasDerivAt_id x).div_const _).add_const _

theorem affine (p : Params) (x : ℝ) : HasDerivAt (force p 0) p.γ x := by
  rw [show force p 0=fun t => p.γ*(p.A/(1+p.q)+t) by ext t; simp [force]]
  simpa only [mul_one] using! ((hasDerivAt_id x).const_add (p.A/(1+p.q))).const_mul p.γ

theorem force_d (hp : p.saddleRange) (h : Positive.Represents p b)
    (hs : s ∈ Ioc 0 p.A) (hx : 0 < x) :
    HasDerivAt (force p s) (deriv (leftForce p) (position p s x)) x := by
  have hu := (left_reading hp h (position_pos hp hs hx)).differentiableAt.hasDerivAt
  have hv := (hu.comp x (position_d p s x)).const_mul (scale p s)
  rw [show force p s=fun t => scale p s*leftForce p (position p s t) by ext t; simp [force,hs.1.ne']]
  convert! hv using 1
  have := (scale_pos (p := p) hs.1).ne'
  field_simp

theorem force_diff (hp : p.saddleRange) (h : Positive.Represents p b)
    (hs : s ∈ Icc 0 p.A) (hx : 0 < x) : DifferentiableAt ℝ (force p s) x := by
  rcases hs.1.eq_or_lt with he|he
  · rw [←he]; exact (affine p x).differentiableAt
  exact (force_d hp h ⟨he,hs.2⟩ hx).differentiableAt

theorem physical (hp : p.saddleRange) (hs : s ∈ Icc 0 p.A) (hx : x ∈ Ioo 0 1) :
    -(side p s).b x/(side p s).a x =
      S p (1-x)*(shift p s).R (1-x)/((p.A-s*(1-x))*(1+s*(1-x))) := by
  have hy := sub_pos.mpr hx.2
  have hS := S_pos p hy
  have hm := mul_nonneg hs.1 hy.le
  have ht : s*(1-x)<p.A := by
    linarith only [mul_le_mul_of_nonneg_right hs.2 hy.le,mul_pos hp.1 hx.1]
  rw [Side.b,side_y,weight p s hy,Perko.Chart.back_force,drag hp s hx.2]
  change -((-1)*_^2*_/_)/_=_
  field_simp

theorem folded (hp : p.saddleRange) (hq : 0 < p.q) (hs : s ∈ Icc 0 p.A) (hx : x ∈ Ioo 0 1) :
    -(side p s).b x/(side p s).a x=force p s (height p s x) := by
  rw [physical hp hs hx]
  have hy := sub_pos.mpr hx.2
  rcases hs.1.eq_or_lt with he|he
  · rw [←he,restoring_zero,force,ite_eq_left rfl,height_limit,Params.γ,Params.t]
    have ha := hp.1
    simp only [zero_mul,sub_zero,add_zero,mul_one]
    field_simp; ring
  have hu := mul_pos he hy
  have ht : s*(1-x)<p.A := by linarith only [hs.2,mul_pos he hx.1]
  have hv : position p s (height p s x)=Saddle.height p (s*(1-x)) := by
    rw [position,height_eq hp hq he hx.2,mul_div_cancel_left₀ _ (scale_pos (p := p) he).ne',sub_add_cancel]
  rw [force,ite_eq_right he.ne',hv,leftForce,Function.comp_apply,left_inv p hp hu ht.le,
    restoring he hy,W,show S p (s*(1-x))=S p s*S p (1-x) from Real.mul_rpow he.le hy.le]
  have hS := S_pos p he
  have hn := (sub_neg.mpr ht).ne
  rw [show s*(1-x)-p.A= -(p.A-s*(1-x)) by ring,neg_mul (p.A-_),div_neg]
  unfold scale
  field_simp

variable {M τ : ℝ → ℝ} {E a r : ℝ}

def fold (d : (side p s).Data M τ E a) (hp : p.saddleRange)
    (h : Positive.Represents p b) (hs : s ∈ Icc 0 p.A) (ha : a < 1) : d.v.Folding where
  H := height p s
  W := force p s
  S := deriv (force p s)
  origin := origin p s
  height x hx := by
    rw [d.drag]
    exact height_deriv hp (h.q ▸ b.q_pos) s (hx.2.trans_lt (d.height.trans_lt ha))
  folded x hx := by
    rw [Traversal.force,d.force,d.drag]
    exact folded hp (h.q ▸ b.q_pos) hs ⟨hx.1,hx.2.trans (d.height.trans_lt ha)⟩
  slope x hx := (force_diff hp h hs hx.1).hasDerivAt

def profile (d : (side p s).Data M τ E a) (hp : p.saddleRange)
    (h : Positive.Represents p b) (hs : s ∈ Icc 0 p.A) (ha : a < 1) (hr : r=τ E) :=
  Order.Profile.data d (fold d hp h hs ha) hr

theorem top (d : (side p s).Data M τ E a) (hp : p.saddleRange)
    (h : Positive.Represents p b) (hs : s ∈ Icc 0 p.A) (ha : a < 1) (hr : r=τ E) :
    (profile d hp h hs ha hr).U 0=height p s a := by
  change height p s (d.v.X 0)=_
  rw [d.v.Xstop,d.height]

theorem cap (hp : p.saddleRange) (h : Positive.Represents p b) (d : One.SourceBounds p b)
    (hd : 0 < b.d) (hs : s ∈ Icc 0 p.A) (hx : 0 < x) : deriv (force p s) x ≤ p.γ := by
  rcases hs.1.eq_or_lt with he|he
  · rw [←he,(affine p x).deriv]
  have hh : s ∈ Ioc 0 p.A := ⟨he,hs.2⟩
  rw [(force_d hp h hh hx).deriv]
  exact (left_conditions hp d h hd (position_pos hp hh hx)).2.1.le

theorem bound (hp : p.saddleRange) (h : Positive.Represents p b) (d : One.SourceBounds p b)
    (hd : 0 < b.d) (hs : s ∈ Icc 0 p.A) (hx : 1 ≤ x) :
    4*force p s x < x+4*|force p s 1| := by
  have hγ := (gamma_small (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))).2
  let f := fun x => 4*force p s x-x
  have hm : StrictAntiOn f (Ioi 0) := by
    have hf {t : ℝ} (ht : 0 < t) : HasDerivAt f (4*deriv (force p s) t-1) t :=
      ((force_diff hp h hs ht).hasDerivAt.const_mul _).sub (hasDerivAt_id t)
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ ht => (hf ht).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro t ht
    rw [(hf ht).deriv]
    linarith only [hγ,cap hp h d hd hs ht]
  have he := hm.antitoneOn (show (1:ℝ) ∈ Ioi 0 by norm_num) (zero_lt_one.trans_le hx) hx
  unfold f at he
  linarith only [he,le_abs_self (force p s 1)]

theorem long (hp : p.saddleRange) (h : Positive.Represents p b) (d : One.SourceBounds p b)
    (hd : 0 < b.d) (hs : s ∈ Icc 0 p.A) (t : ℝ) :
    ∃ a ∈ Ioo 0 1, ∀ c ∈ Ico a 1, ∀ (M τ : ℝ → ℝ) (E : ℝ), (side p s).Data M τ E c → t < τ E := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  let C := 4*|force p s 1|
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨a,ha,he⟩ := unbounded hp hq hk hs ((1+C)*Real.exp t)
  refine ⟨a,ha,?_⟩
  intro c hc M τ E w
  let v := (profile w hp h hs hc.2 rfl).toWave
  have hv := v.extent w.v.duration_pos zero_lt_one hC
    (fun x hx => bound hp h d hd hs hx.1)
  rw [show v.U 0=height p s c from top w hp h hs hc.2 rfl] at hv
  have hi := (increasing hp hq hs).monotoneOn ⟨ha.1.le,ha.2⟩ ⟨ha.1.le.trans hc.1,hc.2⟩ hc.1
  exact Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left (he.trans_le (hi.trans hv)) (by positivity))

end
end FourCycles.Source.Shift
