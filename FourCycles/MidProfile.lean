module

public import FourCycles.MidLevel
public import FourCycles.RootMarks

@[expose] public section

/-! # Smooth and singular parts of the middle force (§8.2) -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle
variable {p : Params} {x y : ℝ}

structure Range (p : Params) : Prop where
  reg : p.saddleRange
  high : 1 < p.q
  C : p.C < 0
  α : 0 < p.α

def gain (p : Params) := -p.θ
def tilt (p : Params) := 1+p.β/gain p
def shift (p : Params) := tilt p-p.α/(gain p*p.A)
def phi (p : Params) := 1-1/p.f p.p
def edge (p : Params) := (1-1/p.q)*p.A

namespace Range
variable (h : Range p)
include h

theorem q : 0 < p.q := zero_lt_one.trans h.high
theorem k : p.k < 0 := sub_neg.mpr h.high
theorem index : p.q ≠ -1 := by linarith only [h.q]
theorem A : 0 < p.A := h.reg.1
theorem i : p.p ∈ Ioo (0:ℝ) 1 := z_mem h.A
theorem gain_pos : 0 < gain p := by
  have hq := h.q
  have h₁ : 0 < p.γ := by unfold Params.γ Params.t;positivity
  unfold gain
  rw [theta_eq]
  exact neg_pos.mpr (add_neg h.C (div_neg_of_pos_of_neg h₁ h.k))

theorem gamma : 2/9 < p.γ := by
  have hq := h.q
  unfold Params.γ Params.t
  rw [inv_pow,←div_eq_mul_inv,lt_div_iff₀ (by positivity)]
  linarith only [mul_pos (sub_pos.mpr h.high) (show 0 < p.q+2 by linarith)]

theorem beta : p.β = -(1-tilt p)*gain p := by
  unfold tilt
  have := h.gain_pos.ne'
  field_simp
  ring

theorem lower : shift p < tilt p := sub_lt_self _ (div_pos h.α (mul_pos h.gain_pos h.A))
theorem fpos (hx : x ∈ Ioo 0 1) : 0 < p.f x :=
  div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hx.2) (sub_neg.mpr (h.k.trans hx.1))) h.k
theorem phi_eq : (1-phi p)*p.f p.p = 1 := by
  unfold phi
  have := (h.fpos h.i).ne'
  field_simp
  ring
theorem phi_one : phi p < 1 := sub_lt_self _ (one_div_pos.mpr (h.fpos h.i))

theorem elo : 0 < edge p := mul_pos (sub_pos.mpr ((div_lt_one h.q).mpr h.high)) h.A
theorem ehi : edge p < p.A := mul_lt_of_lt_one_left h.A (sub_lt_self _ (one_div_pos.mpr h.q))

theorem edge_K : K p (edge p) = -1/((p.q-1)^2*(1+p.q)*p.A) := by
  have he : edge p = (p.q-1)*p.A/p.q := by unfold edge;field_simp [h.q.ne']
  rw [he]
  have hA := h.A
  have hq := h.q
  have hk := (sub_pos.mpr h.high).ne'
  have hk' := h.k.ne
  unfold K
  field_simp
  unfold Params.k
  ring

theorem F_neg : F p (edge p) < 0 := by
  unfold F
  rw [h.edge_K]
  have hA := h.A
  have hq := h.q
  have hk := sub_pos.mpr h.high
  exact mul_neg_of_pos_of_neg (S_pos _ h.elo) (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))

theorem F_pos (hy : p.A ≤ y) : 0 < F p y := by
  have hy' := h.A.trans_le hy
  have hq := h.q
  have hh := sub_pos.mpr h.high
  have hk : p.k ≠ 0 := h.k.ne
  have ha : 0 < 1+p.q := by linarith
  have he : K p y = 1/(p.q*(p.q-1))+1/(p.q*(1+p.q)*y)+
      (y-p.A)*(1/(p.q*y)+1/((1+p.q)*y^2)) := by
    unfold K
    field_simp
    unfold Params.k
    ring
  unfold F
  rw [he]
  have := sub_nonneg.mpr hy
  exact mul_pos (S_pos p hy') (by positivity)

theorem full (hy : p.A < y) : height p y < height p (edge p) := by
  simp only [height,ite_eq_right h.index]
  linarith only [h.F_pos hy.le,h.F_neg]

theorem right_pair (hy : p.A < y) : ∃ t : Pair p, t.r=y := by
  obtain ⟨hl,hu,he,_⟩ := left_spec p h.reg h.elo h.ehi
    ⟨height_pos p h.reg (h.A.trans hy) hy.ne',(h.full hy).le⟩
  exact ⟨⟨h.reg,h.high,_,y,h.elo.trans_le hl,hu,hy,he⟩,rfl⟩

theorem far (s : Pair p) : edge p < s.l := by
  apply ((height_anti p h.reg).lt_iff_gt ⟨s.pos,s.lhs.le⟩ ⟨h.elo,h.ehi.le⟩).mp
  rw [s.eqn]
  exact h.full s.rhs

theorem pole_neg (hy : edge p < y) (he : y ≠ p.A) : poleD p y < 0 := by
  have hy' := h.elo.trans hy
  have hd : p.k*p.A+p.q*edge p=0 := by unfold Params.k edge;field_simp [h.q.ne'];ring
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hy'))
    (by linarith only [hd,mul_lt_mul_of_pos_left hy h.q]))
    (mul_pos hy' (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))

theorem slope_eq (y : ℝ) : slope p y = p.γ+gain p*base p (tilt p) y+p.α*poleD p y/heightD p y := by
  unfold slope regularD base baseD
  rw [h.beta]
  unfold gain
  ring

theorem ordered (hx : edge p < x) (hxA : x < p.A) (hy : p.A < y)
    (hb : base p (tilt p) y ≤ base p (tilt p) x) : slope p y < slope p x := by
  have hl := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.α (h.pole_neg hx hxA.ne))
    (heightD_left p (h.elo.trans hx) hxA)
  have hr := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.α (h.pole_neg (h.ehi.trans hy) hy.ne'))
    (heightD_right p (h.A.trans hy) hy)
  rw [h.slope_eq,h.slope_eq]
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hb h.gain_pos.le]

theorem strength (s : Pair p) : J p s.l-J p s.r < p.A*(pole p s.r-pole p s.l) := by
  have hh : J p s.l < -p.A*pole p s.l := by
    unfold J pole
    rw [←mul_div_assoc,lt_div_iff_of_neg (sub_neg.mpr s.lhs),div_mul_eq_mul_div,
      lt_div_iff₀ (add_pos zero_lt_one s.pos)]
    linarith only [mul_pos (mul_pos s.pos (add_pos zero_lt_one h.A)) (S_pos p s.pos)]
  have hu : 0 < J p s.r := div_pos (S_pos p s.rpos) (add_pos zero_lt_one s.rpos)
  have hv : 0 < pole p s.r := div_pos (S_pos p s.rpos) (sub_pos.mpr s.rhs)
  linarith only [hh,hu,mul_pos h.A hv]

theorem at_contact (s : Pair p) (he : W p s.r=W p s.l) :
    (1-shift p)*s.level < 1 := by
  rw [force_regular p h.A h.k.ne h.q.ne' (by linarith [h.q]) h.reg.2.2.2 s.rpos s.rhs.ne',
    force_regular p h.A h.k.ne h.q.ne' (by linarith [h.q]) h.reg.2.2.2 s.pos s.lhs.ne] at he
  have heF : F p s.l = F p s.r := by
    have h₁ := s.eqn
    simp only [height,ite_eq_right h.index] at h₁
    linarith only [h₁]
  have hα : (tilt p-shift p)*gain p*p.A = p.α := by
    have := h.gain_pos
    have := h.A
    unfold shift
    field_simp
    ring
  have hd : s.level*(S p s.l-S p s.r)=J p s.l-J p s.r := by
    have he := s.equal
    unfold Pair.U at he
    linarith only [he]
  rw [heF,h.beta,←hα] at he
  have hh := mul_lt_mul_of_pos_left (h.strength s) (mul_pos (sub_pos.mpr h.lower) h.gain_pos)
  apply (mul_lt_mul_iff_left₀ (mul_pos h.gain_pos (sub_pos.mpr s.slt))).mp
  unfold gain at *
  linarith only [he,hh,congrArg ((1-shift p)*(-p.θ)*·) hd]

end Range
end FourCycles.Saddle.Middle
