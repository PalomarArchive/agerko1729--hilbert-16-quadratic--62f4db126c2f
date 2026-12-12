module

public import FourCycles.JacobiUpperPoint

@[expose] public section

/-!
# Force and coefficient gains in the upper chart

The physical coefficient is strictly greater than its reference
value. Near the angular boundary the stronger comparison uses
the launch speed and the positive residue of the pole sum.
-/

noncomputable section
namespace FourCycles.Jacobi.Sector

def T (a : Angular) := a.j*a.P^2*a.B
def R (a : Angular) (z : ℝ) := a.R (a.distance z)/a.j
def Data.weight (s : Data ℝ) (α g : ℝ) := α*g*s.y/(5*s.h)
def Data.stock (s : Data ℝ) := s.b*(s.h-1)
def Data.mark (s : Data ℝ) := 3*(s.h-s.r)*(s.h-3*s.r)/(4*s.h^2)

variable {a : Angular} {z : ℝ}
theorem ue : (box a z).u=(z-a.j)/a.j := rfl
theorem be : (box a z).b=a.m/a.j := rfl
theorem ee : (box a z).e=(a.D-2*a.j)/a.j-1/2 := rfl

namespace SectorPoint
variable (w : SectorPoint a z)
include w

theorem Tpositive : 0 < T a := mul_pos (mul_pos a.jPos (sq_pos_of_pos a.pPos)) w.pt.reg.cubic

theorem shift : T a-(box a z).t=a.j*a.P^2*a.β := by
  have hj := a.jPos
  have hp := a.pPos
  rw [w.te,T,Angular.β,Angular.B₀]
  field_simp

theorem shifted : 0 < T a-(box a z).t := by
  rw [w.shift]
  exact mul_pos (mul_pos a.jPos (sq_pos_of_pos a.pPos)) w.pt.reg.beta_pos

theorem radius : 0 < R a z ∧ R a z < (box a z).u := by
  refine ⟨div_pos (w.pt.reg.pole_signs w.pt.hs).1 a.jPos,?_⟩
  apply (div_lt_div_iff_of_pos_right a.jPos).mpr
  exact w.pt.small.trans (mul_lt_of_lt_one_right w.pt.hs w.pt.t.2)

theorem stock : 0 < (box a z).stock := by
  unfold Data.stock
  rw [w.he,be]
  exact mul_pos (div_pos a.mPos a.jPos) (sub_pos.mpr ((one_lt_div a.jPos).mpr w.pt.reg.j))

theorem smaller : (box a z).y < (box a z).h := by
  have hh := w.Dpos
  change 0 < 1/2+e a-u a z at hh
  change b a+u a z < 3*(1/2)+b a+e a
  linarith only [hh]

theorem baseline :
    let s := box a z
    s.p^2*(a.lam z-6/25)=s.baseline-(T a-s.t)*s.z^2*s.d+T a*s.z^2*R a z := by
  have hp := a.pPos
  have hj := a.jPos
  dsimp only
  rw [Data.baseline,w.pe,w.De,w.he,w.re,w.de,w.ze,Angular.lam,Angular.depth,gamma,T,R,Angular.distance]
  field_simp
  rw [Angular.D,a.h,w.side]
  ring

theorem ref_force : -(box a z).p^2*a.Y₀ (a.wZ z)=(box a z).force := by
  have hp := a.pPos
  have hj := a.jPos
  rw [Data.force,w.pe,w.ye,w.te,be,ee,ue,Angular.Y₀,a.N_wZ,Angular.wZ]
  field_simp
  rw [Angular.D,a.h,a.mEq,w.side]
  ring

theorem force :
    let s := box a z
    s.force+s.y*s.z^2/s.h*((T a-s.t)*(s.h+s.b/s.u)-T a*R a z) < s.p^2*a.force z := by
  have hj := a.jPos
  have hp := a.pPos
  have hh := a.hPos
  have hu := sub_pos.mpr w.pt.above
  have he := mul_lt_mul_of_pos_left (w.pt.reg.force_min w.pt.above) (sq_pos_of_pos w.valid.p)
  apply lt_of_eq_of_lt _ he
  rw [←w.ref_force,w.shift,w.pe,w.ye,w.he,w.ze,be,ue,R,Angular.distance,T,w.side]
  field_simp
  ring

theorem reserve {p : DoubleParams} (x : Bottom a p) (hx : x.z ≤ z) :
    (box a z).reserve ≤ (box a z).p^2*a.force z := by
  have h := x.force hx
  rw [w.side] at h
  have hj := a.jPos
  rw [Data.reserve,w.he,w.re,w.ye,w.pe,ue]
  field_simp at h ⊢
  linarith only [h]

theorem score {α g : ℝ} (ha : 0 < α) (hg : 0 < g) :
    let s := box a z
    s.baseline+α*g*s.force/5+s.z^2*
      ((T a-s.t)*s.coefficient α g+T a*R a z*(1-s.weight α g)) <
      s.p^2*(a.lam z-6/25+α*g*a.force z/5) := by
  dsimp only
  have he := mul_lt_mul_of_pos_left w.force (mul_pos ha hg)
  rw [Data.weight,Data.coefficient]
  simp only [div_eq_mul_inv,mul_inv_rev] at he ⊢
  linarith only [he,w.baseline]

theorem gain {t : Trial ℝ} (ha : 0 < t.α) (hg : 0 < t.g (box a z))
    (hgain : t.β*(box a z).coefficient t.α (t.g (box a z)) ≤
      (T a-(box a z).t)*(box a z).coefficient t.α (t.g (box a z))+
      T a*R a z*(1-(box a z).weight t.α (t.g (box a z)))) :
    t.base (box a z) < (box a z).p^2*(a.lam z-6/25+t.α*t.g (box a z)*a.force z/5) := by
  unfold Trial.base
  linarith only [w.score ha hg,mul_le_mul_of_nonneg_left hgain (sq_nonneg (box a z).z)]

theorem mark : (box a z).mark < a.H*a.P^2*a.S := by
  let r := (a.H-1)/(2*a.H)
  have hj := a.jPos
  have hp := a.pPos
  have hh := a.hPos
  have ht : a.v < r := w.speed
  have hu : r < 1/2 := by unfold r; field_simp; linarith only
  have hr : a.v*(1-a.v) < r*(1-r) := by
    linarith only [mul_pos (sub_pos.mpr ht) (show 0 < 1-r-a.v by linarith only [ht,hu])]
  have he : (box a z).mark=a.P^2*(gamma a.P-r*(1-r)) := by
    rw [Data.mark,w.he,w.re,gamma]
    unfold r
    field_simp
    rw [a.h,w.side]
    ring
  rw [he,a.energy,mul_comm a.H,mul_assoc,mul_div_cancel₀ _ hh.ne']
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hr _) (sq_pos_of_pos hp)

theorem residue : a.m*a.c < a.B*a.distance z*a.R (a.distance z) := by
  have hs := w.pt.hs
  have hm := a.mPos
  have hh := a.hPos
  have hv := w.pt.reg.pole
  have hb := w.pt.reg.cubic
  obtain ⟨_,h₂,h₃⟩ := w.pt.reg.coeff_pos
  have he : a.m*a.c < a.B*a.c₁ := by
    rw [Angular.c₁,mul_div_cancel₀ _ hb.ne']
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) hm
  have hu : a.c₁ < a.distance z*a.R (a.distance z) := by
    unfold Angular.R
    field_simp
    linarith only [mul_pos hs h₂,h₃]
  linarith only [he,mul_lt_mul_of_pos_left hu hb]

theorem stock_gain :
    let s := box a z
    s.mark*s.b < T a*(s.stock+s.u*R a z) := by
  have hb : 0 < (box a z).b := by linarith only [w.edge]
  apply (mul_lt_mul_of_pos_right w.mark hb).trans
  have hr := w.residue
  have hj := a.jPos
  have hp := a.pPos
  unfold Angular.c Angular.distance at hr
  rw [Data.stock,w.he,be,ue,T,R,Angular.distance]
  field_simp
  linarith only [hr]

theorem ordinary_gain {α g β : ℝ} (hs : β ≤ T a-(box a z).t)
    (hc : 0 ≤ (box a z).coefficient α g) (hw : (box a z).weight α g ≤ 1) :
    β*(box a z).coefficient α g ≤ (T a-(box a z).t)*(box a z).coefficient α g+
      T a*R a z*(1-(box a z).weight α g) :=
  (mul_le_mul_of_nonneg_right hs hc).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_pos w.Tpositive w.radius.1).le (sub_nonneg.mpr hw)))

theorem small_gain {β : ℝ} (hs : ((box a z).t+β)*((box a z).stock+(box a z).u^2) ≤
      (box a z).mark*(box a z).b) : β ≤ T a-(box a z).t := by
  let s := box a z
  have hp : 0 < s.stock+s.u^2 := add_pos_of_pos_of_nonneg w.stock (sq_nonneg _)
  have hh := hs.trans_lt w.stock_gain
  have he := mul_lt_mul_of_pos_left w.radius.2 (mul_pos w.Tpositive w.valid.u)
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh,he]

theorem large_gain {α g β : ℝ} (hb : 1/2 ≤ (box a z).b) (hu : (box a z).u ≤ 2/5)
    (hs : ((box a z).t+2*β)*((box a z).h-1) ≤ (box a z).mark)
    (hc : 0 ≤ (box a z).coefficient α g) (hw : (box a z).weight α g ≤ 2/5) :
    β*(box a z).coefficient α g ≤ (T a-(box a z).t)*(box a z).coefficient α g+
      T a*R a z*(1-(box a z).weight α g) := by
  let s := box a z
  change 1/2 ≤ s.b at hb
  change s.u ≤ 2/5 at hu
  have hh : 2 ≤ s.h := by
    change 2 ≤ 3*(1/2)+s.b+e a
    linarith only [hb,w.erange.1]
  have hv : s.u*s.h+s.b ≤ 3*s.stock := by
    unfold Data.stock
    have h₁ := mul_le_mul_of_nonneg_right hu w.valid.h.le
    have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ 3*s.h-4 by linarith only [hh])
    linarith only [h₁,h₂,hh]
  have hk : s.coefficient α g*s.u ≤ 2*s.stock*(1-s.weight α g) := by
    have hU := w.valid.u
    have h₁ : 0 ≤ s.u*s.h+s.b := add_nonneg (mul_nonneg hU.le w.valid.h.le) (by linarith only [hb])
    have h₂ := mul_le_mul_of_nonneg_right hw h₁
    have h₃ := mul_le_mul_of_nonneg_left hw w.stock.le
    change (s.weight α g*(s.h+s.b/s.u)-s.d)*s.u ≤ _
    rw [sub_mul,mul_assoc,add_mul,div_mul_cancel₀ _ hU.ne']
    linarith only [hv,h₂,h₃,mul_pos w.Dpos hU]
  have ht : (2*β)*s.stock ≤ (T a-s.t)*s.stock+T a*R a z*s.u := by
    have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ s.b by linarith only [hb])
    have h₂ := w.stock_gain
    unfold Data.stock at h₂ ⊢
    linarith only [h₁,h₂]
  have hm := mul_nonneg w.shifted.le hc
  apply le_of_mul_le_mul_left _ w.stock
  linarith only [mul_le_mul_of_nonneg_right ht hc,
    mul_le_mul_of_nonneg_left hk (mul_pos w.Tpositive w.radius.1).le,mul_nonneg w.stock.le hm]

end SectorPoint
end FourCycles.Jacobi.Sector
