module

public import FourCycles.PositiveDirections
public import FourCycles.SmoothChange
public import FourCycles.Reduction

@[expose] public section

/-!
# The minimum index at infinity (Lemma 10.1)

In the negative definite case the three indices are proportional to
−q, t and 1−t. Direct substitution in the charts avoids any winding
number or choice of a lift of a projective angle.
-/

namespace FourCycles
open Perko
noncomputable section

namespace ChartChange

def refl (F : Field) : ChartChange F F where
  map := Homeomorph.refl _
  scale := 1
  nz := one_ne_zero
  df := differentiable_id
  db := differentiable_id
  velocity z := by change F.eval z = 1 • fderiv ℝ id z (F.eval z); simp
  trace _ := rfl
  lin := id
  onto := Function.surjective_id
  zero := rfl
  homogeneous _ := rfl
  disc := ⟨1,zero_lt_one,(one_mul _).symm⟩
  smooth := contDiff_id

theorem negativeDefinite {F G : Field} (e : ChartChange F G) (h : F.negativeDefinite) :
    G.negativeDefinite := by
  intro y hy
  obtain ⟨x,rfl⟩ := e.onto y
  rw [e.homogeneous]
  exact h x (fun he => hy (he ▸ e.zero))

theorem strongFour {F G : Field} (e : ChartChange F G) (h : F.strongFour) :
    G.strongFour := by
  obtain ⟨a,ha,h₄⟩ := h
  exact ⟨e.map a, by rwa [e.trace], h₄.trans (e.toConjugacy.hyperbolic_le a e.smooth)⟩

end ChartChange

namespace Perko.Chart
variable (c : Chart)

theorem negative_coefficients (h : c.field.negativeDefinite) : c.q < 0 ∧ 0 < c.C := by
  have hx := h (1,0) (by simp)
  have hy := h (0,1) (by simp)
  rw [H_apply] at hx hy
  constructor <;> nlinarith

/-- An angular direction at u and the other at v, with u/(u-v)=t. -/
structure IndexData (c : Chart) where
  t : ℝ
  w : ℝ
  pos : 0 < t
  small : t < 1
  nz : w ≠ 0
  B_eq : c.B = (1-c.q)*(2*t-1)*w
  C_eq : c.C = (1-c.q)*t*(1-t)*w^2

theorem indexData (hq : c.q < 0) (hC : 0 < c.C) : Nonempty (IndexData c) := by
  let k := 1 - c.q
  have hk : 0 < k := by unfold k; linarith
  have hp : 0 < k*c.C := mul_pos hk hC
  have he : 0 < c.gap := by change 0 < c.B^2 + 4*k*c.C; nlinarith only [hp, sq_nonneg c.B]
  let S := Real.sqrt c.gap
  have hS : 0 < S := Real.sqrt_pos.mpr he
  have hs : S^2 = c.B^2 + 4*k*c.C := Real.sq_sqrt he.le
  have hl : -S < c.B := by nlinarith only [hS, hp, hs]
  have hu : c.B < S := by nlinarith only [hS, hp, hs]
  let t := (c.B+S)/(2*S)
  let w := S/k
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨⟨t,w,ht,ht',(div_pos hS hk).ne',?_,?_⟩⟩
  · change c.B = k*(2*t-1)*w
    unfold t w; field_simp; ring
  · change c.C = k*t*(1-t)*w^2
    unfold t w; field_simp
    linear_combination -hs

namespace IndexData
variable {c : Chart} (i : IndexData c)

def exchange : IndexData c :=
  ⟨1-i.t,-i.w,sub_pos.mpr i.small,by linarith [i.pos],neg_ne_zero.mpr i.nz,
    by rw [i.B_eq]; ring,by rw [i.C_eq]; ring⟩

def r := i.t*i.w

theorem root : c.angularRoot i.r := by
  rw [angularRoot, r, i.B_eq, i.C_eq]
  ring

theorem sumD : i.r + c.D i.r = -(1-c.q-i.t)*i.w := by
  rw [D, r, i.B_eq]; ring

theorem score : c.score = (1-c.q)^2 * i.w^2 * (i.t+c.q) * (1-i.t+c.q) := by
  rw [Chart.score, i.B_eq, i.C_eq]; ring

theorem alternate (hq : c.q < 0) (hmin : i.t ≤ -c.q) (hs : i.t ≤ 1/2) :
    ∃ c' : Chart, Nonempty (ChartChange c.field c'.field) ∧
      -(1/2) ≤ c'.q ∧ c'.q < 0 ∧ 0 ≤ c'.score := by
  have hk : 0 < 1-c.q-i.t := by linarith [i.small]
  have hm : i.r + c.D i.r ≠ 0 := by rw [i.sumD]; exact mul_ne_zero (neg_ne_zero.mpr hk.ne') i.nz
  let b := c.oblique i.r
  have he : b.q = -i.t / (1-c.q-i.t) := by
    dsimp only [b]
    rw [c.oblique_q, i.sumD, r]
    have hw := i.nz
    field_simp
  have hb : b.q * (1-c.q-i.t) = -i.t := (eq_div_iff hk.ne').mp he
  have hneg : b.q < 0 := he.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos i.pos) hk)
  have hhalf : -(1/2) ≤ b.q := by rw [he, le_div_iff₀ hk]; linarith
  have hbetter : c.q ≤ b.q := by
    rw [he, le_div_iff₀ hk]
    nlinarith only [mul_nonneg (show 0 ≤ 1-c.q by linarith) (sub_nonneg.mpr hmin)]
  have hsmall : 0 ≤ 1 + b.q*(1-2*c.q) := by
    apply nonneg_of_mul_nonneg_left (b := 1-c.q-i.t) _ hk
    rw [show (1+b.q*(1-2*c.q))*(1-c.q-i.t) = (1-c.q)*(1-2*i.t) by
      linear_combination (1-2*c.q)*hb]
    exact mul_nonneg (by linarith) (by linarith)
  refine ⟨b, ⟨c.obliqueChange i.root hm⟩, hhalf, hneg, ?_⟩
  have hid : b.score = (b.q-c.q)*(1+b.q*(1-2*c.q)) := by
    obtain ⟨hu,hv⟩ := c.oblique_BC i.r
    change b.B = 1 + (1-2*b.q)*c.q at hu
    change b.C = -c.q + b.q*c.q^2 at hv
    rw [Chart.score,hu,hv]; ring
  rw [hid]
  exact mul_nonneg (sub_nonneg.mpr hbetter) hsmall

end IndexData

theorem least_index (hq : c.q < 0) (hC : 0 < c.C) :
    ∃ c' : Chart, Nonempty (ChartChange c.field c'.field) ∧
      -(1/2) ≤ c'.q ∧ c'.q < 0 ∧ 0 ≤ c'.score := by
  obtain ⟨i⟩ := c.indexData hq hC
  obtain ⟨j,hj⟩ : ∃ j : IndexData c, j.t ≤ 1/2 := by
    rcases le_or_gt i.t (1/2) with hl | hr
    · exact ⟨i,hl⟩
    · exact ⟨i.exchange, show 1-i.t ≤ 1/2 by linarith⟩
  rcases le_or_gt j.t (-c.q) with hl | hr
  · exact j.alternate hq hl hj
  refine ⟨c, ⟨ChartChange.refl _⟩, by linarith, hq, ?_⟩
  rw [j.score]
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)

/-- Equality at −1/2 forces zero trace everywhere in an occupied chart. -/
theorem half_ne {a : Plane} (ha : a ∈ c.field.marks) (ht : c.field.trace a ≠ 0)
    (hs : 0 ≤ c.score) : c.q ≠ -(1/2) := by
  intro he
  have hB : c.B = 0 := by rw [score, he] at hs; nlinarith only [hs]
  obtain ⟨t,hp,hz⟩ := mark_root ha
  have hn := left_ne_zero_of_mul hp.ne'
  have hd : c.d = 0 := by
    rw [he,hB] at hz
    apply (mul_eq_zero.mp (show c.d*t = 0 by linarith only [hz])).resolve_right hn
  apply ht
  dsimp [field, Field.trace, Poly.dx, Poly.dy]
  rw [hB,hd,he]
  ring

end Perko.Chart
end
end FourCycles
