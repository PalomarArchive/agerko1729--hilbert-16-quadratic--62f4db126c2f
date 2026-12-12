module

public import FourCycles.ShiftedShot
public import FourCycles.SlideMove

@[expose] public section

/-! # Normalizing the section of a physical energy graph to ordinate one -/

namespace FourCycles.Source.Shift
open Set Filter Slide
open Response (Side)
open scoped Topology
noncomputable section
variable {c d : Perko.Chart} {a k : ℝ}

structure SectionScale (v : Side c) (w : Side d) : Prop where
  positive : 0 < v.m
  unit : w.m=1
  same : v.e=w.e
  g : c.g=d.g
  direction : ∀ z, d.field.eval (rescale v.m z)=v.m • rescale v.m (c.field.eval z)

namespace SectionScale
variable {v : Side c} {w : Side d} (h : SectionScale v w)
include h

def factor (_ : SectionScale v w) := v.m*w.weight 1/v.weight v.m

theorem factor_ne : h.factor ≠ 0 :=
  div_ne_zero (mul_ne_zero h.positive.ne' (w.weight_ne _)) (v.weight_ne _)

theorem row (a : ℝ) : w.y (a/v.m)=v.y a/v.m := by
  rw [Side.y,Side.y,h.unit,h.same]
  field_simp [h.positive.ne']

theorem fields (hk : k^2=1) (z : Plane) :
    (oriented d.field k).eval (rescale v.m z)=v.m • rescale v.m ((oriented c.field k).eval z) := by
  rw [orient_eval hk,orient_eval hk,h.direction,smul_comm]
  congr 1
  apply Prod.ext <;> dsimp [rescale] <;> ring

theorem transfer (hk : k^2=1) (q : sideShot v k a) :
    foot w k (a/v.m)=(q.d/v.m,rescale v.m (q.z q.d)) := by
  let r := scaledShot h.g h.positive (h.fields hk) q
  unfold foot outlet turning
  rw [h.unit,h.row,r.terminal]
  change (q.d/v.m,rescale v.m (q.z (v.m*(q.d/v.m))))=_
  rw [mul_div_cancel₀ _ h.positive.ne']

theorem velocity_eq (hk : k^2=1) (q : sideShot v k a) :
    velocity w k (a/v.m)=h.factor*velocity v k a := by
  rw [velocity,velocity,landing,landing,h.transfer hk q,sideShot.foot_eq q,h.unit,h.g,div_one]
  change w.weight 1*(v.m*(q.z q.d).1+d.g)=h.factor*(v.weight v.m*((q.z q.d).1+d.g/v.m))
  unfold factor
  field_simp [h.positive.ne',v.weight_ne _]

theorem energy_eq (hk : k^2=1) (q : sideShot v k a) :
    energy w k (a/v.m)=h.factor^2*energy v k a := by
  rw [energy,energy,h.velocity_eq hk q]
  ring

theorem energy_deriv (hk : k^2=1) (q : sideShot v k a) (hu : Returning v a) :
    deriv (energy w k) (a/v.m)=h.factor^2*v.m*deriv (energy v k) a := by
  let f := fun x : ℝ => x*v.m
  have he : f (a/v.m)=a := div_mul_cancel₀ _ h.positive.ne'
  have hd : HasDerivAt f v.m (a/v.m) := by
    simpa only [one_mul] using (hasDerivAt_id' (a/v.m)).mul_const v.m
  have ht : Tendsto f (𝓝 (a/v.m)) (𝓝 a) := by simpa only [he] using hd.continuousAt.tendsto
  have hh : energy w k =ᶠ[𝓝 (a/v.m)] fun x => h.factor^2*energy v k (f x) := by
    filter_upwards [ht.eventually (sideShot.smooth q hu hk).2] with x hx
    have hw := h.energy_eq hk hx.some
    rwa [show f x/v.m=x from mul_div_cancel_right₀ _ h.positive.ne'] at hw
  have hd' : HasDerivAt (energy v k) (deriv (energy v k) a) (f (a/v.m)) := by
    rw [he]
    exact (sideShot.smooth_energy q hu hk).differentiableAt.hasDerivAt
  rw [(((hd'.comp (a/v.m) hd).const_mul (h.factor^2)).congr_of_eventuallyEq hh).deriv]
  ring

theorem rates (q : Passage v a) (hu : Returning v a) :
    (graph w).path.t (a/v.m)=(graph v).path.t a ∧ (graph w).path.z (a/v.m)=(graph v).path.z a := by
  have hk := Passage.rev_unit v
  have hp := h.positive
  have hf := h.factor_ne
  constructor
  · change -Real.log (deriv (energy w w.e) (a/v.m)/deriv (energy w (-w.e)) (a/v.m))=_
    rw [←h.same,h.energy_deriv v.unit q.ret hu,h.energy_deriv hk q.launch hu,
      mul_div_mul_left _ _ (show h.factor^2*v.m ≠ 0 by positivity)]
    rfl
  have he (x : ℝ) : speed (h.factor^2*x)=|h.factor| *speed x := by
    unfold speed
    rw [show 2*(h.factor^2*x)=h.factor^2*(2*x) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  change Response.z (speed (energy w (-w.e) (a/v.m))) (speed (energy w w.e (a/v.m)))=_
  rw [←h.same,h.energy_eq hk q.launch,h.energy_eq v.unit q.ret,he,he,Response.z,
    ←mul_sub,←mul_add,mul_div_mul_left _ _ (abs_ne_zero.mpr hf)]
  rfl

end SectionScale

theorem from_original {p : Params} (hp : p.saddleRange) :
    SectionScale (Saddle.Measure.lower p) (side p p.A) :=
  ⟨hp.1,rfl,rfl,rfl,back_velocity hp.1⟩

theorem between {p : Params} (s : ℝ) {u : ℝ} (hu : u < 1) :
    SectionScale (move (side p s) u) (side p (s*(1-u))) := by
  have hm : (move (side p s) u).m=1-u := side_y p s u
  refine ⟨hm.symm ▸ sub_pos.mpr hu,rfl,rfl,rfl,?_⟩
  intro z
  rw [hm]
  generalize hv : 1-u=v
  have hpos : 0 < v := hv ▸ sub_pos.mpr hu
  apply Prod.ext <;> dsimp [Field.eval,Perko.Chart.back,Perko.Chart.field,shift,Poly.eval,rescale] <;>
    generalize p.A/(1+2*p.q)=g <;> field_simp; ring

theorem rescaled_rates {p : Params} {s a : ℝ} (h : Active (side p s) a) :
    ∀ᶠ u in 𝓝 (0:ℝ),
      (graph (side p (s*(1-u)))).path.t ((a-u)/(1-u))=(graph (move (side p s) u)).path.t (a-u) ∧
      (graph (side p (s*(1-u)))).path.z ((a-u)/(1-u))=(graph (move (side p s) u)).path.z (a-u) := by
  let q := h.shots.some
  have hp := (moving_end q.launch h.toReturning (Passage.rev_unit _)).1
  have hn := (moving_end q.ret h.toReturning (side p s).unit).1
  filter_upwards [eventually_lt_nhds zero_lt_one,hp,hn,returning_move h.toReturning] with u hu hp hn hi
  let w : Passage (move (side p s) u) (a-u) := ⟨hp.some,hn.some⟩
  have hh := (between s hu).rates w hi
  rwa [show (move (side p s) u).m=1-u from side_y p s u] at hh

end
end FourCycles.Source.Shift
