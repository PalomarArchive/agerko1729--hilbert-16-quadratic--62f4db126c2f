module

public import FourCycles.SlideTangent
public import FourCycles.SectionScale
public import FourCycles.ShiftPanel

@[expose] public section

/-!
# The increase of the exterior speed ratio during the slide

In normalized coordinates the fixed-turn curve has displacement
(a-u)/(1-u), where u is the fractional change of the section.
Scaling preserves duration and speed ratio along this curve.
-/

namespace FourCycles.Source.Shift
open Set Filter Slide
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {z t : ℝ}

theorem Valid.opening (h : Valid p b) (hz : z ∈ Ico 0 p.A) (ht : 0 < t) :
    ∀ᶠ u in 𝓝[>] z, (target (panelPath p z) 1).z t < (target (panelPath p u) 1).z t := by
  let s := p.A-z
  let a := select (panelPath p z) 1 t
  have hs : s ∈ Icc 0 p.A := reversed ⟨hz.1,hz.2.le⟩
  have hs' : 0 < s := sub_pos.mpr hz.2
  have ha : a ∈ Ioo 0 1 := (h.face hs).in_range ht
  let w := h.active hs ha
  let f := fold w.datum h.range h.rep hs ha.2
  obtain ⟨h₁,h₂⟩ := h.end_signs hs
  obtain ⟨hD,hZ,hi⟩ := w.moving_rate f (h.exterior hs hs' ha rfl) h₁ h₂
  let u := fun x => (x-z)/s
  have hu : u z=0 := by simp only [u,sub_self,zero_div]
  have hd : HasDerivAt u (1/s) z := ((hasDerivAt_id' z).sub_const z).div_const s
  let v := fun x => (a-u x)/(1-u x)
  have hv : DifferentiableAt ℝ v z :=
    ((hd.const_sub a).div (hd.const_sub 1) (by rw [hu]; norm_num)).differentiableAt
  have he : v z=a := by simp [v,hu]
  obtain ⟨hsD,hsZ⟩ := (shape p z).coordinates w
  apply h.panel.opening hz ht (show a=select (panelPath p z) 1 t from rfl) hsD hsZ hv he
  let D := fun u => (graph (move (side p s) u)).duration (a-u)
  let Z := fun u => (graph (move (side p s) u)).path.z (a-u)
  have hv' : ∀ᶠ x in 𝓝 z, (panelPath p x).t (v x)=D (u x) ∧ (panelPath p x).z (v x)=Z (u x) := by
    have hh : Tendsto u (𝓝 z) (𝓝 0) := hu ▸ hd.continuousAt.tendsto
    filter_upwards [hh.eventually (rescaled_rates w)] with x hx
    have hs'' : s*(1-u x)=p.A-x := by
      unfold u
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hs'.ne']
      unfold s; ring
    rw [hs''] at hx
    exact hx
  have hD' : HasDerivAt D (deriv D 0) (u z) := by rw [hu]; exact hD.hasDerivAt
  have hZ' : HasDerivAt Z (deriv Z 0) (u z) := by rw [hu]; exact hZ.hasDerivAt
  rw [((hD'.comp z hd).congr_of_eventuallyEq (hv'.mono fun _ h => h.1)).deriv,
      ((hZ'.comp z hd).congr_of_eventuallyEq (hv'.mono fun _ h => h.2)).deriv,←mul_assoc]
  exact mul_lt_mul_of_pos_right hi (one_div_pos.mpr hs')

end
end FourCycles.Source.Shift
