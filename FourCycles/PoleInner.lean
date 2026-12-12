module

public import FourCycles.PoleDeficit

@[expose] public section

/-!
# Shape of the interior slope in §10

In the interval between the damping roots, the three pole terms
can be grouped as the reciprocal powers of a single displacement.
-/

namespace FourCycles.PoleBasis.Mix
open Set Filter
open scoped Topology
noncomputable section

variable (c : Mix)
def u (z : ℝ) := z-c.b
def c₁ := c.t+c.n*((1+c.a)*(c.a-c.b)+(1+c.b)*(1+c.a+c.b))
def c₂ := c.n*(1+c.b)*c.b*(2+c.a+2*c.b)
def c₃ := c.n*(1+c.b)^2*c.b^2
def Y (z : ℝ) := c.d*(c.a-c.b-z)-c.c₁/c.u z-c.c₂/(c.u z)^2-c.c₃/(c.u z)^3
def Y1 (z : ℝ) := -c.d+c.c₁/(c.u z)^2+2*c.c₂/(c.u z)^3+3*c.c₃/(c.u z)^4
def Y2 (z : ℝ) := -(2*c.c₁/(c.u z)^3+6*c.c₂/(c.u z)^4+12*c.c₃/(c.u z)^5)

theorem coeff (hc : c.valid) : 0 < c.c₁ ∧ 0 < c.c₂ ∧ 0 < c.c₃ := by
  obtain ⟨hb,hs,_,ht,hn⟩ := hc
  have ha : 0 < c.a := by linarith
  have hab : 0 < c.a-c.b := by linarith
  unfold c₁ c₂ c₃
  exact ⟨by positivity,by positivity,by positivity⟩

variable {z : ℝ}

theorem inner (hz : c.b < z) : c.value z = (1+z)^2*c.Y z := by
  have hb : z-c.b ≠ 0 := (sub_pos.mpr hz).ne'
  unfold value D T N G w Y c₁ c₂ c₃ u
  rw [show c.b-z=-(z-c.b) by ring]
  field_simp; ring

theorem Yd (hz : c.b < z) : HasDerivAt c.Y (c.Y1 z) z := by
  have hn : c.u z ≠ 0 := (sub_pos.mpr hz).ne'
  have h : HasDerivAt c.u 1 z := (hasDerivAt_id z).sub_const c.b
  have h₁ := (hasDerivAt_const z c.c₁).div h hn
  have h₂ := (hasDerivAt_const z c.c₂).div (h.pow 2) (pow_ne_zero 2 hn)
  have h₃ := (hasDerivAt_const z c.c₃).div (h.pow 3) (pow_ne_zero 3 hn)
  have d := ((hasDerivAt_id z).const_sub (c.a-c.b)).const_mul c.d
  apply (((d.sub h₁).sub h₂).sub h₃).congr_deriv
  dsimp [Y1]; field_simp; ring

theorem Y1d (hz : c.b < z) : HasDerivAt c.Y1 (c.Y2 z) z := by
  have hn : c.u z ≠ 0 := (sub_pos.mpr hz).ne'
  have h : HasDerivAt c.u 1 z := (hasDerivAt_id z).sub_const c.b
  have h₁ := (hasDerivAt_const z c.c₁).div (h.pow 2) (pow_ne_zero 2 hn)
  have h₂ := (hasDerivAt_const z (2*c.c₂)).div (h.pow 3) (pow_ne_zero 3 hn)
  have h₃ := (hasDerivAt_const z (3*c.c₃)).div (h.pow 4) (pow_ne_zero 4 hn)
  apply (((h₁.const_add (-c.d)).add h₂).add h₃).congr_deriv
  dsimp [Y2]; field_simp; ring

theorem inner₁ (hz : c.b < z) :
    c.first z = 2*(1+z)*c.Y z+(1+z)^2*c.Y1 z := by
  have h : c.value =ᶠ[𝓝 z] fun x => (1+x)^2*c.Y x :=
    (eventually_gt_nhds hz).mono (fun _ hx => c.inner hx)
  have d := (((hasDerivAt_id z).const_add 1).pow 2).mul (c.Yd hz)
  have he := (c.deriv (sub_neg.mpr hz).ne).unique (d.congr_of_eventuallyEq h)
  rw [he]; dsimp; ring

theorem inner₂ (hz : c.b < z) :
    c.second z = 2*c.Y z+4*(1+z)*c.Y1 z+(1+z)^2*c.Y2 z := by
  have h : c.first =ᶠ[𝓝 z] fun x => 2*(1+x)*c.Y x+(1+x)^2*c.Y1 x :=
    (eventually_gt_nhds hz).mono (fun _ hx => c.inner₁ hx)
  have d := (hasDerivAt_id z).const_add 1
  have hd := ((d.const_mul 2).mul (c.Yd hz)).add ((d.pow 2).mul (c.Y1d hz))
  have he := (c.deriv₂ (sub_neg.mpr hz).ne).unique (hd.congr_of_eventuallyEq h)
  rw [he]; dsimp; ring

theorem concave (hc : c.valid) (hz : c.b < z) : c.Y2 z < 0 := by
  have hu : 0 < c.u z := sub_pos.mpr hz
  obtain ⟨h₁,h₂,h₃⟩ := c.coeff hc
  unfold Y2
  apply neg_neg_of_pos
  positivity

theorem falling (hc : c.valid) : StrictAntiOn c.Y1 (Ioi c.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx => (c.Y1d hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [(c.Y1d (interior_subset hx)).deriv]
  exact c.concave hc (interior_subset hx)

end
end FourCycles.PoleBasis.Mix
