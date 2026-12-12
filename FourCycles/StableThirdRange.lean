module

public import FourCycles.StableThirdPacked

@[expose] public section

/-! # Parameter ranges for the one-third rate comparison -/

namespace FourCycles.One.Stable.Third
open Set
noncomputable section
set_option maxHeartbeats 2000000

def bins (a r s : ℝ) : Basis ℝ :=
  ⟨(1-r^3)*(1+a*r^3),
   (1-s^3)*(a+s^3),
   (2-a*r^3)*(1-r^3)+r^3*(1+a*r^3),
   3*s^3*(a+s^3)+a*(1-s^3),
   3*((3-6*a)*r^4+2*a*r^6-4*(1-a)*r^3+1),
   3*((3-6*a)*s^2+2*a-4*(1-a)*s^3+s^6)⟩

def goal (i : Row) (a r s : ℝ) : ℝ :=
  let b := bins a r s
  match i with
  | .large => 28*b.L^2-6*b.D*b.U
  | .low | .high => 6*b.V*b.H-28*b.M^2
  | .direct | .near => s^2*b.H*b.L^2-r^4*b.D*b.M^2
  | .mixed => 2*(b.V*b.H*b.L^2-b.U*b.M^2*b.D)+b.U*b.M^2*b.L*r^3*(a-5*s^3)

private def scale (i : Row) (t : Triple ℝ) : ℝ :=
  match i with
  | .large => t.z^2*t.d^12
  | .low | .high => t.z^2*t.f^12
  | .direct | .near => t.z^3*t.d^12*t.f^12
  | .mixed => t.z^5*t.d^15*t.f^15

variable {a r s u v w : ℝ}

private theorem mult (i : Row) (t : Triple ℝ) (hA : t.a = a*t.z)
    (hR : t.r = r*t.d) (hS : t.s = s*t.f) :
    rowR i t (basisR t) = goal i a r s*scale i t := by
  let b := bins a r s
  have hL : (basisR t).L = b.L*t.z*t.d^6 := by
    simp only [basisR,b,bins,hA,hR];ring
  have hD : (basisR t).D = b.D*t.z*t.d^6 := by
    simp only [basisR,b,bins,hA,hR];ring
  have hU : (basisR t).U = b.U*t.z*t.d^6 := by
    simp only [basisR,b,bins,hA,hR];ring
  have hM : (basisR t).M = b.M*t.z*t.f^6 := by
    simp only [basisR,b,bins,hA,hS];ring
  have hH : (basisR t).H = b.H*t.z*t.f^6 := by
    simp only [basisR,b,bins,hA,hS];ring
  have hV : (basisR t).V = b.V*t.z*t.f^6 := by
    simp only [basisR,b,bins,hA,hS];ring
  cases i <;> simp only [rowR,goal,scale,hL,hM,hD,hH,hU,hV,hR,hS,hA] <;>
    unfold b <;> ring

private theorem valid (i : Row) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hA : (tripleR i u v w).a = a*(tripleR i u v w).z)
    (hR : (tripleR i u v w).r = r*(tripleR i u v w).d)
    (hS : (tripleR i u v w).s = s*(tripleR i u v w).f) : 0 ≤ goal i a r s := by
  have hh := nonneg i hu hv hw
  rw [mult i _ hA hR hS] at hh
  have hp : 0 < scale i (tripleR i u v w) := by
    delta tripleR
    cases i <;> simp [scale] <;> positivity
  exact nonneg_of_mul_nonneg_left hh hp

private theorem param {x y z : ℝ} (h₁ : x ≤ y) (h₂ : y < z) :
    ∃ t : ℝ, 0 ≤ t ∧ x+z*t = y*(1+t) := by
  let t := (y-x)/(z-y)
  have h : t*(z-y) = y-x := div_mul_cancel₀ _ (sub_pos.mpr h₂).ne'
  exact ⟨t,div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le),by linear_combination h⟩

theorem large (ha : a ∈ Ioo 0 2) (hr : r ∈ Ico (3/5) 1) : 0 ≤ goal .large a r s := by
  obtain ⟨u,hu,hA⟩ := param ha.1.le ha.2
  obtain ⟨v,hv,hR⟩ := param hr.1 hr.2
  change 0 ≤ goal .large a r 0
  apply valid .large hu hv le_rfl
  · change 2*u = a*(1+u)
    linarith
  · change 3+5*v = r*(5*(1+v))
    linear_combination 5*hR
  change 0 = 0*(1+0)
  ring

private theorem mainA {S F : ℝ} (ha : 2*s^3/3+2*u = a*(1+u)) (hs : S = s*F) :
    2*S^3+6*u*F^3 = a*(3*(1+u)*F^3) := by
  rw [hs]
  linear_combination 3*F^3*ha

theorem weight (ha : a ∈ Ico (2*s^3/3) 2) (hs : s ∈ Ioo 0 1) : 0 ≤ goal .low a r s := by
  obtain ⟨u,hu,hA⟩ := param ha.1 ha.2
  change 0 ≤ goal .low a 0 s
  rcases lt_or_ge s (1/2) with ht|ht
  · obtain ⟨w,hw,hS⟩ := param hs.1.le ht
    have h : w = s*(2*(1+w)) := by linear_combination 2*hS
    exact valid .low hu (v := 0) le_rfl hw (mainA hA h) (by delta tripleR;simp) h
  obtain ⟨w,hw,hS⟩ := param ht hs.2
  have h : 1+2*w = s*(2*(1+w)) := by linear_combination 2*hS
  exact valid .high hu (v := 0) le_rfl hw (mainA hA h) (by delta tripleR;simp) h

theorem small (ha : a ∈ Ico (2*s^3/3) 2) (hr : r ∈ Ioo 0 (3/5)) (hs : s ∈ Ioo 0 1) :
    0 ≤ goal .direct a r s ∨ 2*s^3 ≤ a ∧ 0 ≤ goal .mixed a r s := by
  obtain ⟨v,hv,hR⟩ := param hr.1.le hr.2
  let R := 3*v
  let D := 5*(1+v)
  have h : R = r*D := by unfold R D;linear_combination 5*hR
  by_cases hs' : 2*r^2 ≤ s
  · obtain ⟨w,hw,hS⟩ := param hs' hs.2
    obtain ⟨u,hu,hA⟩ := param ha.1 ha.2
    have h' : 2*R^2+w*D^2 = s*((1+w)*D^2) := by
      rw [h];linear_combination D^2*hS
    exact .inl (valid .direct hu hv hw (mainA hA h') h h')
  rcases lt_or_ge a (2*s^3) with ha'|ha'
  · obtain ⟨w,hw,hS⟩ := param hs.1.le hs.2
    obtain ⟨u,hu,hA⟩ := param ha.1 ha'
    let F := 1+w
    have h' : w = s*F := by unfold F;linarith
    have h'' : 2*w^3*(1+3*u) = a*(3*(1+u)*F^3) := by
      rw [h'];linear_combination 3*F^3*hA
    exact .inl (valid .near hu hv hw h'' h h')
  obtain ⟨w,hw,hS⟩ := param hs.1.le (lt_of_not_ge hs')
  obtain ⟨u,hu,hA⟩ := param ha' ha.2
  let S := 2*R^2*w
  let F := (1+w)*D^2
  have h' : S = s*F := by unfold S F;rw [h];linear_combination D^2*hS
  have h'' : 2*S^3+2*u*F^3 = a*((1+u)*F^3) := by
    rw [h'];linear_combination F^3*hA
  exact .inr ⟨ha',valid .mixed hu hv hw h'' h h'⟩

end
end FourCycles.One.Stable.Third
