module

public import FourCycles.PoleSquares
public import FourCycles.PoleSimple
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Positive combinations of deficits

A positive deficit with positive derivative and positive P has a
strictly concave inverse two-thirds power in the height variable.
-/

namespace FourCycles.PoleBasis
open Set
noncomputable section

structure Good (h s v u : ℝ) : Prop where
  pos : 0 < s
  inc : 0 < v
  curvature : 0 < P h s v u

variable {h s t u v z r a b : ℝ}

theorem Good.Lpos (g : Good h s v u) : 0 < L h v u := by
  have hh := g.curvature
  unfold P at hh
  exact pos_of_mul_pos_right (by linarith [sq_nonneg v] : 0 < (3*s)*L h v u)
    (by linarith [g.pos])

theorem Good.add (g : Good h s v u) (f : Good h t z r) : Good h (s+t) (v+z) (u+r) := by
  have hs := g.pos
  have ht := f.pos
  have h₁ := g.curvature
  have h₂ := f.curvature
  have hi : (s*t)*P h (s+t) (v+z) (u+r) =
      t*(s+t)*P h s v u + s*(s+t)*P h t z r + 5*(s*z-t*v)^2 := by unfold P L; ring
  have hx : 0 < (s*t)*P h (s+t) (v+z) (u+r) := by rw [hi]; positivity
  exact ⟨add_pos hs ht, add_pos g.inc f.inc, pos_of_mul_pos_right hx (by positivity)⟩

theorem Good.scale (g : Good h s v u) (hr : 0 < r) : Good h (r*s) (r*v) (r*u) := by
  refine ⟨mul_pos hr g.pos, mul_pos hr g.inc, ?_⟩
  rw [show P h (r*s) (r*v) (r*u) = r^2*P h s v u by unfold P L; ring]
  exact mul_pos (by positivity) g.curvature

theorem Good.extend (g : Good h s v u) (ht : s ≤ t) : Good h t v u := by
  refine ⟨g.pos.trans_le ht,g.inc, g.curvature.trans_le ?_⟩
  unfold P
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) g.Lpos.le) _

theorem outer_inc (hz : 0 < z) (hzb : z < b) (hs : 5*b < 2*a-1) :
    0 < D1 a b z ∧ 0 < T1 b z ∧ 0 < N1 a b z := by
  have hd : 0 < 2*a-2*b-1-3*z := by linarith
  have ht : 0 < 2*b-z+1 := by linarith
  have he : 0 < b-z := sub_pos.mpr hzb
  have hn := Gs_positive (sub_pos.mpr hs) hz he
  rw [show z+(b-z)=b by ring, show (1+5*b+(2*a-1-5*b))/2=a by ring] at hn
  unfold D1 T1 N1
  exact ⟨by positivity,by positivity,by positivity⟩

theorem outer_gain (hz : 0 < z) (hzb : z < b) (hs : 5*b < 2*a-1) :
    D a b 0 < D a b z ∧ T b 0 < T b z ∧ N a b 0 < N a b z := by
  have hh (f df : ℝ → ℝ) (der : ∀ x, x < b → HasDerivAt f (df x) x)
      (dp : ∀ x, 0 < x → x < b → 0 < df x) : f 0 < f z := by
    have hm : StrictMonoOn f (Icc 0 z) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 z)
        (fun x hx => (der x (hx.2.trans_lt hzb)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro x hx
      rw [(der x (hx.2.trans hzb)).deriv]
      exact dp x hx.1 (hx.2.trans hzb)
    exact hm ⟨le_rfl,hz.le⟩ ⟨hz.le,le_rfl⟩ hz
  exact ⟨hh _ _ (fun x _ => Dd a b x) (fun _ hx hb => (outer_inc hx hb hs).1),
    hh _ _ (fun x hx => Td b x (sub_pos.mpr hx).ne')
      (fun _ hx hb => (outer_inc hx hb hs).2.1),
    hh _ _ (fun x hx => Nd a b x (sub_pos.mpr hx).ne')
      (fun _ hx hb => (outer_inc hx hb hs).2.2)⟩

end
end FourCycles.PoleBasis
