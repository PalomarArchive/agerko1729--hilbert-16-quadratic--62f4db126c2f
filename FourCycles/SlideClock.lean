module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import FourCycles.SlideMotion
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! # Comparing two excursions at equal duration -/
namespace FourCycles.Slide
open Filter
open scoped Topology
noncomputable section

variable {p : Path} {x t : ℝ} {g : ℝ → ℝ}

structure Clock where
  z : ℝ → ℝ
  u : ℝ → ℝ
  h : ℝ → ℝ

structure Unit (w : Clock) (t : ℝ) : Prop where
  pos : 0 < w.u t
  advance : 0 < A t (w.z t)
  value : HasDerivAt w.z (A t (w.z t)/w.u t) t
  first : HasDerivAt w.u ((w.h t+B t*w.u t)/w.u t) t

def clock (p : Path) (g : ℝ → ℝ) : Clock := ⟨p.z ∘ g,p.u ∘ g,p.g ∘ g⟩

theorem Motion.unit (hp : Motion p (g t)) (hu : 0 < p.u (g t)) (ha : 0 < A t (p.z (g t)))
    (hi : ContinuousAt g t) (he : ∀ᶠ x in 𝓝 t, p.t (g x)=x) :
    Unit (clock p g) t := by
  have hk := hp.pos
  have hv := HasDerivAt.of_local_left_inverse hi hp.time (mul_pos hk hu).ne' he
  refine ⟨hu,ha,?_,?_⟩
  · apply (hp.value.comp t hv).congr_deriv
    dsimp only [clock,Function.comp_apply]
    rw [he.self_of_nhds]
    field_simp
  · apply (hp.first.comp t hv).congr_deriv
    dsimp only [clock,Function.comp_apply]
    rw [he.self_of_nhds]
    field_simp

variable {w : Clock}

def gap (p : Path) (w : Clock) := fun x => p.z x-w.z (p.t x)
def gapD (p : Path) (w : Clock) := fun x =>
  p.f x*(A (p.t x) (p.z x)-A (p.t x) (w.z (p.t x))*(p.u x/w.u (p.t x)))

theorem gap_deriv (v : Motion p x) (h : Unit w (p.t x)) :
    HasDerivAt (gap p w) (gapD p w x) x := by
  apply (v.value.sub (h.value.comp x v.time)).congr_deriv
  unfold gapD
  ring

theorem neutral (v : Motion p x) (h : Unit w (p.t x)) (he : gap p w x=0) :
    deriv (gap p w) x = (p.f x*A (p.t x) (w.z (p.t x))/w.u (p.t x))*(w.u (p.t x)-p.u x) := by
  rw [(gap_deriv v h).deriv]
  unfold gapD
  rw [sub_eq_zero.mp he]
  have hn := h.pos.ne'
  field_simp

theorem common (v : Motion p x) (h : Unit w (p.t x)) (he : gap p w x=0)
    (hd : deriv (gap p w) x=0) : p.u x=w.u (p.t x) := by
  rw [neutral v h he] at hd
  have hn := (div_pos (mul_pos v.pos h.advance) h.pos).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hn)).symm

private theorem joint {t v w : ℝ → ℝ} {r q x : ℝ} (ht : HasDerivAt t r x)
    (hv : HasDerivAt v q x) (hw : HasDerivAt w q x) (he : v x=w x) (hz : 0 < v x ∧ v x < 1) :
    ∃ a, HasDerivAt (fun y => A (t y) (v y)) a x ∧ HasDerivAt (fun y => A (t y) (w y)) a x := by
  let f := fun k : ℝ × ℝ => A k.1 k.2
  have h₁ : 1-v x ≠ 0 := (sub_pos.mpr hz.2).ne'
  have h₂ : 1+v x ≠ 0 := by linarith [hz.1]
  have h : DifferentiableAt ℝ f (t x,v x) := by
    unfold f A e
    fun_prop (disch := first | exact h₁ | exact h₂ | positivity)
  have dv := h.hasFDerivAt.comp_hasDerivAt x (ht.prodMk hv)
  have hh := h.hasFDerivAt
  have he' : (t x,v x)=(t x,w x) := by rw [he]
  have dw := (he' ▸ hh).comp_hasDerivAt x (ht.prodMk hw)
  refine ⟨_,dv,?_⟩
  rwa [← he'] at dw

/-- The factor in the curvature comparison is strictly positive. -/
theorem curvature (k : ∀ᶠ y in 𝓝 x, Motion p y ∧ Unit w (p.t y))
    (he : gap p w x=0) (hd : deriv (gap p w) x=0) :
    deriv (deriv (gap p w)) x =
      (p.f x^2*A (p.t x) (w.z (p.t x))/w.u (p.t x))*(w.h (p.t x)-p.g x) := by
  obtain ⟨v,h⟩ := k.self_of_nhds
  have hz : p.z x = w.z (p.t x) := sub_eq_zero.mp he
  have hu := common v h he hd
  have hn := h.pos.ne'
  have hv : HasDerivAt (w.z ∘ p.t) (p.f x*A (p.t x) (p.z x)) x := by
    apply (h.value.comp x v.time).congr_deriv
    rw [hu,hz]
    field_simp
  obtain ⟨u,h₁,h₂⟩ := joint v.time v.value hv hz v.bounds
  have hi := v.first.div (h.first.comp x v.time) hn
  have hf := v.scale.hasDerivAt.mul (h₁.sub (h₂.mul hi))
  have hnear : deriv (gap p w) =ᶠ[𝓝 x] gapD p w :=
    k.mono fun _ h' => (gap_deriv h'.1 h'.2).deriv
  change HasDerivAt (gapD p w) _ x at hf
  rw [hnear.deriv_eq,hf.deriv]
  dsimp
  rw [hz,hu]
  field_simp; ring

end
end FourCycles.Slide
