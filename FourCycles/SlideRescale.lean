module

public import FourCycles.SlidePanel

@[expose] public section

/-! # A change of scale in the turn variable on a full interval -/
namespace FourCycles.Slide
open Set
noncomputable section

def rescale (v : Path) (k : ℝ) : Path :=
  ⟨fun x => v.t (k*x),fun x => v.z (k*x),fun x => v.u (k*x),
    fun x => v.g (k*x),fun x => k*v.f (k*x)⟩

variable {v : Path} {x k t : ℝ}

theorem mul_unit (hk : 0 < k) (hx : x ∈ Ioo 0 1) : k*x ∈ Ioo 0 k :=
  ⟨mul_pos hk hx.1,(mul_lt_mul_of_pos_left hx.2 hk).trans_eq (mul_one k)⟩

theorem div_unit (hk : 0 < k) (hx : x ∈ Ioo 0 k) : x/k ∈ Ioo 0 1 :=
  ⟨div_pos hx.1 hk,(div_lt_one hk).mpr hx.2⟩

theorem Motion.rescaled (h : Motion v (k*x)) (hk : 0 < k) : Motion (rescale v k) x := by
  have he : HasDerivAt (fun x : ℝ => k*x) k x := by simpa using (hasDerivAt_id' x).const_mul k
  refine ⟨mul_pos hk h.pos,(h.scale.comp x he.differentiableAt).const_mul k,h.bounds,?_,?_,?_⟩
  · apply (h.time.comp x he).congr_deriv; dsimp only [rescale]; ring
  · apply (h.value.comp x he).congr_deriv; dsimp only [rescale]; ring
  · apply (h.first.comp x he).congr_deriv; dsimp only [rescale]; ring

theorem Face.rescaled (h : Face v k) (hk : 0 < k) : Face (rescale v k) 1 := by
  refine ⟨fun x hx => (h.motion _ (mul_unit hk hx)).rescaled hk,
    fun x hx => h.pos _ (mul_unit hk hx),fun x hx => h.clock _ (mul_unit hk hx),
    fun x hx => h.advance _ (mul_unit hk hx),?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,hx'⟩ := h.short t ht
    exact ⟨x/k,div_unit hk hx,by simpa [rescale,mul_div_cancel₀ _ hk.ne'] using hx'⟩
  intro t ht
  obtain ⟨x,hx,hx'⟩ := h.long t ht
  exact ⟨x/k,div_unit hk hx,by simpa [rescale,mul_div_cancel₀ _ hk.ne'] using hx'⟩

theorem Face.equivalent (h : Face v k) (hk : 0 < k) (ht : 0 < t) :
    (target (rescale v k) 1).z t=(target v k).z t := by
  let x := select (rescale v k) 1 t
  have hx := mul_unit hk ((h.rescaled hk).in_range ht)
  have ht' : v.t (k*x)=t := (h.rescaled hk).right ht
  exact (h.equal hx).symm.trans (congrArg (target v k).z ht')

end
end FourCycles.Slide
