module

public import FourCycles.ZoomShot

@[expose] public section

/-!
# Analytic flow endpoints of the zoomed quadratic fields

The divided terminal energies have removable singularities
at the saddle parameter. We identify each with the squared
section velocity of a transverse shot through the linear
limit and its analytic continuation.
-/
namespace FourCycles.Slide.SaddleEnd
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {c : Perko.Chart} {J A B k l x m : ℝ}

structure Limit (c : Perko.Chart) (J A B : ℝ) : Prop where
  pos : 0 < J
  zero : c.R J=0
  positive : 0 < A
  saddle : 0 < B
  damping : A= -c.damping J
  restoring : B=J*deriv c.R J

theorem Limit.tube (h : Limit c J A B) (hk : k^2=1) (hx : x ∈ Ioo 0 1) (v : Data c J 0 k x) :
    AnalyticAt ℝ (fun q : Plane => flux c J (q.1-J) k q.2) (J,x) ∧
      ∀ᶠ q : Plane in 𝓝 (J,x), Nonempty (Data c J (q.1-J) k q.2) := by
  let pc := fun q : Plane => Flow.coefficients (oriented (zoom c J (q.1-J)) k)
  let w := fun q : Plane => initial c J (q.1-J) (1-q.2)
  let m := fun _ : Plane => (1:ℝ)
  have hc : AnalyticAt ℝ pc (J,x) := by
    rcases pm hk with rfl|rfl
    all_goals
      unfold pc
      simp only [forward_field,reverse_field]
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i
      fin_cases i <;> simp [Flow.coefficients,zoom,Field.reverse,Poly.negative] <;> fun_prop
  have hv : J+(J-J)*(1-x) ≠ 0 := by simpa using h.pos.ne'
  have hw : AnalyticAt ℝ w (J,x) := by
    apply ContDiffAt.analyticAt
    unfold w initial
    fun_prop (disch := assumption)
  have hr : ∀ᶠ u in 𝓝 (J,x), ((Flow.field (pc u)).eval (w u)).2=0 := by
    have hi : ContinuousAt (fun q : Plane => J+(q.1-J)*(1-q.2)) (J,x) := by fun_prop
    filter_upwards [hi.eventually_ne hv] with u hu
    change ((oriented (zoom c J (u.1-J)) k).eval (initial c J (u.1-J) (1-u.2))).2=0
    rw [orient_eval hk]
    change k*((zoom c J (u.1-J)).eval (initial c J (u.1-J) (1-u.2))).2=0
    rw [initial_rest hu,mul_zero]
  have ha : 0 < (m (J,x)-(w (J,x)).2)*acc (Flow.field (pc (J,x))) (w (J,x)) := by
    change 0 < (1-(1-x))*acc (oriented (zoom c J (J-J)) k) (initial c J (J-J) (1-x))
    rw [sub_self,orient_acc hk,initial_acc h.pos,←h.restoring]
    exact mul_pos (by linarith only [hx.1]) (mul_pos h.saddle (sub_pos.mpr hx.2))
  have p : Shot (Flow.field (pc (J,x))) (w (J,x)) (m (J,x)) := by
    change Data c J (J-J) k x
    rwa [sub_self]
  obtain ⟨he,hu⟩ := Shot.tube (p := (J,x)) (c := pc) (w := w) (m := m) p hc hw analyticAt_const hr ha
  refine ⟨?_,hu⟩
  let z := fun u => (endpoint pc w m u).2
  have hz : ContDiffAt ℝ ω z (J,x) := he.contDiffAt.snd
  change AnalyticAt ℝ (fun u : Plane => ((zoom c J (u.1-J)).eval (z u)).2^2/2) (J,x)
  simp only [zoom_y]
  apply ContDiffAt.analyticAt
  fun_prop

def branch (g : ℝ → ℝ) (r s x : ℝ) := g (r*x)/s^2

def bundle (c : Perko.Chart) (J A B m : ℝ) : Graph :=
  if m=J then graph (LinearSaddle.side A B) else
    ⟨branch (graph (original c m)).E (J-m) (factor c J m),
      branch (graph (original c m)).N (J-m) (factor c J m)⟩

theorem Limit.branch (h : Limit c J A B) (hk : k^2=1) (hl : l= -k) (hx : x ∈ Ioo 0 1)
    (f : ∀ x ∈ Ioo 0 1, Nonempty (sideShot (LinearSaddle.side A B) l x)) :
    AnalyticAt ℝ (fun p : Plane => if p.1=J then energy (LinearSaddle.side A B) l p.2
      else branch (energy (original c p.1) k) (J-p.1) (factor c J p.1) p.2) (J,x) := by
  let v := from_linear h.pos h.damping h.restoring hk hl (f x hx).some
  obtain ⟨ha,hn⟩ := h.tube hk hx v
  apply ha.congr
  have ht : ContinuousAt (fun p : Plane => J+(p.1-J)*(1-p.2)) (J,x) := by fun_prop
  have hy : J+(J-J)*(1-x) ≠ 0 := by simpa using h.pos.ne'
  filter_upwards [hn,ht.eventually_ne hy,(continuousAt_fst : ContinuousAt Prod.fst (J,x)).eventually_const_lt h.pos,
    (continuousAt_snd : ContinuousAt Prod.snd (J,x)).eventually_mem (isOpen_Ioo.mem_nhds hx)]
    with p hp hrow hm ha
  split_ifs with he
  · rw [he,sub_self]
    exact linear_flux h.pos h.damping h.restoring hk hl (f _ ha).some
  rw [SaddleEnd.branch,physical_flux h.pos h.zero hk hm he hrow hp.some,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (factor_ne hm he))]

theorem Limit.energies (h : Limit c J A B) (hx : x ∈ Ioo 0 1) :
    AnalyticAt ℝ (fun v : Plane => (bundle c J A B v.1).E v.2) (J,x) ∧
    AnalyticAt ℝ (fun v : Plane => (bundle c J A B v.1).N v.2) (J,x) := by
  have hu (x : ℝ) (hx : x ∈ Ioo 0 1) := (LinearSaddle.active h.positive h.saddle hx).shots.some
  have h₁ := h.branch (k := -1) (l := -(-1)) (by norm_num) rfl hx (fun y hy => ⟨(hu y hy).launch⟩)
  have h₂ := h.branch (k := 1) (l := -1) (by norm_num) rfl hx (fun y hy => ⟨(hu y hy).ret⟩)
  refine ⟨h₁.congr ?_,h₂.congr ?_⟩
  all_goals filter_upwards [] with q
  all_goals unfold bundle
  all_goals split_ifs <;> rfl

end
end FourCycles.Slide.SaddleEnd
