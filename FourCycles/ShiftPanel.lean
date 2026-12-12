module

public import FourCycles.ShiftedShot
public import FourCycles.ShotAnalytic
public import FourCycles.ShotDivergence

@[expose] public section

/-!
# Normalization by duration throughout the exterior family (§7.2)

The parameter z measures motion from the original section
towards zero. At z=A the rescaled field gives an affine model.
-/

namespace FourCycles.Source.Shift
open Set Filter Slide Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section

structure Valid (p : Params) (b : Positive.Profile) : Prop where
  range : p.saddleRange
  rep : Positive.Represents p b
  bounds : One.SourceBounds p b
  source : 0 < b.d
  sign : ∀ x ∈ Ioc 0 p.A, 0 < p.R x

variable {p : Params} {b : Positive.Profile} {s a z r : ℝ}

theorem valid_of_nest (hp : p.saddleRange) (hc : 1+4*p.k*p.C<0)
    (h : Positive.Represents p b) (hd : 0 < b.d) {m : Plane} (hr : Saddle.RegularNest p m)
    (hn : ¬ (p.field.nest m).Subsingleton) : Valid p b :=
  let d := One.source_bounds hp hc h hd hr hn
  ⟨hp,h,d,hd,Source.restoring hp d h hd hr hn⟩

def panelPath (p : Params) (z : ℝ) := (graph (side p (p.A-z))).path

theorem reversed {z A : ℝ} (hz : z ∈ Icc 0 A) : A-z ∈ Icc 0 A :=
  ⟨sub_nonneg.mpr hz.2,sub_le_self A hz.1⟩

namespace Valid
variable (h : Valid p b)
include h

theorem on_row (hs : s ∈ Icc 0 p.A) (ha : a ∈ Ico 0 1) :
    (side p s).e*(shift p s).back.R ((side p s).y a)<0 := by
  rw [Perko.Chart.back_force,side_y]
  have hh := restoring_pos h.range (h.rep.q ▸ b.q_pos) h.sign hs ⟨sub_pos.mpr ha.2,sub_le_self _ ha.1⟩
  exact mul_neg_of_neg_of_pos (by change (-1:ℝ)<0; norm_num) hh

theorem active (hs : s ∈ Icc 0 p.A) (ha : a ∈ Ioo 0 1) : Active (side p s) a := by
  have hr : Returning (side p s) a :=
    ⟨ha.1,zero_lt_one,by rw [side_y]; exact sub_pos.mpr ha.2,h.on_row hs ⟨ha.1.le,ha.2⟩⟩
  exact ⟨hr,rfl,hr.passage (fun _ hx => h.on_row hs ⟨hx.1,hx.2.trans_lt ha.2⟩),
    fun _ hx => drag_pos h.range hs ⟨hx.1,hx.2.trans_lt ha.2⟩⟩

def sample (hs : s ∈ Icc 0 p.A) (ha : a ∈ Ioo 0 1) (hr : r=(graph (side p s)).duration a) :
    Sample (graph (side p s)) a r :=
  let u := h.active hs ha
  u.sample (fold u.datum h.range h.rep hs ha.2) hr

theorem exterior (hs : s ∈ Icc 0 p.A) (hs' : 0 < s) (ha : a ∈ Ioo 0 1)
    (hr : r=(graph (side p s)).duration a) : Exterior (h.sample hs ha hr).wave.toWave p.γ :=
  Shift.exterior (h.active hs ha).datum h.range h.rep h.bounds h.source hs hs' ha.2
    (hr.trans (h.active hs ha).index.τ_eq.symm)

theorem affine (ha : a ∈ Ioo 0 1) (hr : r=(graph (side p 0)).duration a) :
    ∀ t ∈ Ioo 0 r, (h.sample ⟨le_rfl,h.range.1.le⟩ ha hr).wave.input t=p.γ := by
  let v := h.active (s := 0) ⟨le_rfl,h.range.1.le⟩ ha
  intro t ht
  exact affine_inputs v.datum h.range h.rep ha.2 ⟨ht.1,ht.2.trans_eq (hr.trans v.index.τ_eq.symm)⟩

theorem forward (hs : s ∈ Icc 0 p.A) (ha : a ∈ Ioo 0 1) :
    let v := (graph (side p s)).path
    0 < v.u a ∧ 0 < A (v.t a) (v.z a) := by
  let k := h.active hs ha
  let w := h.sample hs ha rfl
  apply w.forward
  intro t ht
  exact input k.datum h.range h.rep h.bounds h.source hs ha.2 t ⟨ht.1,ht.2.trans_eq k.index.τ_eq.symm⟩

theorem end_signs (hs : s ∈ Icc 0 p.A) : 0 ≤ (side p s).a 0 ∧ (side p s).b 0<0 := by
  have ho := h.on_row hs (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  have hY : (side p s).y 0=1 := by rw [side_y,sub_zero]
  rw [hY] at ho
  constructor
  · rw [drag h.range s zero_lt_one,sub_zero,mul_one,one_pow,div_one]
    have := Saddle.S_pos p zero_lt_one
    have ht := hs.2
    have hi := hs.1
    positivity
  rw [Response.Side.b,hY,div_one]
  linarith only [mul_neg_of_neg_of_pos ho (sq_pos_of_ne_zero ((side p s).weight_ne 1))]

theorem face (hs : s ∈ Icc 0 p.A) : Face (graph (side p s)).path 1 := by
  have hr : (side p s).e*(shift p s).back.R (side p s).m<0 := by
    have hh := h.on_row hs (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
    rwa [Response.Side.y,mul_zero,add_zero] at hh
  refine ⟨fun x hx => (h.sample hs hx rfl).motion.self_of_nhds,
    fun x hx => (h.active hs hx).pos_time,fun x hx => (h.forward hs hx).1,
    fun x hx => (h.forward hs hx).2,short_side zero_lt_one hr (fun _ hx => h.active hs hx),?_⟩
  intro t _
  obtain ⟨a,ha,he⟩ := long h.range h.rep h.bounds h.source hs t
  let k := h.active hs ha
  exact ⟨a,ha,(he a ⟨le_rfl,ha.2⟩ _ _ _ k.datum).trans_eq k.index.τ_eq⟩

end Valid

theorem shape (p : Params) (z : ℝ) : Slide.Shape (fun u => side p (p.A-u)) z := by
  refine ⟨analyticAt_const,by change AnalyticAt ℝ (fun _ : ℝ => -(p.A/(1+2*p.q))) z; exact analyticAt_const,analyticAt_const,?_,
    Eventually.of_forall (fun _ => rfl),Eventually.of_forall (fun _ => rfl)⟩
  intro k hk
  rcases pm hk with rfl|rfl
  all_goals simp only [forward_field,reverse_field]
  all_goals
    apply ContDiffAt.analyticAt
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [Flow.coefficients,shift,Perko.Chart.back,Perko.Chart.field,Field.reverse,
      Poly.negative] <;> fun_prop

theorem Valid.panel (h : Valid p b) : Panel (panelPath p) (Icc 0 p.A) 1 where
  ok _ hz := h.face (reversed hz)
  duration z hz _ hx := germ_of_analytic ((shape p z).coordinates (h.active (reversed hz) hx)).1
  ratio z hz _ hx := germ_of_analytic ((shape p z).coordinates (h.active (reversed hz) hx)).2

end
end FourCycles.Source.Shift
