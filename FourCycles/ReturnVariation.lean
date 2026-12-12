module

public import FourCycles.TourVariation
public import FourCycles.Restoration

@[expose] public section

/-!
# Variations of a moving return section

The inputs are a smooth family of paths solving the differential equation
of the paper, a section and a return time. The two parameter derivatives
and the multiplier are obtained by differentiating this nonlinear system.
The base point may have moved in the horizontal coefficient.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory Restoration
open scoped Topology

noncomputable section

abbrev Input := ℝ × Plane

def radial : Input := (1,0)
def drift : Input := (0,0,1)
def change : Input := (0,1,0)
def point (x b : ℝ) : Input := (x,0,b)
def shift (p : Params) (b : ℝ) : Params := {p with j := p.j + b}
def offset (p : Params) (b : ℝ) : ℝ := 2*b / (1+p.A)
def adjusted (p : Params) (b : ℝ) : Input := change - offset p b • drift

@[simp] lemma point_zero (x : ℝ) : point x 0 = (x,0) := rfl
@[simp] lemma shift_zero (p : Params) : shift p 0 = p := by simp [shift]

theorem vary_shift (p : Params) (b : ℝ) : p.vary (0,b) = shift p b := by
  simp [Params.vary,shift]

theorem corrected (p : Params) (b : ℝ) (z : Plane) :
    restored p z = restored (shift p b) z + offset p b • ((1,0) : Plane) := by
  ext <;> simp [restored,shift,offset,Params.direction,Params.k,Params.t,div_eq_mul_inv]
  ring

/-- Local nonlinear data common to all fixed points on a section. -/
structure Maps where
  z : ℝ × Input → Plane
  time : Input → ℝ
  sec : Input → Plane

namespace Maps

def run (m : Maps) (u : Input) (t : ℝ) := m.z (t,u)
def column (m : Maps) (u v : Input) (t : ℝ) := fderiv ℝ m.z (t,u) (0,v)
def tangent (m : Maps) (u : Input) := fderiv ℝ m.sec u radial
def normal (m : Maps) (p : Params) (u : Input) :=
  -wedge ((p.vary u.2).field.eval (m.sec u)) (m.tangent u)
def weight (m : Maps) (p : Params) (u : Input) (t : ℝ) :=
  Real.exp (-(∫ s in 0..t, (p.vary u.2).field.trace (m.run u s)))

end Maps

/-- Regular positively oriented chart of a return through the upper half-plane. -/
structure Regular (m : Maps) (p : Params) (D : Family) (u : Input) : Prop where
  period_pos : 0 < m.time u
  chart : ContDiffAt ℝ 2 m.sec u
  dtime : ContDiffAt ℝ 1 m.time u
  ddisp : ContDiffAt ℝ 2 D u
  start : ∀ᶠ y in 𝓝 u, m.z (0,y) = m.sec y
  returns : ∀ᶠ y in 𝓝 u, m.z (m.time y,y) = m.sec (y + D y • radial)
  orientation : 0 < m.normal p u
  upper : ∀ t ∈ Icc 0 (m.time u), 0 < (m.run u t).2
  smooth : ∀ t ∈ Icc 0 (m.time u), ContDiffAt ℝ 2 m.z (t,u)
  ode : ∀ t ∈ Icc 0 (m.time u), ∀ᶠ w in 𝓝 (t,u),
    HasDerivAt (fun s => m.z (s,w.2)) ((p.vary w.2.2).field.eval (m.z w)) w.1

namespace Regular

variable {m : Maps} {p : Params} {D : Family} {u : Input} (h : Regular m p D u)

private def line (u : Input) (v : Input) (t : ℝ) : Input := u + t • v

private lemma lineD (v : Input) : HasDerivAt (line u v) v 0 := by
  simpa only [id_eq,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u

@[simp] private lemma line_zero (v : Input) : line u v 0 = u := by simp [line]

private lemma line_lim (v : Input) : Tendsto (line u v) (𝓝 0) (𝓝 u) := by
  simpa using (lineD (u := u) v).continuousAt.tendsto

variable {t : ℝ}

include h in
theorem solution (ht : t ∈ Icc 0 (m.time u)) : HasDerivAt (m.run u) ((p.vary u.2).field.eval ((m.run u) t)) t := by
  exact (h.ode t ht).self_of_nhds

private lemma mixed {w : ℝ × Input} {ψ : ℝ → ℝ × Input} {c : ℝ} {u v : ℝ × Input}
    (hs : ContDiffAt ℝ 2 m.z w) (dψ : HasDerivAt ψ u c) (e : ψ c = w) :
    HasDerivAt (fun t => fderiv ℝ m.z (ψ t) v) (fderiv ℝ (fderiv ℝ m.z) w u v) c := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ m.z) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq c dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const c v)

include h in
private lemma time_partial (ht : t ∈ Icc 0 (m.time u)) :
    ∀ᶠ w in 𝓝 (t,u), fderiv ℝ m.z w (1,0) = (p.vary w.2.2).field.eval (m.z w) := by
  filter_upwards [(h.smooth t ht).eventually (by simp),h.ode t ht] with w hw he
  have hv := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
  exact hv.unique he

include h in
private lemma line_arc (ht : t ∈ Icc 0 (m.time u)) (v : Input) :
    HasDerivAt (fun s => m.z (t,line u v s)) (m.column u v t) 0 :=
  ((h.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).prodMk (lineD v)) (by simp)

private def vector (p : Params) (v : Input) (z : Plane) :=
  v.2.1 • restored p z + v.2.2 • ((1,0) : Plane)

private lemma increment (v : Input) (s : ℝ) (z : Plane) :
    (p.vary (line u v s).2).field.eval z = (p.vary u.2).field.eval z + s • vector p v z := by
  rw [vary_eval p (line u v s).2.1 (line u v s).2.2,vary_eval p u.2.1 u.2.2]
  ext <;> simp [line,vector] <;> ring

include h in
private lemma columnD (ht : t ∈ Icc 0 (m.time u)) (v : Input) :
    HasDerivAt (m.column u v) (Retention.jac (p.vary u.2).field (m.run u t) (m.column u v t) +
      vector p v (m.run u t)) t := by
  let S := fderiv ℝ (fderiv ℝ m.z) (t,u)
  have hc := h.smooth t ht
  have hs : IsSymmSndFDerivAt ℝ m.z (t,u) := hc.isSymmSndFDerivAt (by simp)
  have hm : HasDerivAt (m.column u v) (S (1,0) (0,v)) t :=
    mixed hc ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)) rfl
  have hp := (hasDerivAt_const (0:ℝ) t).prodMk (lineD (u := u) v)
  have hn := mixed (v := (1,0)) hc hp (by simp)
  have hd := h.line_arc ht v
  have dy : DifferentiableAt ℝ (vector p v) (m.z (t,line u v 0)) := by
    unfold vector restored
    fun_prop
  have eq : ∀ᶠ s in 𝓝 (0:ℝ), fderiv ℝ m.z (t,line u v s) (1,0) =
      (p.vary u.2).field.eval (m.z (t,line u v s)) + s • vector p v (m.z (t,line u v s)) := by
    have lim : Tendsto (fun s => (t,line u v s)) (𝓝 0) (𝓝 (t,u)) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [lim.eventually (h.time_partial ht)] with s he
    exact he.trans (increment v s _)
  have hy := dy.hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (Retention.field_rate (p.vary u.2).field hd).add ((hasDerivAt_id 0).smul hy)
  have he := hn.unique (hh.congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,id_eq,zero_smul,one_smul,zero_add,line_zero] at he
  rw [show S (1,0) (0,v) = S (0,v) (1,0) from hs _ _] at hm
  exact he ▸ hm

include h

private lemma mem_start : (0:ℝ) ∈ Icc 0 (m.time u) := ⟨le_rfl,h.period_pos.le⟩
private lemma mem_end : m.time u ∈ Icc 0 (m.time u) := ⟨h.period_pos.le,le_rfl⟩

theorem closed (hz : D u = 0) : m.run u (m.time u) = m.run u 0 := by
  have he := h.returns.self_of_nhds
  rw [hz,zero_smul,add_zero] at he
  exact he.trans h.start.self_of_nhds.symm

theorem initial (v : Input) :
    m.column u v 0 = fderiv ℝ m.sec u v := by
  have hs := (h.chart.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hs.comp_hasDerivAt_of_eq 0 (lineD (u := u) v) (by simp)
  exact (h.line_arc h.mem_start v).unique
    (hd.congr_of_eventuallyEq ((line_lim v).eventually h.start))

theorem terminal (hz : D u = 0) (v : Input) :
    m.column u v (m.time u) = m.column u v 0 + (fderiv ℝ D u v) • m.tangent u +
      (-(fderiv ℝ m.time u v)) • (p.vary u.2).field.eval (m.run u 0) := by
  have dp := lineD (u := u) v
  have dd := (h.ddisp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by simp)
  have dt := (h.dtime.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by simp)
  have ds := (h.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (dp.add (dd.smul_const radial)) (by simp [hz])
  have dz := ((h.smooth _ h.mem_end).differentiableAt (by norm_num)).hasFDerivAt
  have dr := dz.comp_hasDerivAt_of_eq 0 (dt.prodMk dp) (by simp)
  have he := dr.unique (ds.congr_of_eventuallyEq ((line_lim v).eventually h.returns))
  have h₁ : fderiv ℝ m.z (m.time u,u) (1,0) = (p.vary u.2).field.eval (m.run u 0) := by
    have hf := (h.time_partial h.mem_end).self_of_nhds
    exact hf.trans (congrArg _ (h.closed hz))
  have ev (w : ℝ) : (w,v) = (0,v) + w • ((1,0) : ℝ × Input) := by simp
  rw [ev,map_add,map_smul,h₁,map_add,map_smul] at he
  rwa [h.initial,neg_smul,←sub_eq_add_neg,eq_sub_iff_add_eq]

private lemma flux_cont (ht : t ∈ Icc 0 (m.time u)) :
    ∀ᶠ s in 𝓝 t, ContinuousAt (fun a => (p.vary u.2).field.trace (m.run u a)) s := by
  have hf : Continuous (p.vary u.2).field.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hv : ContinuousAt (fun a => (a,u)) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hv.eventually ((h.smooth t ht).eventually (by simp))] with s hs
  have hh : ContinuousAt (fun a => (a,u)) s := continuousAt_id.prodMk continuousAt_const
  exact hf.continuousAt.comp (hs.continuousAt.comp_of_eq hh rfl)

theorem weightD (ht : t ∈ Icc 0 (m.time u)) :
    HasDerivAt (m.weight p u) (-(p.vary u.2).field.trace (m.run u t) * m.weight p u t) t := by
  have hc := h.flux_cont ht
  obtain ⟨l,r,ht',hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  have hn := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht'
  have hb : ContinuousOn (fun a => (p.vary u.2).field.trace (m.run u a)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun _ hs => (h.flux_cont ⟨hs.1,hs.2.trans ht.2⟩).self_of_nhds.continuousWithinAt
  have ha := (intervalIntegral.integral_hasDerivAt_right hb.intervalIntegrable hn hc.self_of_nhds).neg.exp
  rw [mul_comm]
  exact ha

omit h in
lemma weight_zero : m.weight p u 0 = 1 := by simp [Maps.weight]

theorem homogeneous (s : ℝ) (hs : s ∈ Icc 0 (m.time u)) :
    m.weight p u s * wedge ((p.vary u.2).field.eval (m.run u s)) (m.column u radial s) =
      -m.normal p u := by
  let F := (p.vary u.2).field
  let A := fun t => m.weight p u t * wedge (F.eval (m.run u t)) (m.column u radial t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 (m.time u)) : HasDerivAt A 0 t := by
    have dc := h.columnD ht radial
    rw [show vector p radial (m.run u t) = 0 by simp [vector,radial]] at dc
    have hh := (h.weightD ht).mul (Retention.variation_rate F (h.solution ht) dc)
    convert! hh using 1
    simp [F,wedge]
    ring
  have he : A s = A 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun t ht => hd t (by
        rw [uIcc_of_le hs.1] at ht
        exact ⟨ht.1,ht.2.trans hs.2⟩)) intervalIntegrable_const
    simpa only [intervalIntegral.integral_zero,sub_eq_zero] using hi.symm
  have e : m.run u 0 = m.sec u := h.start.self_of_nhds
  exact he.trans (by simp [A,F,weight_zero,h.initial,e,Maps.normal,Maps.tangent])

theorem multiplier (hz : D u = 0) :
    m.weight p u (m.time u) * (1 + fderiv ℝ D u radial) = 1 := by
  let F := (p.vary u.2).field
  let A := fun t => m.weight p u t * wedge (F.eval (m.run u t)) (m.column u radial t)
  have he : A (m.time u) = -m.normal p u := h.homogeneous _ h.mem_end
  have hs : m.run u 0 = m.sec u := h.start.self_of_nhds
  have ek : A (m.time u) = (m.weight p u (m.time u) * (1 + fderiv ℝ D u radial)) *
      (-m.normal p u) := by
    simp [A,F,h.closed hz,h.terminal hz,h.initial,hs,Maps.normal,Maps.tangent,wedge]
    ring
  rw [ek] at he
  exact mul_right_cancel₀ (neg_ne_zero.mpr h.orientation.ne') (by simpa using he)

omit h

variable {x b : ℝ} (w : Regular m p D (point x b)) (hz : D (point x b) = 0)

def path : Trajectory (shift p b) where
  T := m.time (point x b)
  z := m.run (point x b)
  w := m.weight p (point x b)
  pos := w.period_pos
  closed := w.closed hz
  solution := fun t ht => by rw [←vary_shift]; exact w.solution ht
  upper := w.upper
  start := weight_zero
  weight := fun t ht => by rw [←vary_shift]; exact w.weightD ht
  positive := fun _ _ => Real.exp_pos _

def columns : Columns (shift p b)
    (fderiv ℝ D (point x b) (adjusted p b)) (fderiv ℝ D (point x b) drift) where
  path := w.path hz
  sec := m.tangent (point x b)
  orientation := by
    change wedge ((shift p b).field.eval (m.z (0,point x b))) _ < 0
    rw [w.start.self_of_nhds,←vary_shift]
    exact neg_pos.mp w.orientation
  first := {
    ξ := m.column (point x b) (adjusted p b)
    dt := -fderiv ℝ m.time (point x b) (adjusted p b)
    ode := fun t ht => by
      have he := w.columnD ht (adjusted p b)
      have ev (z : Plane) : vector p (adjusted p b) z = restored (shift p b) z := by
        ext <;> simp [vector,adjusted,change,drift,corrected p b z]
      simpa only [ev,path,point,vary_shift,one_smul,zero_smul,add_zero] using he
    terminal := by simpa only [path,point,vary_shift] using w.terminal hz (adjusted p b)
  }
  second := {
    ξ := m.column (point x b) drift
    dt := -fderiv ℝ m.time (point x b) drift
    ode := fun t ht => by
      have he := w.columnD ht drift
      simpa only [vector,drift,path,point,vary_shift,zero_smul] using he
    terminal := by simpa only [path,point,vary_shift] using w.terminal hz drift
  }

include h

theorem eventually : ∀ᶠ v in 𝓝 u, Regular m p D v := by
  have sc := h.chart.continuousAt
  have st : ContinuousAt m.tangent u :=
    ((h.chart.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hc : ContinuousAt (m.normal p) u := by
    unfold Maps.normal wedge
    simp only [Params.field_eval,Params.vary]
    fun_prop
  let P := fun (v : Input) (t : ℝ) => 0 < (m.run v t).2 ∧ ContDiffAt ℝ 2 m.z (t,v) ∧
    ∀ᶠ w in 𝓝 (t,v), HasDerivAt (fun s => m.z (s,w.2)) ((p.vary w.2.2).field.eval (m.z w)) w.1
  have hv : ∀ᶠ v in 𝓝 u, ∀ t ∈ Icc (0:ℝ) 1, P v (t * m.time v) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hf : ContinuousAt (fun w : Input × ℝ => (w.2 * m.time w.1,w.1)) (u,t) :=
      (continuousAt_snd.mul (h.dtime.continuousAt.comp_of_eq continuousAt_fst rfl)).prodMk
        continuousAt_fst
    have hy : t * m.time u ∈ Icc 0 (m.time u) :=
      ⟨mul_nonneg ht.1 h.period_pos.le,by simpa using mul_le_mul_of_nonneg_right ht.2 h.period_pos.le⟩
    have hu := (h.smooth _ hy).continuousAt.snd.eventually (lt_mem_nhds (h.upper _ hy))
    exact hf.eventually (hu.and (((h.smooth _ hy).eventually (by simp)).and
      (eventually_eventually_nhds.mpr (h.ode _ hy))))
  filter_upwards [h.dtime.continuousAt.eventually (lt_mem_nhds h.period_pos),
    h.chart.eventually (by simp),h.dtime.eventually (by simp),h.ddisp.eventually (by simp),
    eventually_eventually_nhds.mpr h.start,eventually_eventually_nhds.mpr h.returns,
    hc.eventually (lt_mem_nhds h.orientation),hv] with v ht h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hh (t : ℝ) (hz : t ∈ Icc 0 (m.time v)) : P v t := by
    convert! h₇ (t / m.time v) ⟨div_nonneg hz.1 ht.le,(div_le_one ht).mpr hz.2⟩ using 1
    exact (div_mul_cancel₀ t ht.ne').symm
  exact ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,fun t hx => (hh t hx).1,fun t hx => (hh t hx).2.1,
    fun t hx => (hh t hx).2.2⟩

end Regular

def Maps.S (m : Maps) (p : Params) (u : Input) : ℝ :=
  (∫ t in 0..m.time u, m.weight p u t * (m.run u t).2 * (1+(m.run u t).2)) /
    (∫ t in 0..m.time u, m.weight p u t * ((p.vary u.2).field.eval (m.run u t)).2)

variable {m : Maps} {p : Params} {D : Family} {x b : ℝ}

theorem Regular.path_S (h : Regular m p D (point x b)) (hz : D (point x b) = 0) :
    (h.path hz).S = m.S p (point x b) := by
  unfold Maps.S
  rw [show p.vary (point x b).2 = shift p b from vary_shift p b]
  rfl

theorem radial_eq (h : DifferentiableAt ℝ D (x,0)) :
    fderiv ℝ D (x,0) radial = deriv (slice D 0) x :=
  (h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0))).deriv.symm

/-- The horizontal derivative is positive at every neutral return. The ratio
is an affine function of the weighted physical moment. -/
theorem Regular.neutral (h : Regular m p D (x,0)) (hp : p.admissible)
    (hz : slice D 0 x = 0) (hd : deriv (slice D 0) x = 0) :
    0 < Db D x ∧ ratio D x = b₀ p + κ p * m.S p (x,0) := by
  have hm := h.multiplier hz
  rw [radial_eq (h.ddisp.differentiableAt (by norm_num)),hd,add_zero,mul_one] at hm
  have hh : Regular m p D (point x 0) := h
  have he := (hh.columns hz).values (by simpa using hp) hm
  change _ ∧ _ = _ + _ * (hh.path hz).S at he
  rw [hh.path_S hz] at he
  simpa only [point_zero,shift_zero,adjusted,offset,mul_zero,zero_div,zero_smul,sub_zero,
    Da,Db,ratio,change,drift] using he

namespace Maps

def first (m : Maps) (p : Params) (u : Input) :=
  (wedge ((p.vary u.2).field.eval (m.sec u)) (fderiv ℝ m.sec u (adjusted p u.2.2)) +
    dilated (shift p u.2.2) (m.sec u)) / m.normal p u

def second (m : Maps) (p : Params) (u : Input) :=
  wedge ((p.vary u.2).field.eval (m.sec u)) (fderiv ℝ m.sec u drift) / m.normal p u

def coeffA (m : Maps) (p : Params) (D : Family) (u : Input) :=
  fderiv ℝ D u (adjusted p u.2.2) + fderiv ℝ D u radial * m.first p u

def coeffB (m : Maps) (p : Params) (D : Family) (u : Input) :=
  fderiv ℝ D u drift + fderiv ℝ D u radial * m.second p u

end Maps

namespace Regular

variable (h : Regular m p D (point x b)) (hz : D (point x b) = 0)

private lemma endpoint_A : (h.columns hz).first.endpoint =
    m.normal p (point x b) * m.first p (point x b) := by
  unfold Maps.first
  rw [mul_div_cancel₀ _ h.orientation.ne']
  have he : m.run (point x b) 0 = m.sec (point x b) := h.start.self_of_nhds
  simp only [Column.endpoint,columns,path,h.initial,he,one_mul]
  simp only [point,vary_shift]

private lemma endpoint_B : (h.columns hz).second.endpoint =
    m.normal p (point x b) * m.second p (point x b) := by
  unfold Maps.second
  rw [mul_div_cancel₀ _ h.orientation.ne']
  have he : m.run (point x b) 0 = m.sec (point x b) := h.start.self_of_nhds
  simp only [Column.endpoint,columns,path,h.initial,he,zero_mul,add_zero]
  simp only [point,vary_shift]

include h hz in
/-- At a periodic return the moment can be computed from first derivatives
alone. Both endpoint corrections carry a radial-displacement factor. -/
theorem moment (hp : (shift p b).admissible) (hb : m.coeffB p D (point x b) ≠ 0) :
    m.S p (point x b) =
      (m.coeffA p D (point x b) / m.coeffB p D (point x b) - b₀ (shift p b)) / κ (shift p b) := by
  let u := point x b
  let c := h.columns hz
  let w := m.weight p u (m.time u)
  let n := m.normal p u
  let r := fderiv ℝ D u radial
  have hi : c.normal = n := by
    unfold Columns.normal n Maps.normal
    change -wedge ((shift p b).field.eval (m.z (0,point x b))) (m.tangent u) = _
    rw [h.start.self_of_nhds,←vary_shift]
    rfl
  have hm : w*(1+r) = 1 := h.multiplier hz
  have e₁ : c.first.endpoint = n * m.first p u := h.endpoint_A hz
  have e₂ : c.second.endpoint = n * m.second p u := h.endpoint_B hz
  have ha := c.first.integrated hp
  have hd := c.second.integrated hp
  simp only [one_mul,zero_mul,add_zero,zero_add,e₁,e₂] at ha hd
  change w*c.normal*fderiv ℝ D u (adjusted p b) =
    b₀ (shift p b)*c.path.horizontal + κ (shift p b)*c.path.numerator + (w-1)*(n*m.first p u) at ha
  change w*c.normal*fderiv ℝ D u drift = c.path.horizontal + (w-1)*(n*m.second p u) at hd
  rw [hi] at ha hd
  have hA : w*n*m.coeffA p D u = b₀ (shift p b)*c.path.horizontal + κ (shift p b)*c.path.numerator := by
    change w*n*(fderiv ℝ D u (adjusted p b) + r*m.first p u) = _
    linear_combination ha + (n*m.first p u)*hm
  have hB : w*n*m.coeffB p D u = c.path.horizontal := by
    change w*n*(fderiv ℝ D u drift + r*m.second p u) = _
    linear_combination hd + (n*m.second p u)*hm
  have hw : 0 < w := Real.exp_pos _
  have hn : 0 < n := h.orientation
  have hk : 0 < κ (shift p b) := coefficient_pos hp
  have hh : c.path.horizontal ≠ 0 := hB ▸ mul_ne_zero (mul_pos hw hn).ne' hb
  rw [←h.path_S hz]
  change c.path.S = (m.coeffA p D u / m.coeffB p D u - _) / _
  rw [←mul_div_mul_left (m.coeffA p D u) (m.coeffB p D u) (mul_pos hw hn).ne',hA,hB,Trajectory.S]
  field_simp
  ring

end Regular

/-- A stationary periodic branch through an unperturbed neutral return. -/
structure Branch (D : Family) (x : ℝ) (β : ℝ → ℝ) : Prop where
  start : β x = 0
  deriv : HasDerivAt β 0 x
  roots : ∀ᶠ y in 𝓝 x, D (point y (β y)) = 0

theorem Branch.velocity {β : ℝ → ℝ} (v : Branch D x β) :
    HasDerivAt (fun y => point y (β y)) radial x :=
  (hasDerivAt_id x).prodMk ((hasDerivAt_const x (0:ℝ)).prodMk v.deriv)

theorem Regular.branch (h : Regular m p D (x,0)) (hp : p.admissible)
    (hz : slice D 0 x = 0) (hd : deriv (slice D 0) x = 0) :
    ∃ β : ℝ → ℝ, Branch D x β := by
  let f : Plane → ℝ := fun u => D (point u.1 u.2)
  have hs : ContDiffAt ℝ 1 f (x,0) := by
    have hc : ContDiffAt ℝ 1 (fun u : Plane => point u.1 u.2) (x,0) := by unfold point; fun_prop
    exact (h.ddisp.of_le (by norm_num)).comp (x,0) hc
  have hh := (h.ddisp.differentiableAt (by norm_num)).hasFDerivAt
  have he : fderiv ℝ f (x,0) (0,1) = Db D x := by
    have hv := (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id (0:ℝ))
    have hu := (hasDerivAt_const (0:ℝ) x).prodMk
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))
    exact ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hv).unique
      (hh.comp_hasDerivAt 0 hu)
  have hn := (h.neutral hp hz hd).1.ne'
  obtain ⟨β,h₀,hc,heq,_⟩ := graph hs (he.symm ▸ hn)
  have ev : ∀ᶠ y in 𝓝 x, D (point y (β y)) = 0 :=
    heq.mono (fun _ hy => hy.trans hz)
  have ha := (hc.differentiableAt one_ne_zero).hasDerivAt
  have e := hh.comp_hasDerivAt_of_eq x
    ((hasDerivAt_id x).prodMk ((hasDerivAt_const x (0:ℝ)).prodMk ha)) (by simp [h₀]; rfl)
  have ef : fderiv ℝ D (x,0) (1,0,deriv β x) = 0 :=
    e.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ev)
  have ep : (1,0,deriv β x) = radial + deriv β x • drift := by simp [radial,drift]
  rw [ep,map_add,map_smul,radial_eq hh.differentiableAt,hd,zero_add,smul_eq_mul] at ef
  have hb : deriv β x = 0 := (mul_eq_zero.mp ef).resolve_right hn
  exact ⟨β,h₀,hb ▸ ha,ev⟩

namespace Regular
variable (h : Regular m p D (x,0))

include h

private lemma diff_end :
    DifferentiableAt ℝ (m.first p) (x,0) ∧ DifferentiableAt ℝ (m.second p) (x,0) := by
  have hs := h.chart.differentiableAt (by norm_num)
  have hf := (h.chart.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv : DifferentiableAt ℝ (fun u : Input => (p.vary u.2).field.eval (m.sec u)) (x,0) := by
    simp only [Params.field_eval,Params.vary]
    fun_prop
  have hd : DifferentiableAt ℝ (fun u : Input => dilated (shift p u.2.2) (m.sec u)) (x,0) := by
    simp only [dilated,Poly.eval,B,lam,Params.field_eval,Params.t,shift,wedge,div_eq_mul_inv]
    fun_prop
  have ha : DifferentiableAt ℝ (fun u : Input => adjusted p u.2.2) (x,0) := by
    unfold adjusted offset
    fun_prop
  have hw {f g : Input → Plane} (a : DifferentiableAt ℝ f (x,0)) (b : DifferentiableAt ℝ g (x,0)) :
      DifferentiableAt ℝ (fun u => wedge (f u) (g u)) (x,0) :=
    (a.fst.mul b.snd).sub (a.snd.mul b.fst)
  have ht : DifferentiableAt ℝ m.tangent (x,0) := hf.clm_apply (differentiableAt_const radial)
  have hn : DifferentiableAt ℝ (m.normal p) (x,0) := (hw hv ht).neg
  have hi := hn.inv h.orientation.ne'
  constructor
  · exact ((hw hv (hf.clm_apply ha)).add hd).mul hi
  · exact (hw hv (hf.clm_apply (differentiableAt_const drift))).mul hi

private lemma firstD (v : Input) :
    DifferentiableAt ℝ (fun u => fderiv ℝ D u v) (x,0) :=
  ((h.ddisp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)

omit h in
private lemma along {g : Input → ℝ} {β : ℝ → ℝ} (v : Branch D x β)
    (hd : DifferentiableAt ℝ g (x,0)) :
    HasDerivAt (fun y => g (point y (β y))) (deriv (fun y => g (y,0)) x) x := by
  have hr := hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0:Plane)))
  have ha : deriv (fun y => g (y,0)) x = fderiv ℝ g (x,0) radial := hr.deriv
  rw [ha]
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq x v.velocity (by simp [v.start])

theorem alongRadial {β : ℝ → ℝ} (v : Branch D x β)
    (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    HasDerivAt (fun y => fderiv ℝ D (point y (β y)) radial) 0 x := by
  have hr : (fun y => fderiv ℝ D (y,0) radial) =ᶠ[𝓝 x] deriv (slice D 0) := by
    have hc : ContinuousAt (fun y => (y,(0:Plane))) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually h.eventually] with y hw
    exact radial_eq (hw.ddisp.differentiableAt (by norm_num))
  have he : deriv (deriv (slice D 0)) x = 0 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h₂
  have hd := along v (h.firstD radial)
  rw [hr.deriv_eq,he] at hd
  exact hd

private lemma coeffs {β : ℝ → ℝ} (v : Branch D x β)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    HasDerivAt (fun y => m.coeffA p D (point y (β y))) (deriv (Da D) x) x ∧
    HasDerivAt (fun y => m.coeffB p D (point y (β y))) (deriv (Db D) x) x := by
  let u := fun y => point y (β y)
  have hx : u x = (x,0) := by simp [u,v.start]
  have hz : fderiv ℝ D (u x) radial = 0 := by
    rw [hx,radial_eq (h.ddisp.differentiableAt (by norm_num)),hd]
  have ha : HasDerivAt (fun y => fderiv ℝ D (u y) change) (deriv (Da D) x) x :=
    along v (h.firstD change)
  have hb : HasDerivAt (fun y => fderiv ℝ D (u y) drift) (deriv (Db D) x) x :=
    along v (h.firstD drift)
  have hr : HasDerivAt (fun y => fderiv ℝ D (u y) radial) 0 x := h.alongRadial v h₂
  have ht : HasDerivAt (fun y => offset p (β y)) 0 x := by
    simpa only [mul_zero,zero_div] using! (v.deriv.const_mul 2).div_const (1+p.A)
  have et : offset p (β x) = 0 := by simp [offset,v.start]
  have he := h.diff_end
  constructor
  · have hh := (ha.sub (ht.mul hb)).add (hr.mul (along v he.1))
    simp only [et,hz,zero_mul,add_zero,sub_zero] at hh
    simpa only [Maps.coeffA,adjusted,map_sub,map_smul,smul_eq_mul,u,point,Pi.add_def,
      Pi.sub_def,Pi.mul_def] using hh
  · have hh := hb.add (hr.mul (along v he.2))
    simpa only [hz,zero_mul,add_zero] using! hh

/-- The ratio slope on the unperturbed section is exactly the first
variation of the moment along a periodic branch times the positive
coefficient κ. No differentiation of moving-endpoint integrals is needed. -/
theorem slope {β : ℝ → ℝ} (v : Branch D x β) (hp : p.admissible)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    HasDerivAt (fun y => m.S p (point y (β y))) (deriv (ratio D) x / κ p) x := by
  let u := fun y => point y (β y)
  have hx : u x = (x,0) := by simp [u,v.start]
  have hz : slice D 0 x = 0 := by simpa [v.start] using v.roots.self_of_nhds
  have hn := (h.neutral hp hz hd).1.ne'
  have ha : m.coeffA p D (u x) = Da D x := by
    rw [hx,Maps.coeffA,radial_eq (h.ddisp.differentiableAt (by norm_num)),hd]
    simp [Da,adjusted,offset,change]
  have hb : m.coeffB p D (u x) = Db D x := by
    rw [hx,Maps.coeffB,radial_eq (h.ddisp.differentiableAt (by norm_num)),hd]
    simp [Db,drift]
  have hk : κ p ≠ 0 := (coefficient_pos hp).ne'
  have eq : shift p (β x) = p := by simp [v.start]
  have ht : DifferentiableAt ℝ (fun y => (y,(0:Plane))) x := by fun_prop
  have dA : DifferentiableAt ℝ (Da D) x := by
    have hh := (h.firstD change).comp x ht
    exact hh
  have dB : DifferentiableAt ℝ (Db D) x := by
    have hh := (h.firstD drift).comp x ht
    exact hh
  have dr : deriv (ratio D) x = (deriv (Da D) x * Db D x - Da D x * deriv (Db D) x) /
      (Db D x)^2 := (dA.hasDerivAt.div dB.hasDerivAt hn).deriv
  obtain ⟨d₁,d₂⟩ := h.coeffs v hd h₂
  have db : m.coeffB p D (u x) ≠ 0 := hb.symm ▸ hn
  have d : HasDerivAt (fun y => m.coeffA p D (u y) / m.coeffB p D (u y)) (deriv (ratio D) x) x := by
    rw [dr,←ha,←hb]
    exact d₁.div d₂ db
  have ds (k : Params → ℝ) (hc : DifferentiableAt ℝ (fun b => k (shift p b)) (β x)) :
      HasDerivAt (fun y => k (shift p (β y))) 0 x := by
    simpa only [mul_zero] using! hc.hasDerivAt.comp x v.deriv
  have d₀ := ds b₀ (by simp only [b₀,lam,Params.t,shift]; fun_prop)
  have dk := ds κ (by simp only [κ,Params.R,Params.xNull,shift]; fun_prop)
  have dm := (d.sub d₀).div dk (by rw [eq]; exact hk)
  have he : (deriv (ratio D) x * κ p) / (κ p)^2 = deriv (ratio D) x / κ p := by field_simp
  simp only [eq,sub_zero,mul_zero,he] at dm
  apply dm.congr_of_eventuallyEq
  have lim : Tendsto u (𝓝 x) (𝓝 (x,0)) := hx ▸ v.velocity.continuousAt.tendsto
  have hv := (continuous_snd.tendsto (x,(0:Plane))).comp lim
  filter_upwards [lim.eventually h.eventually,v.roots,hv.eventually (p.vary_eventually hp),
    d₂.continuousAt.eventually_ne db] with y hy hr hg hc
  have hj : (shift p (β y)).admissible := by
    change (p.vary (0,β y)).admissible at hg
    rwa [vary_shift] at hg
  exact hy.moment hr hj hc

end Regular

/-- Remaining comparison in physical variables. Charts may be chosen
independently at distinct neutral returns. Slope is tested only along
the stationary periodic continuations of upward triple zeros. -/
structure Moments (D : Family) (p : Params) (L R : ℝ) : Prop where
  charts : ∀ x, Neutral (slice D 0) L R x → ∃ m : Maps, Regular m p D (x,0)
  order : ∀ x y, Neutral (slice D 0) L R x → Neutral (slice D 0) L R y → x < y →
    ∃ m n : Maps, Regular m p D (x,0) ∧ Regular n p D (y,0) ∧ n.S p (y,0) < m.S p (x,0)
  falling : ∀ x, Triple (slice D 0) L R x → 0 < iteratedDeriv 3 (slice D 0) x →
    ∃ (m : Maps) (β : ℝ → ℝ), Regular m p D (x,0) ∧ Branch D x β ∧
      deriv (fun y => m.S p (point y (β y))) x < 0

theorem Moments.splittingData {L R : ℝ} (v : Moments D p L R) (hp : p.admissible)
    (hc : ∀ r ∈ Icc L R, ContDiffAt ℝ 3 D (r, 0))
    (hl : slice D 0 L < 0) (hr : slice D 0 R ≠ 0)
    (hm : FourCountingMultiplicity (slice D 0) L R) : SplittingData D L R := by
  refine ⟨hc,hl,hr,hm,?_,?_,?_⟩
  · intro x hx
    obtain ⟨m,h⟩ := v.charts x hx
    exact (h.neutral hp hx.1.2 hx.2).1
  · intro x y hx hy hxy
    obtain ⟨m,n,h,k,hmn⟩ := v.order x y hx hy hxy
    rw [(h.neutral hp hx.1.2 hx.2).2,(k.neutral hp hy.1.2 hy.2).2]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hmn (coefficient_pos hp)) _
  · intro x hx h₃
    obtain ⟨m,β,h,k,hh⟩ := v.falling x hx h₃
    rw [(h.slope k hp hx.1.2 hx.2).deriv] at hh
    simpa using (div_lt_iff₀ (show 0 < κ p from coefficient_pos hp)).mp hh

end
end FourCycles.Variation
