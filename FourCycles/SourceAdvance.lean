module

public import FourCycles.ShiftMatch

@[expose] public section

/-!
# Moving the four-match comparison to the affine endpoint (§7.2)

Ordinary contacts are strict throughout the open slide. At
the terminal parameter the interior slope is strictly higher
near the section, where its force is negative.
-/
namespace FourCycles.Source.Shift
open Set Filter Slide Saddle Cubic.Ordinary
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {a w t : ℝ} {m : Plane}

def Valid.inner (h : Valid p b) (v : Active (Measure.upper p) a) :=
  v.sample (Measure.outer v.datum h.range h.not_one) rfl

theorem Valid.interior (h : Valid p b) (v : Active (Measure.upper p) a) (q : Right.Interval p) :
    Interior (h.inner v).wave.toWave p.γ q.low q.turn :=
  Source.interior h.range h.bounds h.rep h.source q rfl rfl

theorem Valid.strict (h : Valid p b) (v : Active (Measure.upper p) a) (q : Right.Interval p)
    {x : ℝ} (hx : x ∈ Ioo 0 q.low) : p.γ < (h.inner v).wave.S x := by
  change p.γ < Saddle.slope p (right p x)
  rw [←(right_reading h.range h.rep hx.1).deriv]
  exact q.strict x hx

theorem Valid.near_end (h : Valid p b) (v : Active (Measure.upper p) a) (q : Right.Interval p)
    (hm : m ∈ p.field.good) (ha : p.A < m.2) :
    excess (h.inner v).wave p.γ ∧ regularEnd (h.inner v).wave p.γ := by
  let j := (h.inner v).wave
  let r := (graph (Measure.upper p)).duration a
  obtain ⟨hB,hl,_,_,hneg,_⟩ := mark_profile h.range h.rep q hm ha
  have hr : 0 < r := v.pos_time
  have hrow : ∀ᶠ x in 𝓝[<] r, x ∈ Ioo 0 r := Ioo_mem_nhdsLT hr
  have hle : 𝓝[<] r ≤ 𝓝[Icc 0 r] r :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr <| hrow.mono fun _ hx => Ioo_subset_Icc_self hx)
  have hc : Tendsto j.U (𝓝[<] r) (𝓝 0) := by
    have hu := (j.Uc r ⟨hr.le,le_rfl⟩).mono_left hle
    rwa [j.zero] at hu
  have hh : ∀ᶠ x in 𝓝[<] r, p.γ < j.input x ∧ j.W (j.U x) ≤ 0 := by
    filter_upwards [hrow,hc.eventually (eventually_lt_nhds hB)] with x hx hu
    have hi := (j.toWave.Umem hx).1
    rw [j.value x hx]
    exact ⟨h.strict v q ⟨hi,hu.trans hl⟩,(hneg _ ⟨hi,hu⟩).le⟩
  refine ⟨?_,.inl (hh.mono fun _ h => h.2)⟩
  intro t ht
  obtain ⟨x,hx,hp,_⟩ := ((show ∀ᶠ x in 𝓝[<] r, x ∈ Ioo t r from Ioo_mem_nhdsLT ht.2).and hh).exists
  exact ⟨x,hx,hp⟩

theorem Valid.order (h : Valid p b) (q : Right.Interval p) (hm : m ∈ p.field.good)
    (ha : p.A < m.2) (u : Matches (Measure.upper p) (Measure.lower p) w p.A) :
    curvatureOrder (graph (Measure.upper p)).path (panelPath p) 1 0 p.A u.L u.R := by
  intro s hs x hx y hy ht hz hu
  let v := u.active x hx
  let i := h.inner v
  have hi := h.interior v q
  rcases hs.2.lt_or_eq with he|he
  · let j := h.sample (reversed hs) hy ht.symm
    exact i.compare j (h.exterior (reversed hs) (sub_pos.mpr he) hy ht.symm) hi hz hu
  subst s
  let c := target (panelPath p p.A) 1
  let t := (graph (Measure.upper p)).duration x
  have heq : select (panelPath p p.A) 1 t=y := by
    change select (panelPath p p.A) 1 ((graph (Measure.upper p)).path.t x)=_
    rw [←ht,(h.panel.ok _ hs).left hy]
  have hez : (graph (Measure.upper p)).path.z x=c.z t := by
    change _=(panelPath p p.A).z (select _ _ t)
    rwa [heq]
  have heu : (graph (Measure.upper p)).path.u x=c.u t := by
    change _=(panelPath p p.A).u (select _ _ t)
    rwa [heq]
  obtain ⟨hv,hv'⟩ := h.near_end v q hm ha
  have hj := h.clock.matched i le_rfl hi hv hv' hez heu
  change _ < (panelPath p p.A).g (select _ _ t) at hj
  rwa [heq] at hj

theorem Valid.terminal_pattern (h : Valid p b) (q : Right.Interval p)
    (hm : m ∈ p.field.good) (ha : p.A < m.2)
    (u : Matches (Measure.upper p) (Measure.lower p) w p.A) :
    Slide.pattern (gap (graph (Measure.upper p)).path (target (panelPath p p.A) 1)) u.L u.R := by
  have hi := interior_of_sample (fun x hx => ⟨h.inner (u.active x hx)⟩)
  exact h.panel.persist hi h.range.1.le (fun _ hs _ ht => h.opening hs ht)
    (h.order q hm ha u) (h.pattern u)

theorem startup (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    (hα : p.α < 0) (hm : 0 < m.2) (hn : 4 ≤ (p.field.hyperbolicNest m).encard) :
    m ∈ p.field.good ∧ p.A < m.2 ∧ ∃ b, Valid p b ∧ Nonempty (Right.Interval p) := by
  have hv := Perko.Chart.strong_mark hn
  have hg := (disk_marks p.field).subset_good hv
  have htr : 0 < p.field.trace m := by
    rcases Params.sign_of_upper_mark hp hm hv with h|h|h
    · exact (hα.not_gt h.2).elim
    · exact (hα.ne h.2).elim
    exact h.1
  have hA : p.A < m.2 := by
    rw [Params.mark_trace hp hm hg.1,Params.h,div_pos_iff_of_pos_right hm] at htr
    exact sub_pos.mp (pos_of_mul_pos_left htr (by linarith only [hm]))
  refine ⟨hg,hA,?_⟩
  have hr := regular_nest hp hm
  have hn' : ¬(p.field.nest m).Subsingleton := by
    intro h
    have hh := hn.trans ((p.field.hyperbolic_count m).trans (encard_le_one_iff_subsingleton.mpr h))
    norm_num at hh
  obtain ⟨z,h,_,_⟩ := One.remaining hp hc hr hn'
  have hd : 0 < z.d := by
    have hs := mul_neg_of_pos_of_neg (show 0 < 1+p.A by linarith only [hp.1]) hα
    rw [h.shift_eq] at hs
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos hp.1 z.S_pos).le) (neg_nonpos.mpr z.u_pos.le)
  have he := valid_of_nest hp hc h hd hr hn'
  exact ⟨z,he,Right.necessary hp hc he.bounds h hd hr hn'⟩

end
end FourCycles.Source.Shift
