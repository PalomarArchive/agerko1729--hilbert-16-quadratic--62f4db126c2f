module

public import FourCycles.ShiftAdvance
public import FourCycles.ShotMatches
public import FourCycles.AffineClock

@[expose] public section

/-!
# The physical matches and the starting section of the slide

Positive scaling of the exterior height leaves the duration
and the ratio of speeds unchanged. In particular the order
test on the two energy graphs is also a test against the
rescaled exterior at the original section.
-/
namespace FourCycles.Source.Shift
open Set Filter Slide Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {a w t : ℝ}

theorem Valid.not_one (h : Valid p b) : p.q ≠ -1 := by linarith only [h.rep.q,b.q_pos]

theorem Valid.small (h : Valid p b) : p.γ < 2/9 :=
  (gamma_small (h.rep.q ▸ b.q_pos) (sub_pos.mpr (h.rep.q ▸ b.q_lt))).2

theorem Valid.original (h : Valid p b) (ha : a ∈ Ioo 0 p.A) : Active (Measure.lower p) a := by
  have hv : ∀ x ∈ Icc 0 a, (Measure.lower p).e*(chart p).back.R ((Measure.lower p).y x)<0 := by
    intro x hx
    rw [Perko.Chart.back_force,chart_R]
    change (-1)*p.R (p.A+(-1)*x)<0
    rw [neg_one_mul]
    apply neg_neg_of_pos
    apply h.sign
    constructor <;> linarith only [hx.1,hx.2,ha.2]
  have hu : Returning (Measure.lower p) a :=
    ⟨ha.1,h.range.1,by change 0 < p.A+(-1)*a; linarith only [ha.2],hv _ ⟨ha.1.le,le_rfl⟩⟩
  exact TwoArcs.active_of_passage h.range rfl rfl hu (hu.passage hv)

theorem Valid.original_motion (h : Valid p b) (ha : a ∈ Ioo 0 p.A) :
    Motion (graph (Measure.lower p)).path a := by
  let v := h.original ha
  let f := Measure.inner v.datum h.range h.not_one (by rw [v.datum.height]; exact v.high)
  exact (v.sample f rfl).motion.self_of_nhds

theorem Valid.initial (h : Valid p b) (ha : a ∈ Ioo 0 p.A) :
    a/p.A ∈ Ioo 0 1 ∧
    (panelPath p 0).t (a/p.A)=(graph (Measure.lower p)).path.t a ∧
    (panelPath p 0).z (a/p.A)=(graph (Measure.lower p)).path.z a := by
  have hp := h.range.1
  let v := h.original ha
  refine ⟨⟨div_pos ha.1 hp,(div_lt_one hp).mpr ha.2⟩,?_⟩
  rw [panelPath,sub_zero]
  exact (from_original h.range).rates v.shots.some v.toReturning

theorem Valid.original_face (h : Valid p b) : Face (graph (Measure.lower p)).path p.A := by
  let e := (graph (Measure.lower p)).path
  let v := panelPath p 0
  have hp := h.range.1
  have k : Face v 1 := h.panel.ok _ ⟨le_rfl,hp.le⟩
  have rev (x : ℝ) (hx : x ∈ Ioo 0 1) : ∃ y ∈ Ioo 0 p.A, e.t y=v.t x := by
    have hy : x*p.A ∈ Ioo 0 p.A := ⟨mul_pos hx.1 hp,by nlinarith only [mul_lt_mul_of_pos_right hx.2 hp]⟩
    exact ⟨_,hy,(h.initial hy).2.1.symm.trans (by rw [mul_div_cancel_right₀ _ hp.ne'])⟩
  refine ⟨fun _ ha => h.original_motion ha,fun _ ha => (h.original ha).pos_time,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hu,_,_⟩ := h.initial ha
    have hd := ((k.motion _ hu).time.comp a ((hasDerivAt_id' a).div_const p.A))
    have hf : e.t =ᶠ[𝓝 a] fun x => v.t (x/p.A) :=
      (isOpen_Ioo.eventually_mem ha).mono (fun _ hx => (h.initial hx).2.1.symm)
    have he := (h.original_motion ha).time.unique (hd.congr_of_eventuallyEq hf)
    have hv := mul_pos (mul_pos (k.motion _ hu).pos (k.clock _ hu)) (one_div_pos.mpr hp)
    exact pos_of_mul_pos_right (he.symm ▸ hv) (h.original_motion ha).pos.le
  · intro a ha
    obtain ⟨hu,ht,hz⟩ := h.initial ha
    rw [←ht,←hz]
    exact k.advance _ hu
  · intro t ht
    obtain ⟨x,hx,he⟩ := k.short t ht
    obtain ⟨y,hy,hu⟩ := rev _ hx
    exact ⟨_,hy,hu.trans_lt he⟩
  intro t ht
  obtain ⟨x,hx,he⟩ := k.long t ht
  obtain ⟨y,hy,hu⟩ := rev _ hx
  exact ⟨_,hy,he.trans_eq hu.symm⟩

theorem Valid.start (h : Valid p b) (ht : 0 < t) :
    (target (panelPath p 0) 1).z t=(target (graph (Measure.lower p)).path p.A).z t := by
  let k := h.original_face
  obtain ⟨a,ha,rfl⟩ := k.onto ht
  obtain ⟨hu,he,hz⟩ := h.initial ha
  rw [k.equal ha,←he,(h.panel.ok _ ⟨le_rfl,h.range.1.le⟩).equal hu,hz]

theorem Valid.pattern (h : Valid p b) (u : Matches (Measure.upper p) (Measure.lower p) w p.A) :
    Slide.pattern (gap (graph (Measure.upper p)).path (target (panelPath p 0) 1)) u.L u.R := by
  obtain ⟨x,y,z,hx,hy,hz,hr,ha,hb,hc⟩ := u.pattern h.original_face (fun _ ht => h.original ht)
  have he (t : ℝ) (ht : t ∈ Icc u.L u.R) :
      gap (graph (Measure.upper p)).path (target (panelPath p 0) 1) t=
        gap (graph (Measure.upper p)).path (target (graph (Measure.lower p)).path p.A) t := by
    have hh : 0 < (graph (Measure.upper p)).path.t t := (u.active _ ht).pos_time
    unfold Slide.gap
    rw [h.start hh]
  exact ⟨x,y,z,hx,hy,hz,hr,(he x ⟨hx,(hy.trans hz).le.trans hr⟩).trans_le ha,
    hb.trans_eq (he y ⟨hx.trans hy.le,hz.le.trans hr⟩).symm,(he z ⟨hx.trans (hy.trans hz).le,hr⟩).trans_le hc⟩

theorem Valid.clock (h : Valid p b) : AffineClock (target (panelPath p p.A) 1) p.γ := by
  apply h.panel.affine ⟨h.range.1.le,le_rfl⟩
  rw [panelPath,sub_self]
  intro x hx t ht
  let j := h.sample (s := 0) ⟨le_rfl,h.range.1.le⟩ hx ht
  exact ⟨_,_,j,⟨h.small,h.affine hx ht⟩,j.readings⟩

end
end FourCycles.Source.Shift
