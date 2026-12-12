module

public import FourCycles.BelowData
public import FourCycles.ZoomChart
public import FourCycles.NestAnnulus
public import FourCycles.PuncturedDisk
public import FourCycles.ContinuedNest

@[expose] public section

/-!
# Three launch energies and the restoring slope at their mark (§6.3)

The horizontal ray identifies the loops. Their intersections at
the primary section distinguish the launch energies, regardless
of the return multiplicities.
-/
namespace FourCycles.DoubleParams.Below
open Set Return
noncomputable section
variable {p : DoubleParams} {m : Plane} {Γ : Orbit} {r : ℝ}

theorem mark_slope (hp : p.regular) (hg : m ∈ p.field.good) (hm : 0<m.2) (hK : m.2<1) :
    1/4 < p.slope m.2 := by
  let y := m.2
  have hA : 0 < p.A y := mul_pos_of_neg_of_neg (sub_neg.mpr hK) (sub_neg.mpr (hK.trans hp.1))
  have hy : y ≠ 0 := hm.ne'
  have hy' := (p.S_pos (show 0<y from hm)).ne'
  have hx : m.1= -p.chart.g/y := by
    have ht := congrArg Prod.snd hg.1
    dsimp [field,Perko.Chart.field,Field.eval,Poly.eval] at ht
    apply (eq_div_iff hy).mpr
    unfold y; linarith only [ht]
  have he : m=(-p.chart.g/y,y) := Prod.ext hx rfl
  have hz : p.R y=0 := by
    have h : p.chart.field.eval (-p.chart.g/y,y)=0 := he ▸ hg.1
    rw [Perko.Chart.field_nullcline _ hy] at h
    exact congrArg Prod.fst h
  have hd : p.field.det m= -y*deriv p.R y := by
    have hh := Slide.SaddleEnd.restoring (c := p.chart) (show 0<y from hm)
    change p.chart.field.det m = -y*deriv p.chart.R y
    rw [he,neg_mul,hh]
    dsimp [Field.det,Perko.Chart.field,Poly.dx,Poly.dy,Slide.SaddleEnd.D,Slide.SaddleEnd.E,Slide.SaddleEnd.X]
    ring
  have ht : p.field.trace m = -p.A y/y := by
    rw [←p.damping_eq hp hy,he]
    dsimp [field,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy,Perko.Chart.damping]
    ring
  have hr : DifferentiableAt ℝ p.R y := by
    unfold R Perko.Chart.R Poly.eval
    fun_prop (disch := assumption)
  have ha : DifferentiableAt ℝ p.A y := by unfold A; fun_prop
  have hv := (p.D_deriv hp (show 0<y from hm) hK.ne (hK.trans hp.1).ne).unique
    ((p.S_deriv (show 0<y from hm)).mul (hr.hasDerivAt.div ha.hasDerivAt hA.ne'))
  simp only [N,hz,zero_div,mul_zero,zero_mul,sub_zero,zero_add,Fd] at hv
  have h₁ : p.slope y*p.field.trace m^2=p.field.det m := by
    rw [ht,hd]
    field_simp at hv ⊢
    linarith only [hv]
  have h₂ : 0<p.field.trace m^2 := by rw [ht]; exact sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr hA.ne') hy)
  apply lt_of_mul_lt_mul_right _ h₂.le
  change 1/4*p.field.trace m^2<p.slope y*p.field.trace m^2
  rw [h₁]
  linarith only [hg.2]

private theorem data_of_nest (hp : p.regular) (hm : 0<m.2) (hK : m.2<1) (hΓ : Γ ∈ p.field.nest m) :
    ∃ (r : ℝ) (v : p.BelowData hp m r), p.lowLine.side 1 v.v.E ∈ Γ := by
  have hper : p.field.PeriodicOrbit Γ := hΓ.1.1
  obtain ⟨z,hz,hmo,⟨T,hT,hpT⟩,rfl⟩ := hΓ.1.1
  let L : Loop p.field := ⟨z,hz,hmo,T,hT,hpT⟩
  obtain ⟨s⟩ := NestAnnulus.radius L p.chart.hor_T hΓ.2.1 hΓ.2.2
  have hf := (Confinement.disk_return hper hΓ.2.2 hΓ.2.1 p.chart.hor_T s.pos s.hit s.r ⟨s.pos,le_rfl⟩).hit
  rw [Confinement.periodic_fixed hper hΓ.2.2 hΓ.2.1 p.chart.hor_T s.pos s.hit] at hf
  obtain ⟨v⟩ := p.below_data hp hΓ.2.1 hm hK s.pos hf
  have hq : p.field.PeriodicOrbit (range v.w.L.z) :=
    ⟨v.w.L.z,v.w.L.ode,v.w.L.moves,⟨v.w.L.T,v.w.L.pos,v.w.L.per⟩,rfl⟩
  have he := hq.eq_of_mem hper v.w.hit s.hit
  refine ⟨s.r,v,he ▸ ?_⟩
  exact ⟨p.chart.backChange.scale*v.v.launch,p.chart.backChange.map.injective v.v.begin_visit⟩

theorem selection (p : DoubleParams) (hp : p.regular) (m : Plane) (hm : 0<m.2) (hK : m.2<1)
    (h : 3 ≤ (p.field.nest m).encard) :
    m ∈ p.field.good ∧ ∃ (r₁ r₂ r₃ : ℝ) (d₁ : p.BelowData hp m r₁)
      (d₂ : p.BelowData hp m r₂) (d₃ : p.BelowData hp m r₃),
      d₁.v.E < d₂.v.E ∧ d₂.v.E < d₃.v.E := by
  classical
  obtain ⟨Γ,hi,hΓ⟩ := Retention.enumerate (n := 3) h
  refine ⟨(disk_marks p.field).subset_good ⟨_,hΓ 0⟩,?_⟩
  choose r d hd using fun j => data_of_nest hp hm hK (hΓ j)
  let E := fun j => (d j).v.E
  have he : Function.Injective E := by
    intro i j heq
    have hh : p.lowLine.side 1 (E i) ∈ Γ j := by rw [heq]; exact hd j
    exact hi ((hΓ i).1.1.eq_of_mem (hΓ j).1.1 (hd i) hh)
  let s := Finset.univ.image E
  have hs : s.card=3 := by simp [s,Finset.card_image_of_injective _ he]
  let y := s.orderEmbOfFin hs
  have hy (i : Fin 3) : ∃ j, (d j).v.E=y i := by
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j,he⟩
  choose j hj using hy
  have hm {a b : Fin 3} (h : a < b) : (d (j a)).v.E < (d (j b)).v.E := by
    rw [hj,hj]
    exact y.strictMono h
  exact ⟨r (j 0),r (j 1),r (j 2),d (j 0),d (j 1),d (j 2),hm (by decide),hm (by decide)⟩
end
end FourCycles.DoubleParams.Below
