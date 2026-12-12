module

public import FourCycles.OrderedFour

@[expose] public section

/-! # Analytic first returns on a translated horizontal ray

The displacement is jointly analytic in the coefficients, the
center of the section and the distance coordinate at regular hits.
Only the reference center needs to be an equilibrium.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {F : Field} {m : Plane} {r : ℝ}

def rayDisp (w : Flow.Data × ℝ) := delta (Flow.field w.1.1) w.1.2 w.2

def aboutCoeff (v : Flow.Data) := Flow.coefficients ((Flow.field v.1).about v.2)

theorem about_smooth : ContDiff ℝ ω aboutCoeff := by
  let g (p : Poly) (m : Plane) : Poly := {p with x := p.dx m,y := p.dy m,c := p.eval m}
  have he (a : Flow.Data) : aboutCoeff a =
      Flow.coefficients ⟨g (Flow.field a.1).X a.2,g (Flow.field a.1).Y a.2⟩ := rfl
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    simp [he,g,Flow.coefficients,Flow.field,Poly.dx,Poly.dy,Poly.eval] <;> fun_prop

def enter (w : Flow.Data × ℝ) : Flow.Data := (aboutCoeff w.1,(w.2,0))

theorem enter_smooth : ContDiff ℝ ω enter :=
  (about_smooth.comp contDiff_fst).prodMk (contDiff_snd.prodMk contDiff_const)

def heightSpeed (w : Flow.Data × ℝ) := ((Flow.field w.1.1).eval (launch w.1.2 w.2)).2

theorem heightSpeed_cont : Continuous heightSpeed := by
  unfold heightSpeed Flow.field Field.eval Poly.eval launch
  fun_prop

theorem HasRay.chart (h : HasRay F m r) (he : F.eval m = 0) :
    ∃ T > (0:ℝ), ∃ u : ℝ → Plane,
    ∃ H : Flow.SectionFlow (Flow.coefficients (F.about m)) u T Rotation.ray,
      u 0 = (r,0) ∧ u T = (rayReturn F m r,0) ∧ (∀ t ∈ Ioo 0 T, u t ∉ Rotation.ray) ∧
      ∀ᶠ w in 𝓝 ((Flow.coefficients F,m),r), HasRay (Flow.field w.1.1) w.1.2 w.2 ∧
        H.flow (enter w,H.time (enter w)) = (rayReturn (Flow.field w.1.1) w.1.2 w.2,0) := by
  let w₀ := ((Flow.coefficients F,m),r)
  let s := rayReturn F m r
  obtain ⟨T,hT,z,h₀,h₁,hode,hno⟩ := h.hit
  let u t := z t - m
  have hz₀ : u 0 = (r,0) := by simp [u,h₀,launch]
  have hz₁ : u T = (s,0) := by simp [u,h₁,launch,s]
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt u ((F.about m).eval (u t)) t := by
    rw [Field.eval_about,show m+u t=z t by unfold u; abel]
    exact (hode t ht).sub_const m
  have hi (t : ℝ) (ht : t ∈ Ioo 0 T) : u t ∉ Rotation.ray :=
    fun hh => hno t ht (markRay_iff.mpr hh)
  obtain ⟨H⟩ := Rotation.ray_section_flow (F := F.about m) hT h.pos h.pos'
    (by simp [he]) hz₀ hz₁ hu hi (by simpa [launch] using h.start) (by simpa [launch] using h.stop)
  have hen : enter w₀ = (Flow.coefficients (F.about m),u 0) := by simp [enter,w₀,aboutCoeff,hz₀]
  let A w := (H.flow (enter w,H.time (enter w))).1
  have ha : AnalyticAt ℝ A w₀ := by
    have hh := H.analytic_end
    rw [← hen] at hh
    exact analyticAt_fst.comp (hh.comp enter_smooth.contDiffAt.analyticAt)
  have he₀ : A w₀ = s := by
    unfold A
    rw [hen,H.time_eq,H.agrees T (right_mem_Icc.mpr hT.le),hz₁]
  refine ⟨T,hT,u,H,hz₀,hz₁,hi,?_⟩
  · have ht := H.first
    rw [← hen] at ht
    have hi : heightSpeed w₀ ≠ 0 := h.start
    have hf : heightSpeed (w₀.1,A w₀) ≠ 0 := by rw [he₀]; exact h.stop
    filter_upwards [enter_smooth.continuous.continuousAt.eventually ht,
      continuousAt_const.eventually_lt continuousAt_snd (show 0 < w₀.2 from h.pos),
      heightSpeed_cont.continuousAt.eventually_ne hi,
      (heightSpeed_cont.continuousAt.comp (continuousAt_fst.prodMk ha.continuousAt)).eventually_ne hf]
      with w hw hp hi hf
    obtain ⟨⟨hy,hy'⟩,hh⟩ := hw ⟨hp,rfl⟩
    have hd : H.flow (enter w,H.time (enter w)) = (A w,0) := Prod.ext rfl hy'
    rw [hd] at hh
    change ((Flow.field w.1.1).about w.1.2).FirstHit Rotation.ray (w.2,0) (A w,0) at hh
    have hit := Field.about_hit hh
    have hr := rayReturn_eq (show 0 < A w from hy) hit
    exact ⟨⟨hp,hr.symm ▸ hy,hi,hr.symm ▸ hf,hr.symm ▸ hit⟩,by rw [hr,hd]⟩

theorem HasRay.family (h : HasRay F m r) (he : F.eval m = 0) :
    AnalyticAt ℝ rayDisp ((Flow.coefficients F,m),r) ∧
      ∀ᶠ w in 𝓝 ((Flow.coefficients F,m),r), HasRay (Flow.field w.1.1) w.1.2 w.2 := by
  obtain ⟨T,_,u,H,hz₀,_,_,hfin⟩ := h.chart he
  let w₀ := ((Flow.coefficients F,m),r)
  have hen : enter w₀ = (Flow.coefficients (F.about m),u 0) := by simp [enter,w₀,aboutCoeff,hz₀]
  let A w := (H.flow (enter w,H.time (enter w))).1
  have ha : AnalyticAt ℝ A w₀ := by
    have hh := H.analytic_end
    rw [← hen] at hh
    exact analyticAt_fst.comp (hh.comp enter_smooth.contDiffAt.analyticAt)
  refine ⟨(ha.sub analyticAt_snd).congr ?_,hfin.mono fun _ h => h.1⟩
  filter_upwards [hfin] with w hw
  exact congrArg (fun x : Plane => x.1-w.2) hw.2


end
end FourCycles.Confinement
