module

public import FourCycles.PuncturedDisk
public import FourCycles.FourthCrossing
public import FourCycles.FourthLimit
public import FourCycles.ContinuedNest
public import FourCycles.Trapping

@[expose] public section

/-! # Four ordered zeros below a nonrepelling upper orbit -/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section

namespace Confinement
variable {F : Field} {a : Plane}

def delta (F : Field) (a : Plane) (x : ℝ) := rayReturn F a x - x

theorem delta_eq {x : ℝ} (h : HasRay F a x) (he : F.eval a = 0) :
    deriv (delta F a) x = deriv (rayReturn F a) x - 1 :=
  ((h.regular he).1.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' x)).deriv

theorem energy_launch (F : Field) (a : Plane) (x : ℝ) :
    energy F a (launch a x - a) = energy F a (1,0)*x^2 := by
  simp [energy,Rotation.square,adj,launch]
  ring

theorem sink_sign (h : F.attractingFocus a) :
    ∀ᶠ x in 𝓝 (0:ℝ), HasRay F a x → delta F a x < 0 := by
  have hd := good_det h.1
  obtain ⟨ε,hε,hh⟩ := uniform_rate hd h.2
  have hp := (mem_of_mem_nhds hh) h.1.1
  let K := energy F a (1,0)
  have hk : 0 < K := by
    have he := energy_bound F a (1,0) hd.le
    exact lt_of_lt_of_le (by simpa using hd) he
  have hnear : ∀ᶠ x in 𝓝 (0:ℝ), K*x^2 < F.det a * ε^2 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).eventually_lt continuousAt_const
      (by simpa using mul_pos hd (sq_pos_of_pos hε))
  filter_upwards [hnear] with x hx hr
  obtain ⟨T,hT,z,h₀,h₁,hode,_⟩ := hr.hit
  let E t := energy F a (z t-a)
  let R t := rate F a (z t-a) (F.eval (z t))
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt E (R t) t :=
    energy_deriv F a ((hode t ht).sub_const a)
  have hneg (t : ℝ) (_ : t ∈ Icc 0 T) (he : E t = K*x^2) : R t < 0 := by
    have hn : z t-a ≠ 0 := by
      intro hn
      have hz : E t = 0 := by
        unfold E
        rw [hn]
        simp [energy,adj,Rotation.square]
      exact (mul_pos hk (sq_pos_of_pos hr.pos)).ne' (he.symm.trans hz)
    have hle := energy_bound F a (z t-a) hd.le
    have hlt : ‖z t-a‖ < ε := by
      have he' := lt_of_mul_lt_mul_left (hle.trans_lt (he.trans_lt hx)) hd.le
      nlinarith [norm_nonneg (z t-a)]
    have hh := hp _ hn hlt
    change rate F a (z t-a) (F.eval (a+(z t-a))) < 0 at hh
    rwa [show a+(z t-a) = z t by abel] at hh
  have ha : E 0 ≤ K*x^2 := by simp [E,h₀,energy_launch,K]
  have hh := Barriers.fence hder ha hneg T ⟨hT,le_rfl⟩
  unfold E at hh
  rw [h₁,energy_launch] at hh
  have hlt := lt_of_mul_lt_mul_left hh hk.le
  unfold delta
  nlinarith [hr.pos,hr.pos']

theorem upper_orbit {p : Params} {Γ : Orbit} (hp : p.field.PeriodicOrbit Γ)
    (hs : Surrounds Γ a) (he : p.field.eval a = 0) (ha : 0 < a.2) : Γ ⊆ upperHalfPlane := by
  intro z hz
  have h := rotation_aligned hp hs he Perko.Chart.frame (horiz p) hz
  have ht : 0 < a.2*z.2 := by
    simpa [Params.field,Poly.dx,Field.rotation,Poly.tangent,Perko.Chart.frame] using h
  exact pos_of_mul_pos_right ht ha.le

theorem simple_radius {p : Params} {Γ : Orbit} (h : Γ ∈ p.field.hyperbolicNest a)
    {x : ℝ} (hx : 0 < x) (hm : launch a x ∈ Γ) :
    HasRay p.field a x ∧ delta p.field a x = 0 ∧ deriv (delta p.field a) x ≠ 0 := by
  obtain ⟨⟨⟨hg,_⟩,he,hs⟩,P,r,hr,hd⟩ := h
  have hu := disk_return hg hs he (horiz p) hx hm x ⟨hx,le_rfl⟩
  have hf := periodic_fixed hg hs he (horiz p) hx hm
  obtain ⟨Λ,hΛ,hr'⟩ := hu.orbit he hf
  have hm' : launch a x ∈ Λ ∩ markRay a := hΛ.symm ▸ mem_singleton _
  have heq := hr'.periodic.eq_of_mem hg hm'.1 hm
  subst Λ
  rw [delta_eq hu he,hr'.deriv_eq hr]
  exact ⟨hu,sub_eq_zero.mpr hf,sub_ne_zero.mpr hd⟩

theorem ordered_four {p : Params} (hp : p.admissible) (h : p.four) : Nonempty (OrderedFour p) := by
  classical
  obtain ⟨a,ha,hf,h₄⟩ := h
  obtain ⟨Γ,hi,hg⟩ := Retention.enumerate (n := 4) h₄
  have hu (i : Fin 4) : Γ i ∈ p.field.hyperbolicNest a := (hg i).1
  have hv (i : Fin 4) : ∃ r > (0:ℝ), launch a r ∈ Γ i := by
    obtain ⟨u,_,hu,hm⟩ := launches (hu i).1.1.1 (hu i).1.2.2
    exact ⟨u true,hu,hm true⟩
  choose x hx hx' using hv
  have hinj : Function.Injective x := by
    intro i j he
    exact hi ((hu i).1.1.1.eq_of_mem (hu j).1.1.1 (hx' i) (he.symm ▸ hx' j))
  let S := Finset.univ.image x
  have hcard : S.card = 4 := by simp [S,Finset.card_image_of_injective _ hinj]
  let y := S.orderEmbOfFin hcard
  have hh (i : Fin 4) : ∃ j, x j = y i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    exact ⟨j,hj⟩
  choose j hj using hh
  have hy (i : Fin 4) : 0 < y i := hj i ▸ hx (j i)
  have hy' (i : Fin 4) : launch a (y i) ∈ Γ (j i) := hj i ▸ hx' (j i)
  have htest (i : Fin 4) := simple_radius (hu (j i)) (hy i) (hy' i)
  have hb := disk_return (hu (j 3)).1.1.1 (hu (j 3)).1.2.2 hf.1.1 (horiz p) (hy 3) (hy' 3)
  have hleft : ∃ t ∈ Ioo 0 (y 0), delta p.field a t < 0 := by
    obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (y 0) from Ioo_mem_nhdsGT (hy 0)).and
      ((sink_sign hf).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,ht,ht' (hb t ⟨ht.1,ht.2.le.trans (y.monotone (by decide))⟩)⟩
  have hdiff (t : ℝ) (ht : t ∈ Ioc 0 (y 3)) : DifferentiableAt ℝ (delta p.field a) t :=
    ((hb t ht).regular hf.1.1).1.differentiableAt.sub differentiableAt_id
  obtain ⟨s,t,u,v,hs,hst,htu,huv,hv,hs',ht',hu',hv',hd⟩ :=
    fourth_crossing hdiff hleft (y.strictMono (by decide : (0:Fin 4)<1))
      (y.strictMono (by decide : (1:Fin 4)<2)) (y.strictMono (by decide : (2:Fin 4)<3)) le_rfl
      (htest 0).2.1 (htest 1).2.1 (htest 2).2.1 (htest 3).2.1
      (htest 0).2.2 (htest 1).2.2 (htest 2).2.2
  let r : Fin 4 → ℝ := ![s,t,u,v]
  have hr : StrictMono r := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> assumption
  have hm (i : Fin 4) : r i ∈ Ioc 0 (y 3) :=
    ⟨hs.trans_le (hr.monotone (Fin.zero_le i)),(hr.monotone (Fin.le_last i)).trans hv⟩
  have hz (i : Fin 4) : rayReturn p.field a (r i) = r i := by
    apply sub_eq_zero.mp
    fin_cases i <;> assumption
  choose Λ hΛ hP using fun i => (hb _ (hm i)).orbit hf.1.1 (hz i)
  have hmem (i : Fin 4) : launch a (r i) ∈ Λ i :=
    (show launch a (r i) ∈ Λ i ∩ markRay a from (hΛ i).symm ▸ mem_singleton _).1
  have hsur (i : Fin 4) := periodic_inside (hP i).periodic hf.1 (horiz p) (hmem i)
  have hnon : Nonrepelling p.field (Λ 3) := by
    change deriv (delta p.field a) (r 3) ≤ 0 at hd
    rw [delta_eq (hb _ (hm 3)) hf.1.1,sub_nonpos] at hd
    exact ⟨_,_,hP 3,hd⟩
  exact ⟨a,⟨ha,(p.focus_ordinate hp hf ha).le⟩,hf.1.1,Λ,fun i => (hP i).periodic,hsur,
    r,fun i => (hm i).1,hr,hmem,upper_orbit (hP 3).periodic (hsur 3) hf.1.1 ha,hnon⟩

end Confinement
end
end FourCycles
