module

public import FourCycles.UniformOrder

@[expose] public section

/-! # A Lyapunov certificate for the order of a signed return

In the dilated variables the derivative of a truncated first integral
has a factor r^n. The remaining factor is continuous and constant,
nonzero, on the reference ellipse. The mean value theorem then gives
the exact order of the scaled displacement.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

/-- A scalar certificate at a linear center. -/
structure LyapOrder (F : Field) (a : Plane) (n : ℕ) where
  E : ℝ → Plane → ℝ
  C : ℝ × Plane → ℝ
  K : ℝ × ℝ → ℝ
  c : ℝ
  nz : c ≠ 0
  pos : 0 < K (0,1)
  contC : Continuous C
  contK : Continuous K
  rate : ∀ (r : ℝ) {t : ℝ} {z : ℝ → Plane}, HasDerivAt z ((zoom F a r).eval (z t)) t →
    HasDerivAt (fun s => E r (z s)) (r^n * C (r,z t)) t
  ends : ∀ r x, E r (x,0) - E r (1,0) = (x-1)*K (r,x)
  ref : ∀ t, C (0,spin F a (1,0) t) = c

namespace LyapOrder
variable {F : Field} {a : Plane} {n : ℕ} (P : LyapOrder F a n)
    (h : ZeroTrace F a) (H : Signed F a)
open Signed

def atRad (F : Field) (a : Plane) (r : ℝ) : Flow.Data × ℝ := ((Flow.coefficients F,a),r)

theorem rad_cont : Continuous (atRad F a) := continuous_const.prodMk continuous_id

def factor (r t : ℝ) :=
  timeOf H (atRad F a r) * P.C (r,path H (atRad F a r) (t*timeOf H (atRad F a r))) /
    P.K (r,(endOf H (atRad F a r)).1)

include h in
theorem factor_base {t : ℝ} (ht : t ∈ Icc 0 1) :
    P.factor H 0 t = turnTime F a * P.c / P.K (0,1) := by
  have hs : t*turnTime F a ∈ Icc 0 (turnTime F a) :=
    ⟨mul_nonneg ht.1 h.Tpos.le,by nlinarith [ht.2,h.Tpos]⟩
  unfold factor
  rw [show atRad F a 0 = origin F a from rfl,time_base,base H hs,end_base H h,P.ref]

include h in
theorem factor_cont {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContinuousAt (fun w : ℝ × ℝ => P.factor H w.1 w.2) (0,t) := by
  have hr : ContinuousAt (fun w : ℝ × ℝ => atRad F a w.1) (0,t) :=
    rad_cont.continuousAt.comp continuousAt_fst
  have hT := (time_analytic H).continuousAt.comp_of_eq hr rfl
  have hE := (end_analytic H).continuousAt.comp_of_eq hr rfl
  have hs : t*turnTime F a ∈ Ioo (-H.δ) (turnTime F a+H.δ) :=
    ⟨by nlinarith [ht.1,h.Tpos,H.pos],by nlinarith [ht.2,h.Tpos,H.pos]⟩
  have hc := (path_analytic H _ hs).continuousAt.comp_of_eq
    (hr.prodMk (continuousAt_snd.mul hT))
    (by change (origin F a,t*timeOf H (origin F a)) = _; rw [time_base])
  refine (hT.mul (P.contC.continuousAt.comp (continuousAt_fst.prodMk hc))).div
    (P.contK.continuousAt.comp (continuousAt_fst.prodMk hE.fst)) ?_
  change P.K (0,(endOf H (origin F a)).1) ≠ 0
  rw [end_base H h]
  exact P.pos.ne'

include h in
theorem mean : ∀ᶠ r in 𝓝 (0:ℝ), ∃ t ∈ Icc 0 1,
    gap H (atRad F a r) = r^n * P.factor H r t := by
  have he := (end_analytic H).continuousAt.comp_of_eq
    ((rad_cont (F := F) (a := a)).continuousAt (x := (0:ℝ))) rfl
  have hk : ∀ᶠ r in 𝓝 (0:ℝ), P.K (r,(endOf H (atRad F a r)).1) ≠ 0 := by
    apply (P.contK.continuousAt.comp (continuousAt_id.prodMk he.fst)).eventually_ne
    change P.K (0,(endOf H (origin F a)).1) ≠ 0
    rw [end_base H h]
    exact P.pos.ne'
  have hd : Tendsto (atRad F a) (𝓝 0) (𝓝 (origin F a)) := rad_cont.continuousAt
  filter_upwards [hd.eventually (nearby H h),hk] with r hr hk
  let w := atRad F a r
  let T := timeOf H w
  let z := path H w
  let x := (endOf H w).1
  have hT : 0 < T := hr.1
  have h₀ : z 0 = (1,0) := hr.2.2.2.1
  have h₁ : z T = (x,0) := Prod.ext rfl hr.2.2.1.2
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => P.E r (z s)) (r^n*P.C (r,z t)) t :=
    P.rate r (hr.2.2.2.2 t ht)
  obtain ⟨v,hv,hm⟩ := exists_hasDerivAt_eq_slope _ _ hT
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  refine ⟨v/T,⟨(div_pos hv.1 hT).le,(div_le_one hT).mpr hv.2.le⟩,?_⟩
  change x-1 = r^n * (T * P.C (r,z (v/T*T)) / P.K (r,x))
  rw [div_mul_cancel₀ _ hT.ne',← mul_div_assoc,eq_div_iff hk]
  rw [sub_zero,h₀,h₁,P.ends,eq_div_iff hT.ne'] at hm
  linarith only [hm]

include h in
theorem leading : ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧
    g 0 = turnTime F a * P.c / P.K (0,1) ∧
    ∀ᶠ r in 𝓝 (0:ℝ), gap H (atRad F a r) = r^n * g r := by
  classical
  let v (r : ℝ) := if hr : ∃ t ∈ Icc 0 1, gap H (atRad F a r) = r^n * P.factor H r t
    then hr.choose else 0
  have hv (r : ℝ) : v r ∈ Icc 0 1 := by
    unfold v
    split
    · rename_i hr
      exact hr.choose_spec.1
    · exact ⟨le_rfl,zero_le_one⟩
  let g (r : ℝ) := P.factor H r (v r)
  have hg : g 0 = turnTime F a * P.c / P.K (0,1) := P.factor_base h H (hv 0)
  refine ⟨g,?_,hg,?_⟩
  · intro U hU
    have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, P.factor H r t ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      apply (P.factor_cont h H ht).preimage_mem_nhds
      rwa [P.factor_base h H ht,← hg]
    exact he.mono fun r hr => hr _ (hv r)
  · filter_upwards [P.mean h H] with r hr
    unfold g v
    rw [dif_pos hr]
    exact hr.choose_spec.2

theorem analytic : AnalyticAt ℝ (fun r => gap H (atRad F a r)) 0 := by
  have hh : AnalyticAt ℝ (gap H) (atRad F a 0) := gap_analytic H
  exact hh.comp (analyticAt_const.prod analyticAt_id)

include P h in
theorem order : analyticOrderAt (fun r => gap H (atRad F a r)) 0 = n := by
  obtain ⟨g,hg,he,hg'⟩ := P.leading h H
  have hk : g 0 ≠ 0 := by rw [he]; exact div_ne_zero (mul_ne_zero h.Tpos.ne' P.nz) P.pos.ne'
  exact order_by_power (analytic H) hg hk hg'

include P h in
theorem physical_order : analyticOrderAt (fun r => r * gap H (atRad F a r)) 0 = n+1 := by
  have hg : AnalyticAt ℝ (fun r => gap H (atRad F a r)) 0 :=
    analytic H
  change analyticOrderAt ((id : ℝ → ℝ) • (fun r => gap H (atRad F a r))) 0 = _
  rw [analyticOrderAt_smul analyticAt_id hg,analyticOrderAt_id,P.order h H,add_comm]

end LyapOrder


end
end FourCycles.Confinement
