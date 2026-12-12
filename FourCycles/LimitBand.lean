module

public import FourCycles.OuterLimit
public import FourCycles.Survival

@[expose] public section

/-! # A common compact return interval and convergence of its jets -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {p : Params}

namespace Outer
variable (A : Outer p)

def gap := delta p.field A.b
def gaps (n : ℕ) := delta (slice p (A.v n)).field (A.Q n).b

theorem fixed (n : ℕ) (i : Fin 4) : A.gaps n ((A.Q n).x i) = 0 := by
  let q := A.Q n
  exact sub_eq_zero.mpr (periodic_fixed (q.per i) (q.inside i) q.eqn (horiz _) (q.xp i) (q.mem i))

theorem extend {l : ℝ} (hl : l ∈ Ioo 0 A.B) (hne : A.gap l ≠ 0) :
    ∃ R > A.B, A.gap R ≠ 0 ∧ ∀ x ∈ Ioc 0 R, HasRay p.field A.b x := by
  have h := (A.hits A.B ⟨A.Bpos,le_rfl⟩).family A.good.1
  have ht : ∀ᶠ x in 𝓝 A.B, HasRay p.field A.b x :=
    (continuousAt_const.prodMk continuousAt_id).eventually h.2
  obtain ⟨u,hu,hret⟩ := Metric.eventually_nhds_iff.mp ht
  have all (x : ℝ) (hx : x ∈ Ioo 0 (A.B+u)) : HasRay p.field A.b x := by
    rcases le_or_gt x A.B with hx'|hx'
    · exact A.hits x ⟨hx.1,hx'⟩
    · apply hret
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx')]
      linarith [hx.2]
  have han : AnalyticOnNhd ℝ A.gap (Ioo 0 (A.B+u)) := fun x hx =>
    ((all x hx).regular A.good.1).1.sub analyticAt_id
  have hnon : ∀ᶠ x in 𝓝[≠] A.B, A.gap x ≠ 0 := by
    by_contra he
    have hh := han.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) isPreconnected_Ioo ⟨A.Bpos,by linarith⟩ he
    exact hne (hh ⟨hl.1,by linarith [hl.2]⟩)
  obtain ⟨R,hr,he⟩ := ((show ∀ᶠ x in 𝓝[>] A.B, x ∈ Ioo A.B (A.B+u) from
    Ioo_mem_nhdsGT (by linarith)).and (hnon.filter_mono (nhdsGT_le_nhdsNE _))).exists
  exact ⟨R,hr.1,he,fun x hx => all x ⟨hx.1,hx.2.trans_lt hr.2⟩⟩

theorem sink_floor (h : 0 < p.α) :
    ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (A.Q n).x 0 := by
  obtain ⟨u,hu,hh⟩ := sink_hole (good_det A.good) (A.sink h).2
  refine ⟨u/2,half_pos hu,?_⟩
  filter_upwards [A.data_lim.eventually hh,A.marks.eventually (Metric.ball_mem_nhds _ (half_pos hu))]
    with n hn hm
  let q := A.Q n
  have hl := hn q.eqn _ (q.per 0) _ (q.mem 0)
  have ht := dist_triangle (launch q.b (q.x 0)) q.b A.b
  rw [launch_dist,abs_of_pos (q.xp 0)] at ht
  change dist q.b A.b < u/2 at hm
  change u/2 ≤ q.x 0
  linarith only [hl,ht,hm]

theorem weak_data (hz : p.α = 0) : A.b = Focus.mark p ∧ Focus.Weak p :=
  weak_at_limit A.bounds.bounds A.pos A.good.1 (good_det A.good) hz

theorem weak_floor (hz : p.α = 0) (hr : p.θ/p.β ≠ p.f p.p) :
    ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (A.Q n).x 1 := by
  obtain ⟨he,hw⟩ := A.weak_data hz
  obtain ⟨u,hu,hcount⟩ := (hw.cubic hr).count hw
  rw [← he] at hcount
  refine ⟨u/2,half_pos hu,?_⟩
  filter_upwards [A.data_lim.eventually hcount,A.marks.eventually (Metric.ball_mem_nhds _ (half_pos hu))]
    with n hn hm
  let q := A.Q n
  by_contra! hh
  let j (i : Fin 2) := Fin.castLE (by decide : 2 ≤ 4) i
  have hj : Function.Injective j := fun _ _ he => Fin.ext (congrArg (fun i : Fin 4 => i.val) he)
  have hl (i : Fin 2) : ∃ z ∈ q.Γ (j i), dist z A.b < u := by
    refine ⟨launch q.b (q.x (j i)),q.mem (j i),?_⟩
    have hx : q.x (j i) ≤ q.x 1 := q.ordered.monotone (show j i ≤ 1 by fin_cases i <;> decide)
    have ht := dist_triangle (launch q.b (q.x (j i))) q.b A.b
    rw [launch_dist,abs_of_pos (q.xp _)] at ht
    change dist q.b A.b < u/2 at hm
    change q.x 1 < u/2 at hh
    linarith only [ht,hm,hx,hh]
  have hb := hn (horiz _) q.eqn 2 (q.Γ ∘ j) (q.injective.comp hj)
    (fun i => q.per _) (fun i => q.inside _) hl
  norm_num at hb

structure Band (i : Fin 4) where
  L : ℝ
  R : ℝ
  lo : L ∈ Ioo 0 A.B
  hi : A.B < R
  left : A.gap L ≠ 0
  right : A.gap R ≠ 0
  signs : 0 < p.α → A.gap L < 0
  ray : ∀ x ∈ Icc L R, HasRay p.field A.b x
  covers : ∀ᶠ n in atTop, ∀ j, i ≤ j → (A.Q n).x j ∈ Ioo L R

theorem band {i : Fin 4} (hlo : ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (A.Q n).x i)
    (hs : ∀ᶠ x in 𝓝[>] (0:ℝ), A.gap x ≠ 0 ∧ (0 < p.α → A.gap x < 0)) :
    Nonempty (A.Band i) := by
  obtain ⟨ε,hε,hh⟩ := hlo
  obtain ⟨L,hL,hl,hs⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (min ε A.B) from
    Ioo_mem_nhdsGT (lt_min hε A.Bpos)).and hs).exists
  have h₀ := lt_min_iff.mp hL.2
  obtain ⟨R,hR,hr,hreg⟩ := A.extend ⟨hL.1,h₀.2⟩ hl
  refine ⟨L,R,⟨hL.1,h₀.2⟩,hR,hl,hr,hs,fun x hx => hreg x ⟨hL.1.trans_le hx.1,hx.2⟩,?_⟩
  filter_upwards [hh,A.outer.eventually (Iio_mem_nhds hR)] with n hn hn' j hj
  exact ⟨h₀.1.trans_le (hn.trans ((A.Q n).ordered.monotone hj)),
    ((A.Q n).ordered.monotone (Fin.le_last j)).trans_lt hn'⟩

theorem sink_band (h : 0 < p.α) : Nonempty (A.Band 0) := by
  apply A.band (A.sink_floor h)
  filter_upwards [(sink_sign (A.sink h)).filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT A.Bpos]
    with x hx hx'
  have hh := hx (A.hits x ⟨hx'.1,hx'.2.le⟩)
  exact ⟨hh.ne,fun _ => hh⟩

theorem weak_band (hz : p.α = 0) (hr : p.θ/p.β ≠ p.f p.p) : Nonempty (A.Band 1) := by
  apply A.band (A.weak_floor hz hr)
  obtain ⟨he,hw⟩ := A.weak_data hz
  obtain ⟨_,g,_,_,hg,_,hn,hd⟩ := (hw.cubic hr).order_sign hw
  rw [← he] at hd
  filter_upwards [hd,(hg.eventually_ne hn).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with x hx hx' hx''
  change A.gap x = _ at hx
  exact ⟨hx.symm ▸ mul_ne_zero (pow_ne_zero _ (ne_of_gt hx'')) hx',fun hh => (hh.ne' hz).elim⟩

namespace Band
variable {A} {i : Fin 4} (B : A.Band i)

theorem nearby : ∀ᶠ v : Flow.Data in 𝓝 (Flow.coefficients p.field,A.b),
    ∀ x ∈ Icc B.L B.R, HasRay (Flow.field v.1) v.2 x ∧ AnalyticAt ℝ rayDisp (v,x) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have h := (B.ray x hx).family A.good.1
  exact h.2.and h.1.eventually_analyticAt

theorem jets :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Restoration.JetLimit (A.gaps ∘ φ) A.gap B.L B.R ∧
      (∀ n x, x ∈ Icc B.L B.R → HasRay (slice p (A.v (φ n))).field (A.Q (φ n)).b x) ∧
      ∀ n j, i ≤ j → (A.Q (φ n)).x j ∈ Ioo B.L B.R := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((A.data_lim.eventually B.nearby).and B.covers)
  let φ (n : ℕ) := n + N
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right hij _
  have hnow (n : ℕ) := hN (φ n) (Nat.le_add_left N n)
  refine ⟨φ,hφ,?_,fun n x hx => ((hnow n).1 x hx).1,fun n => (hnow n).2⟩
  apply Restoration.JetLimit.of_continuous (fun d x => rayDisp (d,x))
    (A.data_lim.comp hφ.tendsto_atTop)
  · intro n k _ x hx
    exact ((radialJet_analytic k ((hnow n).1 x hx).2).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  · intro x hx k _
    exact (radialJet_analytic k ((B.ray x hx).family A.good.1).1).continuousAt

end Band
end Outer


end
end FourCycles.Confinement
