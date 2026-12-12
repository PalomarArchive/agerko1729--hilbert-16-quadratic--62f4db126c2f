module

public import FourCycles.SmallAmplification
public import FourCycles.DoubleRoots

@[expose] public section

/-!
# Clockwise quadratic rotation of an upper primary nest

The deformation adds t times the vertical velocity to the horizontal
velocity. It fixes the equilibria and the restoring force. At the
terminal parameter the larger damping root reaches the mark.
-/

open Set Filter
open scoped Topology
noncomputable section

namespace FourCycles.DoubleParams

open Perko.Chart (frame height)

variable (p : DoubleParams)

def twist (t : ℝ) : Perko.Chart :=
  { p.chart with B := t-1, j := p.j + t*p.chart.g }

@[simp] theorem twist_zero : p.twist 0 = p.chart := by simp [twist,chart]

theorem twist_eval (t : ℝ) (z : Plane) :
    (p.twist t).field.eval z =
      ((p.field.eval z).1 + t*(p.field.eval z).2, (p.field.eval z).2) := by
  apply Prod.ext <;> dsimp [twist,chart,field,Perko.Chart.field, Field.eval,Poly.eval]
  ring

theorem twist_stationary (t : ℝ) (z : Plane) :
    (p.twist t).field.eval z = 0 ↔ p.field.eval z = 0 := by
  rw [twist_eval]
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy : (p.field.eval z).2 = 0 := congrArg Prod.snd h
    exact Prod.ext (by simpa [hy] using hx) hy
  · intro h
    simp [h]

/-- Parameter at which the larger zero reaches s. -/
def reach (s : ℝ) := (s-1)*(s-p.K)/s^2

theorem reach_pos (hp : p.regular) {s : ℝ} (hs : p.K < s) : 0 < p.reach s := by
  have h := hp.1.trans hs
  unfold reach
  positivity

theorem reach_bound (hp : p.regular) {s : ℝ} (hs : p.K ≤ s) : p.reach s ∈ Ico 0 1 := by
  have h := hp.1.trans_le hs
  have hk := hp.1
  unfold reach
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  nlinarith only [hs, mul_pos (show 0 < p.K by linarith) (show 0 < s by linarith)]

theorem exists_reach (hp : p.regular) {m t : ℝ} (hm : p.K ≤ m)
    (ht : t ∈ Icc 0 (p.reach m)) : ∃ s ∈ Icc p.K m, p.reach s = t := by
  have hc : ContinuousOn p.reach (Icc p.K m) := by
    intro s hs
    have hn : s^2 ≠ 0 := ne_of_gt (sq_pos_of_pos (zero_lt_one.trans (hp.1.trans_le hs.1)))
    unfold reach
    fun_prop
  apply intermediate_value_Icc hm hc
  simpa [reach] using ht

theorem both_reach (hp : p.regular) {s : ℝ} (hs : p.K ≤ s) :
    ∃ b : (p.twist (p.reach s)).BothRoots, b.s = s ∧ b.r ≤ 1 := by
  have hk := hp.1
  have hP := hp.2.2.2.2
  have hs' : 1 < s := hk.trans_le hs
  have hn : 0 < (1+p.K)*s-p.K := by nlinarith
  let r := p.K*s/((1+p.K)*s-p.K)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hb : (p.twist (p.reach s)).B ≠ 0 := (sub_neg.mpr (p.reach_bound hp hs).2).ne
  have he : -(p.twist (p.reach s)).B = ((1+p.K)*s-p.K)/s^2 := by
    unfold twist reach
    dsimp
    field_simp
    ring
  refine ⟨⟨r,s,hr,hr'.trans_lt hs',hb,?_,?_⟩,rfl,hr'⟩
  · rw [he]
    change 1+p.K = _
    unfold r
    field_simp
    ring
  rw [he]
  change (1+2*p.q)*(p.K/(1+2*p.q)) = _
  unfold r
  field_simp

theorem gap_iff (hp : p.regular) :
    p.L < -1/(4*(1+2*p.q)^2) ↔ (1-p.q)*p.C < -1/4 := by
  have hn := hp.2.2.2.2
  have he : p.L + 1/(4*(1+2*p.q)^2) = (1-p.q)*p.C + 1/4 := by
    have hn' : 1+p.q*2 ≠ 0 := by rwa [mul_comm]
    unfold L
    field_simp
    ring
  rw [neg_div,neg_div]
  constructor <;> intro h <;> linarith only [he,h]

theorem twist_regular {t : ℝ} (b : (p.twist t).BothRoots) (hp : p.regular) :
    b.params.regular := ⟨(one_lt_div b.hr).mpr b.hrs,hp.2⟩

theorem twist_gap {t : ℝ} (b : (p.twist t).BothRoots) (hp : p.regular)
    (ht : t ∈ Ico 0 1) (hl : p.L < -1/(4*(1+2*p.q)^2)) :
    b.params.L < -1/(4*(1+2*b.params.q)^2) := by
  rw [gap_iff _ (p.twist_regular b hp)]
  change (1-p.q)*(p.C/(t-1)^2) < -1/4
  have hd : t-1 < 0 := sub_neg.mpr ht.2
  rw [← mul_div_assoc, div_lt_iff₀ (sq_pos_of_neg hd)]
  have hh := (p.gap_iff hp).mp hl
  nlinarith only [hh, ht.1, mul_nonpos_of_nonneg_of_nonpos ht.1 hd.le]

end FourCycles.DoubleParams

namespace FourCycles.Perko.Chart

variable {c : Chart} {a : Plane} {x : ℝ}

theorem launch_vertical (he : c.field.eval a = 0) (r : ℝ) :
    (c.field.eval (launch a r)).2 = r*a.2 := by
  have hy := congrArg Prod.snd he
  dsimp [launch,field,Field.eval,Poly.eval] at *
  linarith

/-- An actual periodic hit supplies both the primitive traversal and the
multiplier on the physical ray. No trapping annulus is required. -/
theorem hit_loop (he : c.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : c.field.FirstHit (markRay a) (launch a x) (launch a x)) :
    ∃ L : Loop c.field, launch a x ∈ range L.z ∧ Surrounds (range L.z) a ∧
      (∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) ∧
      deriv (rayReturn c.field a) x = Real.exp (∫ t in 0..L.T, c.field.trace (L.z t)) := by
  have hna : (c.field.eval (launch a x)).2 ≠ 0 := by rw [launch_vertical he]; positivity
  have hf := rayReturn_eq hx hh
  obtain ⟨hc,hr⟩ := rayReturn_regular he hx hx hna hna hh
  obtain ⟨Γ,hΓ,hΓ'⟩ := hh.periodic ⟨x,hx,rfl⟩
  have hm : launch a x ∈ Γ ∩ markRay a := by rw [hΓ']; exact mem_singleton _
  have hpos : x ∈ Ioo 0 (x+1) := ⟨hx,lt_add_one _⟩
  have H : ReturnAt c.field Γ (rayReturn c.field a) x := by
    refine ⟨hΓ,hf,hc.contDiffAt,launch a,0,x+1,hpos,hm.1,
      ((launch_analytic a).of_le le_top).contDiffOn,(launch_injective a).injOn,?_,?_⟩
    · rw [(launch_deriv _ _).deriv]
      simpa [wedge] using hna
    have hval : rayReturn c.field a x ∈ Ioo 0 (x+1) := by rw [hf]; exact hpos
    filter_upwards [hr,hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hval)] with y hy hb
    obtain ⟨T,hT,z,h₀,h₁,hode,hno⟩ := hy.2
    exact ⟨hb,T,hT,z,h₀,h₁,hode,fun t ht h => hno t ht (image_mono Ioo_subset_Ioi_self h)⟩
  obtain ⟨T,hT,z,hz,hp,hgt,hno,hd⟩ := H.multiplier
  let L : Loop c.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hp⟩
  have hm' : launch a x ∈ range L.z := hgt.symm ▸ hm.1
  refine ⟨L,hm',?_,hno,hd⟩
  obtain ⟨t,ht⟩ := hm'
  exact frame.projected_enclosed c.hor_T L he ⟨t,by simp [ht]⟩

namespace BothRoots
variable (w : c.BothRoots)

theorem launch_map (r : ℝ) :
    w.change.map (launch a r) = launch (w.change.map a) (w.change.scale*r) := by
  change w.matrix.apply (launch a r) + 0 = launch (w.matrix.apply a + 0) _
  apply Prod.ext <;> simp [matrix,Mat.apply,launch,change,mul_add]

theorem ray_map (hs : 0 < w.change.scale) :
    w.change.map '' markRay a = markRay (w.change.map a) := by
  ext z
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨_,mul_pos hs hr,(w.launch_map _).symm⟩
  rintro ⟨r,hr,rfl⟩
  refine ⟨_,⟨_,div_pos hr hs,rfl⟩,?_⟩
  rw [w.launch_map,mul_div_cancel₀ _ hs.ne']

theorem hit_map (hs : 0 < w.change.scale) {y : ℝ}
    (hh : c.field.FirstHit (markRay a) (launch a x) (launch a y)) :
    w.params.field.FirstHit (markRay (w.change.map a))
      (launch (w.change.map a) (w.change.scale*x)) (launch (w.change.map a) (w.change.scale*y)) := by
  rw [← w.launch_map,← w.launch_map,← w.ray_map hs]
  exact w.change.firstHit hs hh

end BothRoots
end FourCycles.Perko.Chart

namespace FourCycles.DoubleParams

open Perko.Chart (frame height launch_vertical)

variable {p : DoubleParams} {a : Plane} {x : ℝ}

private theorem rescale_deriv {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (b*x))
    (he : (fun u => g (b*u)) =ᶠ[𝓝 x] fun u => b*f u) :
    deriv f x = deriv g (b*x) ∧ iteratedDeriv 2 f x = b*iteratedDeriv 2 g (b*x) := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => b*t) b u := by
    simpa using (hasDerivAt_id u).const_mul b
  have hd' : deriv f =ᶠ[𝓝 x] fun u => deriv g (b*u) := by
    filter_upwards [hf.eventually_analyticAt,(hd x).continuousAt.eventually hg.eventually_analyticAt,
      he.eventuallyEq_nhds] with u hf hg he
    have ht := (hg.differentiableAt.hasDerivAt.comp u (hd u)).congr_of_eventuallyEq he.symm
    have hu := ht.unique (hf.differentiableAt.hasDerivAt.const_mul b)
    exact mul_left_cancel₀ hb.ne' (hu.symm.trans (mul_comm _ _))
  refine ⟨hd'.eq_of_nhds,?_⟩
  have hdd := hg.deriv.differentiableAt.hasDerivAt.comp x (hd x)
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_succ (n := 1),iteratedDeriv_one,
    iteratedDeriv_one,hd'.deriv_eq]
  exact hdd.deriv.trans (mul_comm _ _)

theorem ray_derivs {c : Perko.Chart} (w : c.BothRoots) (hs : 0 < w.change.scale)
    (he : c.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : c.field.FirstHit (markRay a) (launch a x) (launch a x)) :
    let g := rayReturn w.params.field (w.change.map a)
    deriv (rayReturn c.field a) x = deriv g (w.change.scale*x) ∧
    iteratedDeriv 2 (rayReturn c.field a) x =
      w.change.scale*iteratedDeriv 2 g (w.change.scale*x) := by
  have hy := mul_pos hs hx
  have h₀ : (c.field.eval (launch a x)).2 ≠ 0 := by rw [launch_vertical he]; positivity
  have h₁ : (w.params.chart.field.eval (launch (w.change.map a) (w.change.scale*x))).2 ≠ 0 := by
    rw [launch_vertical (w.change.equilibrium he),w.ordinate]
    exact (mul_pos hy (div_pos ha w.hr)).ne'
  obtain ⟨hf,hr⟩ := rayReturn_regular he hx hx h₀ h₀ hh
  have hg := (rayReturn_regular (w.change.equilibrium he) hy hy h₁ h₁ (w.hit_map hs hh)).1
  apply rescale_deriv hs hf hg
  filter_upwards [hr] with u hu
  exact rayReturn_eq (mul_pos hs hu.1) (w.hit_map hs hu.2)

theorem graph_of_hit (hp : p.regular) (he : p.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : p.field.FirstHit (markRay a) (launch a x) (launch a x)) :
    a ∈ p.field.good ∧ ∃ g : Graph p a.2, g.capped ∧
      deriv (rayReturn p.field a) x = Real.exp g.exponent := by
  obtain ⟨L,_,hs,hno,hd⟩ := Perko.Chart.hit_loop he ha hx hh
  obtain ⟨s,g,hg,heq⟩ := p.graph_of_upper hp L ha hs he
  refine ⟨enclosed_good hs he,g,hg,?_⟩
  rw [heq,span_integral_eq s hno]
  exact hd

/-- The sole local sign needed for the deformation argument. -/
def PrimaryNeutral : Prop :=
  ∀ {p : DoubleParams} {a : Plane} {x : ℝ}, p.regular → -(1/2) < p.q → p.q < 0 →
    p.L < -1/(4*(1+2*p.q)^2) → p.K < a.2 → 0 < p.U → p.V < 0 →
    0 < p.γ-p.L → p.primaryCurvature (p.γ-p.L) → a ∈ p.field.good → 0 < x →
    p.field.FirstHit (markRay a) (launch a x) (launch a x) →
    deriv (rayReturn p.field a) x = 1 → iteratedDeriv 2 (rayReturn p.field a) x < 0

theorem primary_hit (H : PrimaryNeutral) (hp : p.regular) (hq : -(1/2) < p.q)
    (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (he : p.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : p.field.FirstHit (markRay a) (launch a x) (launch a x))
    (hn : 1 ≤ deriv (rayReturn p.field a) x) :
    p.K < a.2 ∧ (deriv (rayReturn p.field a) x = 1 →
      iteratedDeriv 2 (rayReturn p.field a) x < 0) := by
  obtain ⟨hgood,g,hg,hder⟩ := graph_of_hit hp he ha hx hh
  have hm : p.K < a.2 := by
    by_contra! hb
    rw [hder,←Real.exp_zero] at hn
    exact (Real.exp_lt_exp.mpr (g.small_inside hg hp hq hQ hl hb)).not_ge hn
  refine ⟨hm,?_⟩
  intro hf
  obtain ⟨c,h⟩ := g.high_active hp.1 hm
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm
  have hu : 0 < p.U := by
    by_contra! hb
    have hd := Real.exp_lt_exp.mpr (g.small_repels hp hq hQ hl hm.le hb hv.le)
    rw [Real.exp_zero,←hder,hf] at hd
    exact lt_irrefl _ hd
  have hL := p.L_neg hp hl
  have hH : 0 < p.γ - p.L := by
    rw [neg_div] at hl
    linarith only [p.corrected_gt hp hl]
  have hq' : -1 < p.q := by linarith
  have hs := g.exterior_threshold hp hq' (hQ.trans zero_lt_one) hu hL.le hm
  exact H hp hq hQ hl hm hu hv hH (p.primary_curvature hp hq' (hQ.trans zero_lt_one) hu hL.le hv hs)
    hgood hx hh hf

/-- The terminal field has only attracting returns. At every earlier
parameter, a nonattracting return is either repelling or a strict
maximum of the displacement. -/
theorem twist_hit (H : PrimaryNeutral) (hp : p.regular) (hq : -(1/2) < p.q)
    (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (he : p.field.eval a = 0) (hm : p.K < a.2) (hx : 0 < x)
    {t : ℝ} (ht : t ∈ Icc 0 (p.reach a.2))
    (hh : (p.twist t).field.FirstHit (markRay a) (launch a x) (launch a x))
    (hn : 1 ≤ deriv (rayReturn (p.twist t).field a) x) :
    t < p.reach a.2 ∧ (deriv (rayReturn (p.twist t).field a) x = 1 →
      iteratedDeriv 2 (rayReturn (p.twist t).field a) x < 0) := by
  have hy := zero_lt_one.trans (hp.1.trans hm)
  have ht' : t ∈ Ico 0 1 := ⟨ht.1,ht.2.trans_lt (p.reach_bound hp hm.le).2⟩
  have he' := (p.twist_stationary t a).mpr he
  have main (w : (p.twist t).BothRoots) :
      w.s < a.2 ∧ (deriv (rayReturn (p.twist t).field a) x = 1 →
        iteratedDeriv 2 (rayReturn (p.twist t).field a) x < 0) := by
    have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr (sub_neg.mpr ht'.2)) w.hr)
    have ha : 0 < (w.change.map a).2 := by rw [w.ordinate]; exact div_pos hy w.hr
    obtain ⟨hd,hd'⟩ := ray_derivs w hs he' hy hx hh
    obtain ⟨hk,hc⟩ := primary_hit H (p.twist_regular w hp) hq hQ (p.twist_gap w hp ht' hl)
      (w.change.equilibrium he') ha (mul_pos hs hx) (w.hit_map hs hh) (hd ▸ hn)
    rw [w.ordinate] at hk
    refine ⟨(div_lt_div_iff_of_pos_right w.hr).mp hk,?_⟩
    rw [hd,hd']
    exact fun h => mul_neg_of_pos_of_neg hs (hc h)
  constructor
  · rcases ht.2.lt_or_eq with h | h
    · exact h
    subst t
    obtain ⟨w,hw,_⟩ := p.both_reach hp hm.le
    exact ((main w).1.ne hw).elim
  obtain ⟨s,hs,rfl⟩ := p.exists_reach hp hm.le ht
  obtain ⟨w,_,_⟩ := p.both_reach hp hs.1
  exact (main w).2

end FourCycles.DoubleParams
