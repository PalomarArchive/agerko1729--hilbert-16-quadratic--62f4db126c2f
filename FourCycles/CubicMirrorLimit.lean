module

public import FourCycles.CubicMirrorMoment

@[expose] public section

/-!
# The reflected rate near a non-neutral turn

The normalized polynomial moment eliminates the unknown model
scale from the first two terms of the rate. The remaining term
has the opposite sign to the transformed slope curvature.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter Closure
open scoped Topology

variable {M : ℝ → ℝ} {E u e n σ t : ℝ} {a : Arc M E} {q : ℝ → Moment.Data}

theorem Flight.below_one (h : Flight a.z a.T a.G u e n) : ∀ᶠ t in clock, a.z t < 1 := by
  filter_upwards [h.Y.lim.eventually (eventually_gt_nhds zero_lt_one)] with t ht
  unfold y at ht; nlinarith

theorem Flight.low (h : Flight a.z a.T a.G u e n) (hu : u < 2/9) :
    ∀ᶠ t in clock, a.z t < zStar t := by
  have hpos : 0 < j₀ u := by unfold j₀; linarith
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos,h.odd.lim.eventually (eventually_gt_nhds hpos),h.below_one]
    with t ht hj hu
  have hz := a.z_pos _ (Ioo_subset_Ioc_self ht)
  have hh := (div_pos_iff_of_pos_right (pow_pos ht.1 3)).mp hj
  exact (Strip.signs ht.1 hz.le hu).1.mp
    (div_pos hh (Strip.H_pos hz.le hu))

private theorem negative {a b : ℝ} (hb : 0 < b) : a/b < 0 ↔ a < 0 := by
  rw [div_lt_iff₀ hb,zero_mul]

private theorem signs {f : ℝ → ℝ} {c d g : ℝ} (h : Jet f c d g) (hc : c < 0 ∨ c = 0 ∧ d < 0) :
    ∀ᶠ t in clock, f t < 0 := by
  rcases hc with hc|⟨rfl,hd⟩
  · exact h.lim.eventually (eventually_lt_nhds hc)
  filter_upwards [pos,h.one.eventually (eventually_lt_nhds hd)] with t ht hg
  exact (negative (sq_pos_of_pos ht)).mp hg

theorem Flight.middle (h : Flight a.z a.T a.G u e n) (hu : 2/9 ≤ u) (he : e < 0) :
    Cap.active a ∈ clock := by
  have hj := signs h.odd (by
    rcases hu.eq_or_lt with rfl|hu
    · right; unfold j₀ j₁; constructor <;> linarith
    left; unfold j₀; linarith)
  have hb := signs h.first (by
    rcases hu.eq_or_lt with rfl|hu
    · right; unfold b₀ b₁; constructor <;> linarith
    left; unfold b₀; linarith)
  have hv := ((time2.mul h.odd.lim).add (h.symmetric.lim.mul h.X.lim)).eventually
    (eventually_gt_nhds (by norm_num : (0:ℝ)<0*j₀ u+1*(1/6)))
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos,hj,hb,hv,h.below_one] with t ht hj hb hv hu
  have hz := a.z_pos _ (Ioo_subset_Ioc_self ht)
  have hH := Strip.H_pos (t := t) hz.le hu
  have hi := Strip.signs ht.1 hz.le hu
  refine ⟨ht,hi.2.1.mp (div_neg_of_neg_of_pos ((negative (pow_pos ht.1 3)).mp hj) hH),
    hi.2.2.mp ?_,?_⟩
  · change 0 < J t (a.z t)/H t (a.z t)+a.z t
    have hh : sq t*j a.z t+H t (a.z t)*x a.z t = (J t (a.z t)+H t (a.z t)*a.z t)/t := by
      unfold sq j x; field_simp [ht.1.ne']
    rw [hh,div_pos_iff_of_pos_right ht.1] at hv
    rw [show J t (a.z t)/H t (a.z t)+a.z t = (J t (a.z t)+H t (a.z t)*a.z t)/H t (a.z t) by field_simp]
    exact div_pos hv hH
  have hh := (negative (pow_pos ht.1 3)).mp hb
  have hk := Strip.K_zero (t := t) hz hu
  have hy : 0 < 1-(a.z t)^2 := by nlinarith only [hz,hu]
  have hlt : B t (a.z t) (a.T t) < B t (a.z t) (zeroT t (a.z t)) := hh.trans_eq hk.symm
  unfold B Chart.K at hlt
  rw [div_lt_div_iff_of_pos_right (by positivity),sub_lt_sub_iff_right,
    mul_lt_mul_iff_of_pos_right (pow_pos hy 3)] at hlt
  exact hlt

def scaleAt (a : Arc M E) (t : ℝ) := size t (a.z t) (a.T t)
def Focus (a : Arc M E) (q : ℝ → Moment.Data) :=
  ∀ᶠ t in clock, ∃ m : Motion.Match (t,a.z t,a.T t), q t = Moment.sectionData m

theorem choose_focus (hl : ∀ t ∈ Ioo 0 (a.τ E), Reflected.AboveAffine t (a.z t) (a.T t))
    (hc : Cap.active a ∈ clock) : ∃ q, Focus a q := by
  classical
  let q := fun t => if h : Nonempty (Motion.Match (t,a.z t,a.T t)) then Moment.sectionData h.some
    else ⟨1,1,0,0,zero_lt_one,zero_lt_one,le_rfl,zero_le_one⟩
  refine ⟨q,?_⟩
  filter_upwards [hc] with t ht
  have hv := Cap.middle_mem ht.1.1 ((hl _ ht.1).location ht.1.1) ht.2
  have hh := ((Strip.allowed ht.1.1).mpr (Or.inr ⟨hv.1.2,hv.2⟩)).1.exists_match
  refine ⟨hh.some,?_⟩
  exact dif_pos hh

structure Row (a : Arc M E) (t : ℝ) (d : Moment.Data) : Prop where
  closed : d.Closed
  height : d.H = H t (a.z t)
  scale : d.A = scaleAt a t
  skew : d.b = t^3*total a.z a.T t
  shape : total a.z a.T t*d.y = b a.z a.T t
  balance : total a.z a.T t*(3-5*d.y) = slack a.z a.T t

theorem Focus.row (h : Focus a q) : ∀ᶠ t in clock, Row a t (q t) := by
  filter_upwards [pos,h] with t ht hm
  obtain ⟨m,hq⟩ := hm
  rw [hq]
  have he : (Moment.sectionData m).b = t^3*total a.z a.T t := total_eq ht
  refine ⟨Moment.closed m,rfl,m.size_eq.symm,he,?_,?_⟩
  · rw [b,eq_div_iff (pow_pos ht 3).ne']
    calc
      _ = (Moment.sectionData m).b*(Moment.sectionData m).y := by rw [he]; ring
      _ = _ := Moment.b_eq m
  apply mul_left_cancel₀ (pow_pos ht 3).ne'
  rw [←mul_assoc,←he,←slack_eq ht]
  exact Moment.slack m


theorem Focus.sign (h : Focus a q) (hc : Cap.active a ∈ clock)
    (hs : ∀ᶠ t in clock, 0 < σ*numerator a.z a.T t (q t).A) : ∀ᶠ t in clock, 0 < Cap.signed a σ t := by
  filter_upwards [h,hc,hs] with t hm ht hs
  obtain ⟨m,hq⟩ := hm
  let v := a.z t
  let T := a.T t
  have hp : 0 < v := m.c.z_pos
  have hu : v < 1 := m.c.z_lt_one
  have hA := m.c.a₀_pos
  have hr := ht.1.1
  have hj := (Strip.signs hr hp.le hu).2.1.mpr ht.2.1
  have hb : m.c.b < 0 := by
    have he := (negative m.H_pos).mp hj
    change Chart.J (Motion.E t) (Motion.M t) v < 0 at he
    rw [m.data.2.1] at he
    exact lt_of_not_ge (fun h => he.not_ge (mul_nonneg (mul_nonneg hA.le h) m.c.w.r_pos.le))
  have hd : 0 < 3*v-m.c.b := sub_pos.mpr (lt_trans hb (by positivity))
  have he : Motion.velocity (t,v,T) = (1-v^2)/2-2*v*((1-v^2)/(2*(3*v-m.c.b))) := by
    rw [Strip.velocity_eq,Strip.ratioForce_eq (x := (t,v,T)) m,(Strip.section_params (x := (t,v,T)) m).2]
  have hB : b a.z a.T t = m.c.a₀*m.c.b/t^3 := by unfold b B; rw [m.data.2.2]
  have hh : t^3*numerator a.z a.T t (q t).A =
      3*m.c.a₀*(3*v-m.c.b)*(deriv a.z t-Motion.velocity (t,v,T)) := by
    rw [hq,he,numerator,hB]
    simp only [weight,W,rate,x,y,sq,Moment.sectionData]
    change t^3*(9*(v/t)*((deriv a.z t-1/6)/t^2+(v/t)^2/6)*m.c.a₀-
      3*t^2*(m.c.a₀*m.c.b/t^3)*((deriv a.z t-1/6)/t^2+(v/t)^2/6)+(1-v^2)*(m.c.a₀*m.c.b/t^3)) = _
    have hd' : v*3-m.c.b ≠ 0 := by linarith
    field_simp [hd.ne',hd']; ring
  have hpos := mul_pos (pow_pos hr 3) hs
  rw [mul_left_comm,hh,mul_left_comm] at hpos
  exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos (by norm_num) hA) hd)).mp hpos

variable (h : Flight a.z a.T a.G u e n) (hu : 2/9 < u) (hm : Focus a q)

include h hm in
theorem Focus.height_limit : Tendsto (fun t => (q t).H) clock (𝓝 1) :=
  h.symmetric.lim.congr' (hm.row.mono (fun _ hr => hr.height.symm))

include h hm in
theorem Focus.skew_limit : Tendsto (fun t => (q t).b) clock (𝓝 0) := by
  have he := (time.pow 3).mul h.sum.lim
  simp only [zero_pow (by norm_num : 3 ≠ 0),zero_mul] at he
  exact he.congr' (hm.row.mono (fun _ hr => hr.skew.symm))

include hu in
private theorem mass_neg : mass u < 0 := by unfold mass; linarith

include h hu hm in
theorem Focus.shape_limit : Tendsto (fun t => (q t).y) clock (𝓝 (3/5)) := by
  have hn := (mass_neg hu).ne
  have hf := h.first.lim.div h.sum.lim hn
  have hh : b₀ u / mass u = 3/5 := by rw [div_eq_iff hn]; unfold b₀ mass; ring
  rw [hh] at hf
  apply hf.congr'
  filter_upwards [hm.row,h.sum.lim.eventually (eventually_ne_nhds hn)] with t hr ht
  exact (div_eq_iff ht).mpr (hr.shape.symm.trans (mul_comm _ _))

include h hu hm in
theorem Focus.regular (hf : Matched a.z a.T (a.fitted Cap.R) a.z (scaleAt a)) : Moment.Regular q := by
  have hδ := (hf.product h.turn.ratio h.turn.first).lim
  have hn := (mass_neg hu).ne
  have hs := (h.symmetric.lim.sub (hδ.div h.sum.lim hn))
  rw [zero_div,sub_zero] at hs
  have hA : Tendsto (fun t => (q t).A) clock (𝓝 1) := by
    apply hs.congr'
    filter_upwards [hm.row,h.sum.lim.eventually (eventually_ne_nhds hn)] with t hr ht
    rw [Pi.div_apply,mul_div_cancel_left₀ _ ht,δ,hr.scale]
    ring
  have hH := hm.height_limit h
  have hB := hm.skew_limit h
  refine ⟨?_,hA,hH,hB,hm.shape_limit h hu⟩
  have hi := Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2)
  filter_upwards [hm.row,hA.eventually hi,hH.eventually hi,
    hB.eventually (Ioo_mem_nhds (by norm_num : -(1/4:ℝ)<0) (by norm_num : (0:ℝ)<1/4))] with t hr hA hH hB
  exact ⟨⟨hr.closed,hA.2.le,hH.1.le,hH.2.le,abs_le.mpr ⟨hB.1.le,hB.2.le⟩⟩,hA.1.le⟩


variable (g : Moment.Regular q)

include h hm g in
theorem Focus.correction_limit :
    Tendsto (fun t => total a.z a.T t/sq t*((q t).U-8/175)) clock (𝓝 (correction u e)) := by
  have ht := h.sum.lim
  let f := fun t => total a.z a.T t/sq t
  have hB : Tendsto (fun t => f t*(q t).b^2) clock (𝓝 0) := by
    have he := (time.pow 4).mul (ht.pow 3)
    simp only [zero_pow (by norm_num : 4 ≠ 0),zero_mul] at he
    apply he.congr'
    filter_upwards [pos,hm.row] with t ht hr
    rw [hr.skew]
    unfold f sq
    field_simp
  have hH : Tendsto (fun t => f t*((q t).H-1)) clock (𝓝 (mass u*(-1/24))) := by
    apply (ht.mul h.even.lim).congr'
    filter_upwards [hm.row] with t hr
    rw [hr.height]
    unfold f Short.h; ring
  have hY : Tendsto (fun t => f t*((q t).y-3/5)^2) clock (𝓝 0) := by
    have he := (h.balance.one.div_const (-5)).mul (g.shape.sub_const (3/5))
    rw [sub_self,mul_zero] at he
    apply he.congr'
    filter_upwards [hm.row] with t hr
    rw [←hr.balance]
    unfold f; ring
  have hA : Tendsto (fun t => f t*((q t).H-(q t).A)) clock (𝓝 (s₁ u e/15/(8/175))) := by
    have he := ((h.balance.one.div_const 15).add (g.bounded.mul_zero hB)).div g.limit (by norm_num)
    rw [add_zero] at he
    apply he.congr'
    filter_upwards [pos,hm.row,g.range] with t ht hr hg
    have hu : 0 < (q t).U := lt_of_lt_of_le (by norm_num) hg.1.integrals.1
    simp only [Pi.div_apply]
    rw [←hr.balance,hr.closed.balance]
    unfold f sq; field_simp; ring
  have he := g.expansion hA hH hB hY
  rw [show (64/2625)*(s₁ u e/15/(8/175))-(8/175)*(mass u*(-1/24)) = correction u e by
    unfold correction; ring] at he
  exact he

include h hm g in
theorem Focus.rate_limit :
    Tendsto (fun t => (-15*total a.z a.T t*(q t).U)*numerator a.z a.T t (q t).A/(sq t)^2)
      clock (𝓝 (curvature u e n)) := by
  have hB := g.bounded.mul_zero time2
  have he := (h.combined.two.sub
    ((h.reference.one.const_mul 15).mul (hm.correction_limit h g))).add
    (((h.weighted.lim.const_mul 15).mul (h.sum.lim.pow 3)).mul hB)
  simp only [add_sub_cancel_right,mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards [pos,hm.row] with t ht hr
  rw [←hr.balance,hr.closed.balance,hr.skew,hr.height]
  unfold upper numerator sq
  field_simp; ring

include h hu in
theorem Flight.launch (he : e < 0) (hs : 0 < σ*curvature u e n)
    (hl : ∀ t ∈ Ioo 0 (a.τ E), Reflected.AboveAffine t (a.z t) (a.T t)) :
    Reflected.Launch a σ ∧ Cap.active a ∈ clock := by
  have hc := h.middle hu.le he
  obtain ⟨q,hq⟩ := choose_focus hl hc
  have g := hq.regular h hu (middle_fit hl hc)
  have hi := ((hq.rate_limit h g).const_mul σ).eventually (eventually_gt_nhds hs)
  refine ⟨h.turn.middle_launch hl hc (hq.sign hc ?_),hc⟩
  filter_upwards [pos,hi,g.range,h.sum.lim.eventually (eventually_lt_nhds (mass_neg hu))]
    with t ht hi hg hh
  have hU : 0 < (q t).U := lt_of_lt_of_le (by norm_num) hg.1.integrals.1
  have hneg := mul_pos (mul_pos_of_neg_of_neg (by norm_num : (-15:ℝ)<0) hh) hU
  rw [←mul_div_assoc,div_pos_iff_of_pos_right (sq_pos_of_pos (sq_pos_of_pos ht)),mul_left_comm] at hi
  exact (mul_pos_iff_of_pos_left hneg).mp hi

end FourCycles.Cubic.Short
