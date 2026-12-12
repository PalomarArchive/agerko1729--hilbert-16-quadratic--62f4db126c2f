module

public import FourCycles.SpeedOrder

@[expose] public section

/-!
# Lemma 5.12 on ascending sections

The derivative comparison uses nearby periodic paths obtained by
varying the horizontal coefficient. At the two turns the homogeneous
variation has vertical components of opposite signs. The continuation
therefore covers a strictly larger height interval.
-/

namespace FourCycles.Variation

open Set Filter Restoration
open scoped Topology

noncomputable section

variable {p : Params} {m n : Maps} {D : Family} {x y : ℝ} {β : ℝ → ℝ}

private lemma no_repeat {F : Field} {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : z T = z 0) (hd : ∀ s ∈ Icc 0 T, HasDerivAt z (F.eval (z s)) s)
    (he : ∀ s ∈ Icc (1/4:ℝ) (3/4), z (s*T) ≠ z 0) : ∀ s ∈ Ioo 0 T, z s ≠ z 0 := by
  intro s hs hh
  obtain ⟨f,hf,hper,hu,_⟩ := Field.extend_closed hT hz hd
  have hs' : Function.Periodic f s := by
    have he : f (0+s) = f 0 := by rw [zero_add,hu (Ioo_subset_Icc_self hs),hu ⟨le_rfl,hT.le⟩,hh]
    exact congrFun ((hf.shift s).unique hf (a := 0) he)
  let a := min s (T-s)
  have ha : 0 < a := lt_min hs.1 (sub_pos.mpr hs.2)
  have ha' : a ≤ T/2 := by
    have h₁ := min_le_left s (T-s)
    have h₂ := min_le_right s (T-s)
    unfold a
    linarith
  have hpr : Function.Periodic f a := by
    rcases le_total s (T-s) with hl|hr
    · simpa [a,min_eq_left hl] using hs'
    rw [show a = T-s from min_eq_right hr]
    intro t
    rw [←hs' (t+(T-s)),show t+(T-s)+s=t+T by ring,hper]
  have hmem : f 0 ∈ f '' Icc (T/4) (T/4+a) := by rw [hpr.image_Icc ha]; exact mem_range_self _
  obtain ⟨t,ht,ht'⟩ := hmem
  have ht'' : t/T ∈ Icc (1/4:ℝ) (3/4) := by
    rw [mem_Icc,le_div_iff₀ hT,div_le_iff₀ hT]
    constructor <;> linarith [ht.1,ht.2]
  have hi : t ∈ Icc 0 T := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply he _ ht''
  rw [div_mul_cancel₀ _ hT.ne',←hu hi,ht',hu ⟨le_rfl,hT.le⟩]

namespace Regular

variable {u : Input} (r : Regular m p D u)

include r in
theorem near_first (hno : ∀ t ∈ Ioo 0 (m.time u), m.run u t ≠ m.run u 0) :
    ∀ᶠ v in 𝓝 u, D v = 0 → ∀ t ∈ Ioo 0 (m.time v), m.run v t ≠ m.run v 0 := by
  have he : ∀ᶠ v in 𝓝 u, ∀ s ∈ Icc (1/4:ℝ) (3/4), m.run v (s*m.time v) ≠ m.run v 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have ht : s*m.time u ∈ Ioo 0 (m.time u) :=
      ⟨mul_pos (by linarith [hs.1]) r.period_pos,by nlinarith [hs.2,r.period_pos]⟩
    have hf : ContinuousAt (fun w : Input × ℝ => (w.2*m.time w.1,w.1)) (u,s) :=
      (continuousAt_snd.mul (r.dtime.continuousAt.comp_of_eq continuousAt_fst rfl)).prodMk
        continuousAt_fst
    have hg : ContinuousAt (fun w : Input × ℝ => ((0:ℝ),w.1)) (u,s) := by fun_prop
    have hh := (r.smooth _ (Ioo_subset_Icc_self ht)).continuousAt.comp_of_eq hf rfl
    have hi := (r.smooth 0 ⟨le_rfl,r.period_pos.le⟩).continuousAt.comp_of_eq hg rfl
    exact (hh.sub hi).eventually_ne (sub_ne_zero.mpr (hno _ ht)) |>.mono (fun _ h => sub_ne_zero.mp h)
  filter_upwards [r.eventually,he] with v hv he hz
  exact no_repeat hv.period_pos (hv.closed hz) (fun _ ht => hv.solution ht) he

end Regular

namespace Regular

variable (r : Regular m p D (point x 0)) {hz : D (point x 0) = 0} (v : Branch D x β)

include r v in
theorem variation_at {s : ℝ} (hs : s ∈ Icc 0 (m.time (point x 0))) :
    HasDerivAt (fun y => m.run (point y (β y)) s) (m.column (point x 0) radial s) x :=
  ((r.smooth s hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq x
    ((hasDerivAt_const x s).prodMk v.velocity) (by rw [v.start])

private lemma rises {f : ℝ → ℝ} {d : ℝ} (df : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => f y-f x)
    ((df.sub_const (f x)).deriv.symm ▸ hd) (by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
  rw [sign_pos (sub_pos.mpr (show x < y from hy')),sign_eq_one_iff] at hy
  exact sub_pos.mp hy

include r in
theorem orientation_at {s : ℝ} (hs : s ∈ Icc 0 (m.time (point x 0))) :
    (r.path hz).P s * (m.column (point x 0) radial s).2 -
      (r.path hz).Q s * (m.column (point x 0) radial s).1 < 0 := by
  have hd := r.homogeneous s hs
  rw [show p.vary (point x 0).2 = shift p 0 from vary_shift _ _] at hd
  have hv : 0 < m.weight p (point x 0) s := Real.exp_pos _
  exact neg_of_mul_neg_right (hd.symm ▸ neg_neg_of_pos r.orientation) hv.le

include v in
theorem tangent_pos (hu : Ascending (r.path hz))
    (hsec : ∀ᶠ y in 𝓝 x, (m.sec (point y (β y))).2 = p.A) : 0 < (m.tangent (point x 0)).1 := by
  have hs : (0:ℝ) ∈ Icc 0 (m.time (point x 0)) := ⟨le_rfl,r.period_pos.le⟩
  have hd := (r.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    x v.velocity (by rw [v.start])
  have hg := (hasFDerivAt_snd (𝕜 := ℝ) (p := m.sec (point x (β x)))).comp_hasDerivAt x hd
  have he : (m.tangent (point x 0)).2 = 0 :=
    hg.unique ((hasDerivAt_const x p.A).congr_of_eventuallyEq hsec)
  have ht := r.orientation_at (hz := hz) hs
  rw [show m.column (point x 0) radial 0 = m.tangent (point x 0) from r.initial radial,he] at ht
  exact pos_of_mul_pos_right (by linarith only [ht]) hu.pos.le

include v in
theorem starts_outward (hu : Ascending (r.path hz))
    (hsec : ∀ᶠ y in 𝓝 x, (m.sec (point y (β y))).2 = p.A) :
    ∀ᶠ y in 𝓝[>] x, ∀ (w : Regular m p D (point y (β y))) (hr : D (point y (β y)) = 0),
      Ascending (w.path hr) ∧ (r.path hz).x 0 < (w.path hr).x 0 := by
  have ht := r.tangent_pos v hu hsec
  have hd := r.variation_at v ⟨le_rfl,r.period_pos.le⟩
  have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := m.run (point x (β x)) 0)).comp_hasDerivAt x hd
  have he : 0 < (m.column (point x 0) radial 0).1 := by rw [r.initial]; exact ht
  have hv := v.at_zero.eventually (r.near_first hu.first)
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,hsec.filter_mono nhdsWithin_le_nhds,
    rises hg he] with y hv hh h₁ w hr
  have h₂ : (w.path hr).y 0 = p.A := by
    change (m.z (0,point y (β y))).2 = _
    rw [w.start.self_of_nhds,hh]
  have h₃ : (r.path hz).x 0 < (w.path hr).x 0 := by
    change (m.run (point x (β x)) 0).1 < (m.run (point y (β y)) 0).1 at h₁
    rwa [v.start] at h₁
  have hA : 0 < p.A := hu.starts ▸ (r.path hz).upper 0 ⟨le_rfl,r.period_pos.le⟩
  refine ⟨⟨h₂,hu.pos.trans ?_,hv hr⟩,h₃⟩
  rw [Exterior.Q_eq,Exterior.Q_eq,hu.starts,h₂]
  exact add_lt_add_left (mul_lt_mul_of_pos_right h₃ hA) _

include v in
theorem wider_turns (a : Lap (r.path hz)) :
    ∀ᶠ y in 𝓝[>] x, ∀ (w : Regular m p D (point y (β y))) (hr : D (point y (β y)) = 0)
      (c : Lap (w.path hr)), c.lo < a.lo ∧ a.hi < c.hi := by
  let f := fun (s y : ℝ) => (m.run (point y (β y)) s).2
  let d := fun s => (m.column (point x 0) radial s).2
  have df (s : ℝ) (hs : s ∈ Ioo 0 (r.path hz).T) : HasDerivAt (f s) (d s) x := by
    have hg := r.variation_at v (Ioo_subset_Icc_self hs)
    have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := m.run (point x (β x)) s)).comp_hasDerivAt x hg
    exact hh
  have he : 0 < d a.e := by
    have hg := r.orientation_at (hz := hz) (Ioo_subset_Icc_self a.ext)
    rw [a.turn_e,zero_mul,sub_zero] at hg
    exact pos_of_mul_neg_right hg a.top.le
  have hi : d a.i < 0 := by
    have hg := r.orientation_at (hz := hz) (Ioo_subset_Icc_self a.int)
    rw [a.turn_i,zero_mul,sub_zero] at hg
    exact neg_of_mul_neg_right hg a.bottom.le
  have hlim := v.at_zero.eventually (r.dtime.continuousAt.eventually (lt_mem_nhds a.ilt))
  filter_upwards [hlim.filter_mono nhdsWithin_le_nhds,rises (df _ a.ext) he,
    rises (df _ a.int).neg (neg_pos.mpr hi)] with y ht h₁ h₂ w hr c
  have hi' : (w.path hr).y a.i < a.lo := by
    have hh : f a.i y < f a.i x := neg_lt_neg_iff.mp h₂
    simp only [f,v.start] at hh
    exact hh
  have he' : a.hi < (w.path hr).y a.e := by
    simp only [f,v.start] at h₁
    exact h₁
  exact ⟨(c.range ⟨a.int.1.le,ht.le⟩).1.trans_lt hi',
    he'.trans_le (c.range ⟨a.epos.le,(a.order.trans ht).le⟩).2⟩

include v in
theorem outward (hp : p.admissible) (hu : Ascending (r.path hz))
    (hsec : ∀ᶠ y in 𝓝 x, (m.sec (point y (β y))).2 = p.A) :
    ∃ τ : ℝ → ℝ, Outward r hz β τ := by
  classical
  obtain ⟨a⟩ := hu.lap (by simpa using hp)
  let P := fun y t => ∀ (w : Regular m p D (point y (β y))) (hr : D (point y (β y)) = 0),
    Passages (w.path hr) t ∧ Nonempty (Turns (w.path hr) t) ∧ Faster (r.path hz) (w.path hr)
  have hv := v.at_zero.mono_left (nhdsWithin_le_nhds (s := Ioi x))
  have hp' := ((continuous_snd.tendsto (point x 0)).comp hv).eventually (p.vary_eventually hp)
  have he : ∀ᶠ y in 𝓝[>] x, ∃ t, P y t := by
    filter_upwards [hv.eventually r.eventually,v.roots.filter_mono nhdsWithin_le_nhds,hp',
      r.starts_outward v hu hsec,r.wider_turns v a] with y w hr hb hs ht
    change (p.vary (0,β y)).admissible at hb
    rw [vary_shift] at hb
    obtain ⟨h₁,h₂⟩ := hs w hr
    obtain ⟨c⟩ := h₁.lap hb
    obtain ⟨hl,hh⟩ := ht w hr c
    exact ⟨c.crossing,fun _ _ => ⟨c.passages,⟨c.turns⟩,a.faster c h₂ hl hh⟩⟩
  let τ := fun y => if y = x then a.crossing else if h : ∃ t, P y t then h.choose else 0
  refine ⟨τ,by simpa [τ] using a.passages,r.tangent_pos v hu hsec,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with y hy hxy
  change P y (τ y)
  rw [show τ y = hy.choose by simp [τ,hy,(show x < y from hxy).ne']]
  exact hy.choose_spec

theorem ordered {s : Regular n p D (point y 0)} {hw : D (point y 0) = 0}
    (hp : p.admissible) (hu : Ascending (r.path hz)) (hv : Ascending (s.path hw))
    (he : (r.path hz).x 0 < (s.path hw).x 0) :
    ∃ a b, Passages (r.path hz) a ∧ Passages (s.path hw) b ∧
      Nonempty (Turns (s.path hw) b) ∧ Faster (r.path hz) (s.path hw) := by
  have h₀ : (shift p 0).admissible := by simpa using hp
  obtain ⟨a⟩ := hu.lap h₀
  obtain ⟨b⟩ := hv.lap h₀
  exact ⟨a.crossing,b.crossing,a.passages,b.passages,⟨b.turns⟩,a.same_faster b he⟩

/-- Strict order of the ratios for any two neutral ascending returns. -/
theorem ratio_order {s : Regular n p D (point y 0)} {hw : D (point y 0) = 0}
    (hp : p.admissible) (hu : Ascending (r.path hz)) (hv : Ascending (s.path hw))
    (he : (r.path hz).x 0 < (s.path hw).x 0)
    (hx : deriv (slice D 0) x = 0) (hy : deriv (slice D 0) y = 0) : ratio D y < ratio D x := by
  obtain ⟨a,b,h₁,h₂,⟨ht⟩,hf⟩ := r.ordered hp hu hv he
  have h₀ : (shift p 0).admissible := by simpa using hp
  have hd := h₁.order h₂ h₀ h₀ hp ht hf (r.final_neutral hz hx) (s.final_neutral hw hy)
    (h₁.same_order h₂ hp he).le
  rw [r.path_S,s.path_S] at hd
  have rr : Regular m p D (x,0) := r
  have ss : Regular n p D (y,0) := s
  rw [(rr.neutral hp hz hx).2,(ss.neutral hp hw hy).2]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hd (coefficient_pos hp)) _

/-- Strictly negative slope at all contacts of order at least three. -/
theorem ratio_derivative (hp : p.admissible) (hu : Ascending (r.path hz))
    (hsec : ∀ᶠ v in 𝓝 (x,(0:ℝ)), (m.sec (point v.1 v.2)).2 = p.A)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    deriv (ratio D) x < 0 := by
  have w : Regular m p D (x,0) := r
  obtain ⟨β,v⟩ := w.branch hp hz hd
  have hv : Tendsto (fun y => (y,β y)) (𝓝 x) (𝓝 (x,0)) := by
    simpa [v.start] using (continuousAt_id.prodMk v.deriv.continuousAt).tendsto
  obtain ⟨τ,hτ⟩ := r.outward v hp hu (hv.eventually hsec)
  have h := hτ.falling v hp hd h₂
  rw [(w.slope v hp hd h₂).deriv] at h
  simpa using (div_lt_iff₀ (show 0 < κ p from coefficient_pos hp)).mp h

end Regular

/-- A single minimal upper return on the ascending section, allowing
the horizontal coordinate to be any smooth outward parameter. -/
structure OnSection (p : Params) (D : Family) (x : ℝ) where
  maps : Maps
  regular : Regular maps p D (point x 0)
  root : D (point x 0) = 0
  ascending : Ascending (regular.path root)
  horizontal : ∀ᶠ v in 𝓝 (x,(0:ℝ)), (maps.sec (point v.1 v.2)).2 = p.A

def OnSection.path (u : OnSection p D x) := u.regular.path u.root

/-- All neutral return germs may use separate parametrizations of
the section, provided their launch order is the physical one. -/
theorem moments_of_ascending {L R : ℝ} (hp : p.admissible)
    (S : ∀ x, Neutral (slice D 0) L R x → OnSection p D x)
    (ordered : ∀ x y hx hy, x < y → (S x hx).path.x 0 < (S y hy).path.x 0) :
    Moments D p L R := by
  apply GeometricOrder.moments _ hp
  refine ⟨fun x hx => ⟨(S x hx).maps,(S x hx).regular⟩,?_,?_⟩
  · intro x y hx hy hxy
    let u := S x hx
    let v := S y hy
    have he := ordered x y hx hy hxy
    obtain ⟨a,b,ha,hb,hc,hd⟩ := u.regular.ordered hp u.ascending v.ascending he
    exact ⟨u.maps,v.maps,u.regular,v.regular,a,b,ha,hb,hc,hd,he⟩
  · intro x hx _
    let u := S x hx.1
    have w : Regular u.maps p D (x,0) := u.regular
    obtain ⟨β,v⟩ := w.branch hp u.root hx.1.2
    have hv : Tendsto (fun y => (y,β y)) (𝓝 x) (𝓝 (x,0)) := by
      simpa [v.start] using (continuousAt_id.prodMk v.deriv.continuousAt).tendsto
    obtain ⟨τ,hτ⟩ := u.regular.outward v hp u.ascending (hv.eventually u.horizontal)
    exact ⟨u.maps,u.regular,β,τ,v,hτ⟩

end
end FourCycles.Variation
