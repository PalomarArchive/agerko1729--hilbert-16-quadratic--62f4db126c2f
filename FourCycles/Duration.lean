module

public import FourCycles.Ordinary

@[expose] public section

/-!
# Two duration criteria (Lemma 3.2)

These results apply to matched excursions with ordinary turns. Elapsed time
is computed on the two legs from the section. In the secant case the
motion between the two passages at the switch satisfies the damped
equation. In the dilation case no trajectory in elapsed time is used.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Excursion

def stretch (c k x : ℝ) : ℝ := c + k * (x - c)

lemma stretch_deriv (c k x : ℝ) : HasDerivAt (stretch c k) k x := by
  convert! (((hasDerivAt_id' x).sub_const c).const_mul k).const_add c using 1
  ring

lemma stretch_mono {c k : ℝ} (hk : 0 < k) : StrictMono (stretch c k) := by
  intro x y hxy
  unfold stretch
  gcongr

@[simp] lemma stretch_self (c k : ℝ) : stretch c k c = c := by simp [stretch]

/-- Scale both height and speed above a section. The elapsed-time
increment is unchanged. -/
def Leg.dilate {c b h k ε : ℝ} {W : ℝ → ℝ}
    (v : Leg c b ε W) (hk : 0 < k) (he : stretch c k h = b) :
    Leg c h ε (fun x => W (stretch c k x) / k) := by
  have hm := stretch_mono (c := c) hk
  have hi : MapsTo (stretch c k) (Icc c h) (Icc c b) := fun x hx =>
    ⟨by simpa using hm.monotone hx.1, by simpa [he] using hm.monotone hx.2⟩
  have ho : MapsTo (stretch c k) (Ioo c h) (Ioo c b) := fun x hx =>
    ⟨by simpa using hm hx.1, by simpa [he] using hm hx.2⟩
  have cont : ContinuousOn (stretch c k) (Icc c h) :=
    fun x _ => (stretch_deriv c k x).continuousAt.continuousWithinAt
  refine ⟨fun x => v.speed (stretch c k x) / k, fun x => v.clock (stretch c k x),
    (v.cont.comp cont hi).div_const _, v.ctime.comp cont hi,
    fun x hx => div_pos (v.pos _ (ho hx)) hk, ?_, ?_⟩
  · intro x hx
    have hd := ((v.energy _ (ho hx)).comp x (stretch_deriv c k x)).div_const (k ^ 2)
    convert! hd using 1
    · ext y
      dsimp
      ring
    · field_simp
  · intro x hx
    convert! (v.time _ (ho hx)).comp x (stretch_deriv c k x) using 1
    have hp := v.pos _ (ho hx)
    field_simp

theorem Leg.dilated_longer {c b h k ε : ℝ} {W V : ℝ → ℝ}
    (v : Leg c b ε W) (w : Leg c h ε V)
    (hh : c < h) (hk : 0 < k) (he : stretch c k h = b) (hε : -1 ≤ ε)
    (hr : v.speed b = 0) (hf : ∀ x ∈ Ioo c h, W (stretch c k x) / k < V x) :
    w.clock h - w.clock c < v.clock b - v.clock c := by
  let u := v.dilate hk he
  have hz : u.speed h = 0 := by
    change v.speed (stretch c k h) / k = 0
    rw [he, hr, zero_div]
  have ht := u.time_longer w hh (u.compare_before w hε hz hf)
  change w.clock h - w.clock c < v.clock (stretch c k h) - v.clock (stretch c k c) at ht
  rwa [he, stretch_self] at ht

theorem Flight.Switch.dilation {W V : ℝ → ℝ} {v : Flight W} {w : Flight V}
    (s : v.Switch w) (hm : v.Match w)
    (hr : ∀ x y, s.c < x → x < y → y ≤ v.h → W y / (y - s.c) < W x / (x - s.c)) :
    w.duration < v.duration := by
  let k := (v.h - s.c) / (w.h - s.c)
  have hl := s.higher hm
  have hr' := sub_pos.mpr s.right
  have hk : 1 < k := (lt_div_iff₀ hr').mpr (by linarith)
  have he : stretch s.c k w.h = v.h := by
    unfold stretch k
    rw [div_mul_cancel₀ _ hr'.ne']
    ring
  have hf (x : ℝ) (hx : x ∈ Ioo s.c w.h) : W (stretch s.c k x) / k < V x := by
    have hx' : x < stretch s.c k x := by unfold stretch; nlinarith [hx.1]
    have hhi := (stretch_mono (c := s.c) (by positivity : 0 < k)) hx.2
    rw [he] at hhi
    have hu := hr x _ hx.1 hx' hhi.le
    rw [show stretch s.c k x - s.c = k * (x - s.c) by unfold stretch; ring, ← div_div,
      div_lt_div_iff_of_pos_right (sub_pos.mpr hx.1)] at hu
    exact hu.trans (s.after x ⟨hx.1, le_min (hx.2.trans hl).le hx.2.le⟩)
  have hp := (v.p.restrict s.pos.le le_rfl).dilated_longer (w.p.restrict s.pos.le le_rfl)
    s.right (by positivity) he le_rfl v.p_rest hf
  have hn := (v.n.restrict s.pos.le le_rfl).dilated_longer (w.n.restrict s.pos.le le_rfl)
    s.right (by positivity) he (by norm_num) v.n_rest hf
  dsimp only [Leg.restrict] at hp hn
  obtain ⟨h₁, h₂⟩ := s.initial_times hm
  unfold Flight.duration
  linarith

/-- A strict positive hump is impossible when the conjugated
acceleration is positive at every positive point. -/
theorem no_positive_hump {f g : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hd' : ∀ x ∈ Ioo a b, 0 < f x → 0 < deriv g x) : f u ≤ 0 := by
  by_contra! hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu⟩ hf
  have hp := hpos.trans_le (hmax hu)
  have hm' : m ∈ Ioo a b := ⟨hm.1.lt_of_ne (by rintro rfl; exact ha.not_gt hp),
    hm.2.lt_of_ne (by rintro rfl; exact hb.not_gt hp)⟩
  have hl : IsLocalMax f m := hmax.isLocalMax (Icc_mem_nhds hm'.1 hm'.2)
  have hg := hl.hasDerivAt_eq_zero (hd m hm')
  have hev := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd' m hm' hp) hg
  have hs : ∀ᶠ x : ℝ in 𝓝[>] m, x < b ∧ 0 < g x := by
    filter_upwards [Ioo_mem_nhdsGT hm'.2, hev.filter_mono nhdsWithin_le_nhds] with x hx hy
    rw [sign_pos (sub_pos.mpr hx.1), sign_eq_one_iff] at hy
    exact ⟨hx.2, hy⟩
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  have hr' := (hsub ⟨hr, le_rfl⟩).1
  have hm₁ := rises hr (hf.mono (Icc_subset_Icc hm.1 hr'.le)) (by
    intro x hx
    rw [(hd x ⟨hm'.1.trans hx.1, hx.2.trans hr'⟩).deriv]
    exact (hsub ⟨hx.1, hx.2.le⟩).2)
  exact (hmax ⟨(hm'.1.trans hr).le, hr'.le⟩).not_gt hm₁

/-- Maximum principle after the substitution y(s)=exp(s/2) f(s). -/
theorem damped_maximum {f g q : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hd' : ∀ x ∈ Ioo a b, HasDerivAt g (q x - g x) x)
    (hq : ∀ x ∈ Ioo a b, 0 < f x → 0 < f x / 4 + q x) : f u ≤ 0 := by
  let E := fun x : ℝ => Real.exp (x / 2)
  have he (x : ℝ) : HasDerivAt E (E x / 2) x := by
    convert! ((hasDerivAt_id' x).div_const 2).exp using 1
    dsimp [E]
    ring
  have hp (x : ℝ) : 0 < E x := Real.exp_pos _
  let F := fun x => E x * f x
  let G := fun x => E x * (g x + f x / 2)
  have h₁ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (G x) x := by
    convert! (he x).mul (hd x hx) using 1
    dsimp [G]
    ring
  have h₂ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt G (E x * (f x / 4 + q x)) x := by
    convert! (he x).mul ((hd' x hx).add ((hd x hx).div_const 2)) using 1
    dsimp
    ring
  have hc : ContinuousOn F (Icc a b) :=
    (show ContinuousOn E (Icc a b) from fun x _ =>
      (he x).continuousAt.continuousWithinAt).mul hf
  have hh := no_positive_hump hu hc (mul_nonpos_of_nonneg_of_nonpos (hp a).le ha)
    (mul_nonpos_of_nonneg_of_nonpos (hp b).le hb) h₁ (by
      intro x hx hpos
      rw [(h₂ x hx).deriv]
      exact mul_pos (hp x) (hq x hx (pos_of_mul_pos_right hpos (hp x).le)))
  exact nonpos_of_mul_nonpos_right hh (hp u)

theorem Leg.clock_incr {a b ε : ℝ} {W : ℝ → ℝ} (v : Leg a b ε W) :
    StrictMonoOn v.clock (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) v.ctime ?_
  rw [interior_Icc]
  exact fun t ht => (v.time t ht).deriv.symm ▸ one_div_pos.mpr (v.pos t ht)

/-- The elapsed-time motion of an ordinary unit-damping flight. -/
structure Motion {W : ℝ → ℝ} (v : Flight W) where
  x : ℝ → ℝ
  vel : ℝ → ℝ
  cont : ContinuousOn x (Icc 0 v.duration)
  out : ∀ y ∈ Icc 0 v.h, x (v.p.clock y) = y
  back : ∀ y ∈ Icc 0 v.h, x (v.duration - v.n.clock y) = y
  dx : ∀ s ∈ Ioo 0 v.duration, HasDerivAt x (vel s) s
  dv : ∀ s ∈ Ioo 0 v.duration, HasDerivAt vel (-vel s - W (x s)) s

namespace Motion
variable {W : ℝ → ℝ} {v : Flight W}

theorem above (X : Motion v) {c s : ℝ} (hc : c ∈ Ioo 0 v.h)
    (hs : s ∈ Ioo (v.p.clock c) (v.duration - v.n.clock c)) :
    X.x s ∈ Ioc c v.h := by
  have hsub : Icc c v.h ⊆ Icc 0 v.h := Icc_subset_Icc_left hc.1.le
  rcases le_total s (v.p.clock v.h) with hl | hr
  · obtain ⟨y, hy, h⟩ := intermediate_value_Icc hc.2.le (v.p.ctime.mono hsub) ⟨hs.1.le, hl⟩
    rw [← h, X.out y (hsub hy)]
    exact ⟨hy.1.lt_of_ne (fun he => hs.1.ne ((congrArg v.p.clock he).trans h)), hy.2⟩
  · have hl : v.duration - s ∈ Icc (v.n.clock c) (v.n.clock v.h) :=
      ⟨by linarith only [hs.2], by unfold Flight.duration; linarith⟩
    obtain ⟨y, hy, h⟩ := intermediate_value_Icc hc.2.le (v.n.ctime.mono hsub) hl
    rw [show s = v.duration - v.n.clock y by linarith only [h], X.back y (hsub hy)]
    refine ⟨hy.1.lt_of_ne ?_, hy.2⟩
    intro he
    rw [← he] at h
    linarith only [h, hs.2]

end Motion

theorem Flight.time_bounds {W : ℝ → ℝ} (v : Flight W) {c : ℝ} (hc : c ∈ Ioo 0 v.h) :
    0 < v.p.clock c ∧ v.p.clock c < v.p.clock v.h ∧
      v.p.clock v.h < v.duration - v.n.clock c ∧ v.duration - v.n.clock c < v.duration := by
  have h₀ : 0 ∈ Icc 0 v.h := ⟨le_rfl, v.h_pos.le⟩
  have hc' : c ∈ Icc 0 v.h := ⟨hc.1.le, hc.2.le⟩
  have hh : v.h ∈ Icc 0 v.h := ⟨v.h_pos.le, le_rfl⟩
  have hp := v.p.clock_incr h₀ hc' hc.1
  have hn := v.n.clock_incr h₀ hc' hc.1
  rw [v.p_zero] at hp
  rw [v.n_zero] at hn
  exact ⟨hp, v.p.clock_incr hc' hh hc.2,
    by unfold Flight.duration; linarith only [v.n.clock_incr hc' hh hc.2],
    by linarith only [hn]⟩

/-- The secant criterion for ordinary excursions. A non-strict secant
bound suffices because the post-switch force inequality is strict. -/
theorem Flight.Switch.secant {W V : ℝ → ℝ} {v : Flight W} {w : Flight V}
    (s : v.Switch w) (hm : v.Match w) (X : Motion v) (Y : Motion w)
    (hr : ∀ x y, s.c < x → x < y → y ≤ v.h → W y - W x ≤ (y - x) / 4) :
    w.duration < v.duration := by
  by_contra! h
  have hhigh := s.higher hm
  have hc : s.c ∈ Ioo 0 v.h := ⟨s.pos, s.left⟩
  have hc' : s.c ∈ Ioo 0 w.h := ⟨s.pos, s.right⟩
  obtain ⟨hp, hn⟩ := s.initial_times hm
  obtain ⟨hp₀, htp, htn, hn₀⟩ := v.time_bounds hc
  let a := v.p.clock s.c
  let b := v.duration - v.n.clock s.c
  have hab : a < b := htp.trans htn
  have hw : Icc a b ⊆ Ioo (w.p.clock s.c) (w.duration - w.n.clock s.c) :=
    fun t ht => ⟨hp.trans_le ht.1, ht.2.trans_lt (by dsimp [b]; linarith)⟩
  have hv : Icc a b ⊆ Ioo 0 v.duration :=
    fun t ht => ⟨hp₀.trans_le ht.1, ht.2.trans_lt hn₀⟩
  have hi : Icc a b ⊆ Ioo 0 w.duration :=
    fun t ht => ⟨(hv ht).1, (hv ht).2.trans_le h⟩
  have ha : X.x a - Y.x a ≤ 0 := by
    have h₁ := (Y.above hc' (hw (left_mem_Icc.mpr hab.le))).1
    have h₂ : X.x a = s.c := X.out _ (Ioo_subset_Icc_self hc)
    linarith
  have hb : X.x b - Y.x b ≤ 0 := by
    have h₁ := (Y.above hc' (hw (right_mem_Icc.mpr hab.le))).1
    have h₂ : X.x b = s.c := X.back _ (Ioo_subset_Icc_self hc)
    linarith
  have hturn : v.p.clock v.h ∈ Icc a b := ⟨htp.le, htn.le⟩
  have hh := damped_maximum (f := fun t => X.x t - Y.x t) (g := fun t => X.vel t - Y.vel t)
    (q := fun t => V (Y.x t) - W (X.x t)) hturn
    ((X.cont.mono (hv.trans Ioo_subset_Icc_self)).sub (Y.cont.mono (hi.trans Ioo_subset_Icc_self)))
    ha hb (by
      intro t ht
      exact (X.dx t (hv (Ioo_subset_Icc_self ht))).sub (Y.dx t (hi (Ioo_subset_Icc_self ht)))) (by
      intro t ht
      convert! (X.dv t (hv (Ioo_subset_Icc_self ht))).sub (Y.dv t (hi (Ioo_subset_Icc_self ht))) using 1
      ring) (by
      intro t ht hpos
      have hx := X.above hc ht
      have hy := Y.above hc' (hw (Ioo_subset_Icc_self ht))
      have hxy : Y.x t < X.x t := sub_pos.mp hpos
      have hgap := s.after _ ⟨hy.1, le_min (hxy.le.trans hx.2) hy.2⟩
      linarith only [hr _ _ hy.1 hxy hx.2, hgap])
  have hx := X.out v.h (right_mem_Icc.mpr v.h_pos.le)
  have hy := (Y.above hc' (hw hturn)).2
  linarith

end FourCycles.Excursion
