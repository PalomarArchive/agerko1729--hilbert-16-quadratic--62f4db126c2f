module

public import FourCycles.Motion
public import FourCycles.FlightSlope
public import FourCycles.DoubleGraph

@[expose] public section

/-!
# Duration comparison at an equal-speed cut (§§3 and 6)

Inverting the clocks gives two open pieces of a unit-damping motion.
At their join the speed may jump downwards. Subtracting this motion
from the motion of the resting side gives a nonnegative jump. The
local maximum principle therefore works even for an unbounded force
at a turn or a nonzero speed at a cut.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace FourCycles.Excursion
open DoubleParams (Pullback)

private structure Piece (X W : ℝ → ℝ) (s t : ℝ) where
  v : ℝ → ℝ
  cont : ContinuousOn v (Icc s t)
  dx : ∀ x ∈ Ioo s t, HasDerivAt X (v x) x
  dv : ∀ x ∈ Ioo s t, HasDerivAt v (-v x - W (X x)) x

private def Piece.restrict {X W : ℝ → ℝ} {s t a b : ℝ}
    (u : Piece X W s t) (ha : s ≤ a) (hb : b ≤ t) : Piece X W a b where
  v := u.v
  cont := u.cont.mono (Icc_subset_Icc ha hb)
  dx := fun x hx => u.dx x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  dv := fun x hx => u.dv x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩

private def E (x : ℝ) := Real.exp (x/2)

private theorem Ed (x : ℝ) : HasDerivAt E (E x/2) x := by
  refine ((hasDerivAt_id' x).div_const 2).exp.congr_deriv ?_
  unfold E; ring

variable {X Y W V : ℝ → ℝ} {s t : ℝ}

private theorem end_signs (P : Piece X W s t) (Q : Piece Y V s t) (hst : s < t)
    (hf : ContinuousOn (X-Y) (Icc s t))
    (hq : ∀ x ∈ Ioo s t, 0 < (X x-Y x)/4+V (Y x)-W (X x)) :
    (E s*(X s-Y s) ≤ E t*(X t-Y t) → 0 < (X t-Y t)/2+P.v t-Q.v t) ∧
    (E t*(X t-Y t) ≤ E s*(X s-Y s) → (X s-Y s)/2+P.v s-Q.v s < 0) := by
  let A := fun x => E x*(X x-Y x)
  let B := fun x => E x*((X x-Y x)/2+P.v x-Q.v x)
  have hE : ContinuousOn E (Icc s t) := fun x _ => (Ed x).continuousAt.continuousWithinAt
  have hA : ContinuousOn A (Icc s t) := hE.mul hf
  have hB : ContinuousOn B (Icc s t) := hE.mul (((hf.div_const 2).add P.cont).sub Q.cont)
  have hd (x : ℝ) (hx : x ∈ Ioo s t) : HasDerivAt A (B x) x := by
    refine ((Ed x).mul ((P.dx x hx).sub (Q.dx x hx))).congr_deriv ?_
    dsimp [B]; ring
  have hdb (x : ℝ) (hx : x ∈ Ioo s t) :
      HasDerivAt B (E x*((X x-Y x)/4+V (Y x)-W (X x))) x := by
    refine ((Ed x).mul (((((P.dx x hx).sub (Q.dx x hx)).div_const 2).add
      (P.dv x hx)).sub (Q.dv x hx))).congr_deriv ?_
    dsimp; ring
  have hm : StrictMonoOn B (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hB
    rw [interior_Icc]
    exact fun x hx => (hdb x hx).deriv.symm ▸ mul_pos (Real.exp_pos _) (hq x hx)
  constructor
  · intro ha
    by_contra! hn
    have ht : B t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    have hs : StrictAntiOn A (Icc s t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hA
      rw [interior_Icc]
      intro x hx
      rw [(hd x hx).deriv]
      exact (hm ⟨hx.1.le,hx.2.le⟩ ⟨hst.le,le_rfl⟩ hx.2).trans_le ht
    exact (hs ⟨le_rfl,hst.le⟩ ⟨hst.le,le_rfl⟩ hst).not_ge ha
  · intro ha
    by_contra! hn
    have hs : 0 ≤ B s := mul_nonneg (Real.exp_pos _).le hn
    have ht := rises hst hA (fun x hx => (hd x hx).deriv.symm ▸
      hs.trans_lt (hm ⟨le_rfl,hst.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1))
    exact ht.not_ge ha

/-- A return leg may be joined to the outgoing leg at a cut. -/
structure CutFlight (W : ℝ → ℝ) where
  h : ℝ
  h_pos : 0 < h
  p : Leg 0 h (-1) W
  n : Leg 0 h 1 W
  p_zero : p.clock 0 = 0
  n_zero : n.clock 0 = 0

namespace CutFlight

variable (v : CutFlight W)

def duration := v.p.clock v.h + v.n.clock v.h

theorem time_bounds {c : ℝ} (hc : c ∈ Ioo 0 v.h) :
    0 < v.p.clock c ∧ v.p.clock c < v.p.clock v.h ∧
      v.p.clock v.h < v.duration - v.n.clock c ∧ v.duration - v.n.clock c < v.duration := by
  have h₀ : 0 ∈ Icc 0 v.h := ⟨le_rfl,v.h_pos.le⟩
  have hc' : c ∈ Icc 0 v.h := ⟨hc.1.le,hc.2.le⟩
  have hh : v.h ∈ Icc 0 v.h := ⟨v.h_pos.le,le_rfl⟩
  have hp := v.p.clock_incr h₀ hc' hc.1
  have hn := v.n.clock_incr h₀ hc' hc.1
  rw [v.p_zero] at hp
  rw [v.n_zero] at hn
  exact ⟨hp,v.p.clock_incr hc' hh hc.2,
    by unfold duration; linarith only [v.n.clock_incr hc' hh hc.2], by linarith only [hn]⟩

private structure Walk where
  x : ℝ → ℝ
  cont : ContinuousOn x (Icc 0 v.duration)
  out : ∀ y ∈ Icc 0 v.h, x (v.p.clock y) = y
  back : ∀ y ∈ Icc 0 v.h, x (v.duration-v.n.clock y) = y
  lt : ∀ t ∈ Ioo 0 v.duration, t ≠ v.p.clock v.h → x t < v.h
  up : Piece x W 0 (v.p.clock v.h)
  down : Piece x W (v.p.clock v.h) v.duration
  jump : up.v (v.p.clock v.h) - down.v (v.p.clock v.h) = v.p.speed v.h + v.n.speed v.h

private theorem invert {h T ε : ℝ} (v : Leg 0 h ε W) (i : Pullback v.clock 0 h 0 T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt i.x (v.speed (i.x t)) t ∧
      HasDerivAt (v.speed ∘ i.x) (ε*v.speed (i.x t)-W (i.x t)) t := by
  have hx := i.interior ht
  have hp := v.pos _ hx
  have hi := i.deriv ht (v.time _ hx) (one_div_ne_zero hp.ne')
  simp only [one_div,inv_inv] at hi
  exact ⟨hi,by simpa only [div_mul_cancel₀ _ hp.ne'] using (v.speed_deriv hx).comp t hi⟩

private theorem walk_exists : Nonempty v.Walk := by
  let c := v.p.clock v.h
  let b := v.duration
  let f := fun t => b-t
  have hi₀ : 0 ∈ Icc 0 v.h := ⟨le_rfl,v.h_pos.le⟩
  have hi₁ : v.h ∈ Icc 0 v.h := ⟨v.h_pos.le,le_rfl⟩
  have hc : 0 < c := by simpa only [v.p_zero] using v.p.clock_incr hi₀ hi₁ v.h_pos
  have hn : 0 < v.n.clock v.h := by simpa only [v.n_zero] using v.n.clock_incr hi₀ hi₁ v.h_pos
  have hb : c < b := by unfold b c duration; linarith
  have he : f c = v.n.clock v.h := by unfold f b c duration; ring
  have hf (t : ℝ) : HasDerivAt f (-1) t := (hasDerivAt_id' t).const_sub b
  have hm : MapsTo f (Icc c b) (Icc 0 (v.n.clock v.h)) := by
    intro t ht
    rw [← he]
    exact ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 b⟩
  have hm' : MapsTo f (Ioo c b) (Ioo 0 (v.n.clock v.h)) := by
    intro t ht
    rw [← he]
    exact ⟨sub_pos.mpr ht.2,sub_lt_sub_left ht.1 b⟩
  obtain ⟨i⟩ := Pullback.of_mono v.h_pos.le v.p.ctime v.p.clock_incr v.p_zero rfl
  obtain ⟨j⟩ := Pullback.of_mono v.h_pos.le v.n.ctime v.n.clock_incr v.n_zero rfl
  let X := fun t => if t ≤ c then i.x t else j.x (f t)
  have hix : i.x c = v.h := i.left _ hi₁
  have hjx : j.x (f c) = v.h := by rw [he,j.left _ hi₁]
  have hxl (t : ℝ) (ht : t ≤ c) : X t = i.x t := ite_eq_left ht
  have hxr (t : ℝ) (ht : c ≤ t) : X t = j.x (f t) := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hxl _ le_rfl,hix,hjx]
    · exact ite_eq_right ht.not_ge
  have hfcont : ContinuousOn f (Icc c b) := fun t _ => (hf t).continuousAt.continuousWithinAt
  have hxcont : ContinuousOn X (Icc 0 b) := by
    rw [← Icc_union_Icc_eq_Icc hc.le hb.le]
    exact (i.cont.congr fun t ht => hxl t ht.2).union_of_isClosed
      ((j.cont.comp hfcont hm).congr fun t ht => hxr t ht.1) isClosed_Icc isClosed_Icc
  let P : Piece X W 0 c :=
    { v := v.p.speed ∘ i.x
      cont := v.p.cont.comp i.cont i.closed
      dx := fun t ht => (invert v.p i ht).1.congr_of_eventuallyEq
        ((eventually_lt_nhds ht.2).mono (fun u hu => hxl u hu.le))
      dv := fun t ht => by
        rw [hxl t ht.2.le]
        simpa only [neg_one_mul,Function.comp_apply] using (invert v.p i ht).2 }
  let N : Piece X W c b :=
    { v := -((v.n.speed ∘ j.x) ∘ f)
      cont := ((v.n.cont.comp j.cont j.closed).comp hfcont hm).neg
      dx := fun t ht => by
        have hd := ((invert v.n j (hm' ht)).1.comp t (hf t)).congr_of_eventuallyEq
          ((eventually_gt_nhds ht.1).mono (fun u hu => hxr u hu.le))
        simpa only [mul_neg_one,Pi.neg_apply,Function.comp_apply] using hd
      dv := fun t ht => by
        rw [hxr t ht.1.le]
        simpa only [one_mul,mul_neg_one,neg_neg,Pi.neg_apply,Function.comp_apply] using
          ((invert v.n j (hm' ht)).2.comp t (hf t)).neg }
  refine ⟨⟨X,hxcont,?_,?_,?_,P,N,?_⟩⟩
  · intro y hy
    rw [hxl _ (v.p.clock_incr.monotoneOn hy hi₁ hy.2),i.left y hy]
  · intro y hy
    have ht : c ≤ v.duration-v.n.clock y := by
      have := v.n.clock_incr.monotoneOn hy hi₁ hy.2
      unfold c duration
      linarith
    rw [hxr _ ht,show f (v.duration-v.n.clock y) = v.n.clock y by unfold f b; ring,j.left y hy]
  · intro t ht hne
    rcases hne.lt_or_gt with h | h
    · rw [hxl t h.le]; exact (i.interior ⟨ht.1,h⟩).2
    · rw [hxr t h.le]; exact (j.interior (hm' ⟨h,ht.2⟩)).2
  · change v.p.speed (i.x c)- -v.n.speed (j.x (f c)) = _
    rw [hix,hjx,sub_neg_eq_add]

variable {v}

private theorem Walk.above (M : v.Walk) {c s : ℝ} (hc : c ∈ Ioo 0 v.h)
    (hs : s ∈ Ioo (v.p.clock c) (v.duration - v.n.clock c)) :
    M.x s ∈ Ioc c v.h := by
  have hsub : Icc c v.h ⊆ Icc 0 v.h := Icc_subset_Icc_left hc.1.le
  rcases le_total s (v.p.clock v.h) with hl | hr
  · obtain ⟨y,hy,h⟩ := intermediate_value_Icc hc.2.le (v.p.ctime.mono hsub) ⟨hs.1.le,hl⟩
    rw [← h,M.out y (hsub hy)]
    exact ⟨hy.1.lt_of_ne (fun he => hs.1.ne ((congrArg v.p.clock he).trans h)),hy.2⟩
  · have hl : v.duration - s ∈ Icc (v.n.clock c) (v.n.clock v.h) :=
      ⟨by linarith only [hs.2],by unfold duration; linarith⟩
    obtain ⟨y,hy,h⟩ := intermediate_value_Icc hc.2.le (v.n.ctime.mono hsub) hl
    rw [show s = v.duration-v.n.clock y by linarith only [h],M.back y (hsub hy)]
    refine ⟨hy.1.lt_of_ne ?_,hy.2⟩
    intro he
    rw [← he] at h
    linarith only [h,hs.2]

private theorem Walk.near (M : v.Walk) {t : ℝ} (ht : t ∈ Ioo 0 v.duration) :
    ∃ a < t, ∃ b > t, ∃ (P : Piece M.x W a t) (Q : Piece M.x W t b),
      (∀ x ∈ Ioo a t, M.x x < v.h) ∧ (∀ x ∈ Ioo t b, M.x x < v.h) ∧
      (P.v t = Q.v t ∨ P.v t-Q.v t = v.p.speed v.h+v.n.speed v.h) := by
  let c := v.p.clock v.h
  have hp : 0 < c := by
    simpa only [v.p_zero] using v.p.clock_incr ⟨le_rfl,v.h_pos.le⟩ ⟨v.h_pos.le,le_rfl⟩ v.h_pos
  have hn : 0 < v.n.clock v.h := by
    simpa only [v.n_zero] using v.n.clock_incr ⟨le_rfl,v.h_pos.le⟩ ⟨v.h_pos.le,le_rfl⟩ v.h_pos
  have he : c < v.duration := lt_add_of_pos_right _ hn
  have hl : ∀ x ∈ Ioo 0 c, M.x x < v.h := fun x hx =>
    M.lt x ⟨hx.1,hx.2.trans he⟩ hx.2.ne
  have hr : ∀ x ∈ Ioo c v.duration, M.x x < v.h := fun x hx =>
    M.lt x ⟨hp.trans hx.1,hx.2⟩ hx.1.ne'
  rcases lt_trichotomy t c with h | h | h
  · exact ⟨0,ht.1,c,h,M.up.restrict le_rfl h.le,M.up.restrict ht.1.le le_rfl,
      fun x hx => hl x ⟨hx.1,hx.2.trans h⟩,fun x hx => hl x ⟨ht.1.trans hx.1,hx.2⟩,.inl rfl⟩
  · subst t
    exact ⟨0,hp,v.duration,he,M.up,M.down,hl,hr,.inr M.jump⟩
  · exact ⟨c,h,v.duration,ht.2,M.down.restrict le_rfl ht.2.le,M.down.restrict h.le le_rfl,
      fun x hx => hr x ⟨hx.1,hx.2.trans ht.2⟩,fun x hx => hr x ⟨h.trans hx.1,hx.2⟩,.inl rfl⟩

variable (v) (w : CutFlight V)

private theorem maximum (P : v.Walk) (Q : w.Walk) {a b t : ℝ}
    (hv : Icc a b ⊆ Ioo 0 v.duration) (hw : Icc a b ⊆ Ioo 0 w.duration) (ht : t ∈ Icc a b)
    (ha : P.x a ≤ Q.x a) (hb : P.x b ≤ Q.x b) (hr : v.p.speed v.h+v.n.speed v.h = 0)
    (hq : ∀ x ∈ Ioo a b, P.x x < v.h → Q.x x < w.h → Q.x x < P.x x →
      0 < (P.x x-Q.x x)/4+V (Q.x x)-W (P.x x)) : P.x t ≤ Q.x t := by
  by_contra! h
  let f := fun x => E x*(P.x x-Q.x x)
  have hf : ContinuousOn (P.x-Q.x) (Icc a b) :=
    (P.cont.mono (hv.trans Ioo_subset_Icc_self)).sub (Q.cont.mono (hw.trans Ioo_subset_Icc_self))
  have hf' : ContinuousOn f (Icc a b) :=
    (show ContinuousOn E _ from fun x _ => (Ed x).continuousAt.continuousWithinAt).mul hf
  obtain ⟨m,hm,hm'⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hf'
  have hm₀ : 0 < f m := (mul_pos (Real.exp_pos _) (sub_pos.mpr h)).trans_le (hm' ht)
  have hp : Q.x m < P.x m := sub_pos.mp (pos_of_mul_pos_right hm₀ (Real.exp_pos _).le)
  have hm₁ : a < m := hm.1.lt_of_ne (fun he => hp.not_ge (he ▸ ha))
  have hm₂ : m < b := hm.2.lt_of_ne (fun he => hp.not_ge (he ▸ hb))
  obtain ⟨a₁,ha₁,b₁,hb₁,p,p',hpl,hpr,hpj⟩ := P.near (hv hm)
  obtain ⟨a₂,ha₂,b₂,hb₂,q,q',hql,hqr,hqj⟩ := Q.near (hw hm)
  have hs : ∀ᶠ x in 𝓝 m, x ∈ Ioo a b ∧ x ∈ Ioo a₁ b₁ ∧ x ∈ Ioo a₂ b₂ ∧ Q.x x < P.x x := by
    filter_upwards [Ioo_mem_nhds hm₁ hm₂,Ioo_mem_nhds ha₁ hb₁,Ioo_mem_nhds ha₂ hb₂,
      continuousAt_const.eventually_lt (hf.continuousAt (Icc_mem_nhds hm₁ hm₂)) (sub_pos.mpr hp)]
      with x hx hx' hx'' hh
    exact ⟨hx,hx',hx'',sub_pos.mp hh⟩
  obtain ⟨l,r,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  obtain ⟨y,hy,hy'⟩ := exists_between hu
  have hx₀ := hs ⟨hx,hx'.trans hu⟩
  have hy₀ := hs ⟨hl.trans hy,hy'⟩
  have hleft : 0 < (P.x m-Q.x m)/2+p.v m-q.v m := by
    apply (end_signs (p.restrict hx₀.2.1.1.le le_rfl) (q.restrict hx₀.2.2.1.1.le le_rfl)
      hx' (hf.mono (Icc_subset_Icc hx₀.1.1.le hm.2)) ?_).1 (hm' (Ioo_subset_Icc_self hx₀.1))
    intro z hz
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hs ⟨hx.trans hz.1,hz.2.trans hu⟩
    exact hq z h₀ (hpl z ⟨h₁.1,hz.2⟩) (hql z ⟨h₂.1,hz.2⟩) h₃
  have hright : (P.x m-Q.x m)/2+p'.v m-q'.v m < 0 := by
    apply (end_signs (p'.restrict le_rfl hy₀.2.1.2.le) (q'.restrict le_rfl hy₀.2.2.1.2.le)
      hy (hf.mono (Icc_subset_Icc hm.1 hy₀.1.2.le)) ?_).2 (hm' (Ioo_subset_Icc_self hy₀.1))
    intro z hz
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hs ⟨hl.trans hz.1,hz.2.trans hy'⟩
    exact hq z h₀ (hpr z ⟨hz.1,h₁.2⟩) (hqr z ⟨hz.1,h₂.2⟩) h₃
  have hp₀ : p.v m = p'.v m := hpj.elim id (fun he => sub_eq_zero.mp (he.trans hr))
  have hq₀ : q'.v m ≤ q.v m := by
    have h₁ := nonneg_end w.h_pos w.p.cont w.p.pos
    have h₂ := nonneg_end w.h_pos w.n.cont w.n.pos
    rcases hqj with hh | hh <;> linarith only [hh,h₁,h₂]
  linarith only [hleft,hright,hp₀,hq₀]

theorem secant {c : ℝ} (hc : c ∈ Ioo 0 w.h) (hh : w.h < v.h)
    (hp : w.p.clock c < v.p.clock c) (hn : w.n.clock c < v.n.clock c)
    (hr : v.p.speed v.h + v.n.speed v.h = 0)
    (he : ∀ y ∈ Ioo c w.h, W y < V y)
    (hW : ∀ x y, c < x → x < y → y < v.h → W y-W x ≤ (y-x)/4) :
    w.duration < v.duration := by
  obtain ⟨P⟩ := walk_exists v
  obtain ⟨Q⟩ := walk_exists w
  by_contra! h
  have hc' : c ∈ Ioo 0 v.h := ⟨hc.1,hc.2.trans hh⟩
  obtain ⟨hp₀,htp,htn,hn₀⟩ := v.time_bounds hc'
  let a := v.p.clock c
  let b := v.duration-v.n.clock c
  have hab : a < b := htp.trans htn
  have hs : Icc a b ⊆ Ioo (w.p.clock c) (w.duration-w.n.clock c) :=
    fun t ht => ⟨hp.trans_le ht.1,ht.2.trans_lt (by dsimp [b]; linarith)⟩
  have hv : Icc a b ⊆ Ioo 0 v.duration :=
    fun t ht => ⟨hp₀.trans_le ht.1,ht.2.trans_lt hn₀⟩
  have hw : Icc a b ⊆ Ioo 0 w.duration :=
    fun t ht => ⟨(hv ht).1,(hv ht).2.trans_le h⟩
  have ha : P.x a ≤ Q.x a := (P.out _ (Ioo_subset_Icc_self hc')).le.trans
    (Q.above hc (hs (left_mem_Icc.mpr hab.le))).1.le
  have hb : P.x b ≤ Q.x b := (P.back _ (Ioo_subset_Icc_self hc')).le.trans
    (Q.above hc (hs (right_mem_Icc.mpr hab.le))).1.le
  have ht : v.p.clock v.h ∈ Icc a b := ⟨htp.le,htn.le⟩
  have hm := maximum v w P Q hv hw ht ha hb hr (by
    intro t ht h₁ h₂ h₃
    have hq := (Q.above hc (hs (Ioo_subset_Icc_self ht))).1
    linarith only [he _ ⟨hq,h₂⟩,hW _ _ hq h₃ h₁])
  have h₁ := P.out v.h ⟨v.h_pos.le,le_rfl⟩
  have h₂ := (Q.above hc (hs ht)).2
  linarith

end CutFlight
end FourCycles.Excursion
