module

public import FourCycles.KineticChart

@[expose] public section

/-!
# Physical ordinary excursions on a two-arc projection

An interior section cuts the primitive period into the two signed
passages. Inverse times on the compact monotone branches give the
reference geometry, including when the affine chart reverses time.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section

open Perko.Chart
open DoubleParams (Pullback)

variable {c : Perko.Chart} {L : Loop c.field}

namespace Side

theorem velocity (s : Side c) (z : Plane) (hz : z.2 ≠ 0) :
    s.v z = s.weight z.2 / z.2 * (c.field.eval z).2 := by
  dsimp [v, Perko.Chart.field, Field.eval, Poly.eval]
  field_simp
  ring

theorem sign (s : Side c) {z : Plane} (hz : 0 < z.2) :
    (0 < s.v z ↔ 0 < s.k * (c.field.eval z).2) ∧
      (s.v z < 0 ↔ s.k * (c.field.eval z).2 < 0) := by
  rw [velocity s z hz.ne', weight]
  have hp := div_pos (Real.exp_pos (-c.q * Real.log z.2)) hz
  rw [show s.k * Real.exp (-c.q * Real.log z.2) / z.2 * (c.field.eval z).2 =
    (Real.exp (-c.q * Real.log z.2) / z.2) * (s.k * (c.field.eval z).2) by ring]
  exact ⟨mul_pos_iff_of_pos_left hp, ⟨fun h => neg_of_mul_neg_right h hp.le, mul_neg_of_pos_of_neg hp⟩⟩

end Side

private def clip (l h y : ℝ) := min h (max l y)

private theorem clip_eq {l h y : ℝ} (hy : y ∈ Icc l h) : clip l h y = y := by
  rw [clip, max_eq_right hy.1, min_eq_right hy.2]

private theorem continuous_clip {l h : ℝ} {f : ℝ → ℝ} (hl : l ≤ h) (hf : ContinuousOn f (Icc l h)) :
    Continuous (f ∘ clip l h) := by
  apply hf.comp_continuous (by unfold clip; fun_prop)
  exact fun x => ⟨le_min hl (le_max_left _ _), min_le_left _ _⟩

/-- Both inverse times are extended continuously by clipping to the
attained projection. The signed low-side turn is one period earlier. -/
structure Visits (L : Loop c.field) where
  l : ℝ
  h : ℝ
  u : ℝ → ℝ
  d : ℝ → ℝ
  low : 0 < l
  lh : l < h
  all : ∀ t, (L.z t).2 ∈ Icc l h
  uc : Continuous u
  dc : Continuous d
  up : StrictMonoOn u (Icc l h)
  down : StrictAntiOn d (Icc l h)
  bottom : d l = u l + L.T
  top : u h = d h
  uy : ∀ x ∈ Icc l h, (L.z (u x)).2 = x
  dy : ∀ x ∈ Icc l h, (L.z (d x)).2 = x
  uv : ∀ x ∈ Ioo l h, 0 < (c.field.eval (L.z (u x))).2
  dv : ∀ x ∈ Ioo l h, (c.field.eval (L.z (d x))).2 < 0
  rest_l : (c.field.eval (L.z (u l))).2 = 0
  rest_h : (c.field.eval (L.z (u h))).2 = 0
  force_l : 0 < c.R l
  force_h : c.R h < 0

theorem visits (L : Loop c.field) (hy : ∀ s, 0 < (L.z s).2)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) : Nonempty (Visits L) := by
  obtain ⟨s⟩ := frame.nonempty_span L (hor_T c)
  let l := y L s.a
  let h := y L s.b
  have hcl : y L s.c = l := congrArg Prod.snd s.closed
  have hl : l < h := by simpa only [height] using s.strict
  have ha : StrictMonoOn (y L) (Icc s.a s.b) := by simpa only [height] using s.mono
  have hb : StrictAntiOn (y L) (Icc s.b s.c) := by simpa only [height] using s.anti
  obtain ⟨i⟩ : Nonempty (Pullback (y L) s.a s.b l h) :=
    Pullback.of_mono s.ab.le L.continuous.snd.continuousOn ha rfl rfl
  obtain ⟨j⟩ : Nonempty (Pullback (y L) s.b s.c l h) :=
    Pullback.of_anti s.bc.le L.continuous.snd.continuousOn hb rfl hcl
  let u := i.x ∘ clip l h
  let d := j.x ∘ clip l h
  have hi (x : ℝ) (hx : x ∈ Icc l h) : u x = i.x x := by simp [u,clip_eq hx]
  have hj (x : ℝ) (hx : x ∈ Icc l h) : d x = j.x x := by simp [d,clip_eq hx]
  have hi₁ : u l = s.a := (hi _ ⟨le_rfl,hl.le⟩).trans (i.left _ ⟨le_rfl, s.ab.le⟩)
  have hi₂ : u h = s.b := (hi _ ⟨hl.le,le_rfl⟩).trans (i.left _ ⟨s.ab.le, le_rfl⟩)
  have hj₁ : d l = s.c := (hj _ ⟨le_rfl,hl.le⟩).trans
    ((congrArg j.x hcl.symm).trans (j.left _ ⟨s.bc.le, le_rfl⟩))
  have hj₂ : d h = s.b := (hj _ ⟨hl.le,le_rfl⟩).trans (j.left _ ⟨le_rfl, s.bc.le⟩)
  refine ⟨⟨l,h,u,d,hy _,hl,?_,continuous_clip hl.le i.cont,continuous_clip hl.le j.cont,
    ?_,?_,?_,hi₂.trans hj₂.symm,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t
    simpa only [height] using! And.intro (s.lo t) (s.hi t)
  · intro x hx y hy hxy
    rw [hi x hx,hi y hy]
    by_contra! he
    have hh := ha.monotoneOn (i.closed hy) (i.closed hx) he
    rw [i.right y hy,i.right x hx] at hh
    exact hxy.not_ge hh
  · intro x hx y hy hxy
    rw [hj x hx,hj y hy]
    by_contra! he
    have hh := hb.antitoneOn (j.closed hx) (j.closed hy) he
    rw [j.right y hy,j.right x hx] at hh
    exact hxy.not_ge hh
  · rw [hj₁,hi₁,← DoubleParams.span_period_eq s hno]; ring
  · intro x hx; rw [hi _ hx]; exact i.right _ hx
  · intro x hx; rw [hj _ hx]; exact j.right _ hx
  · intro x hx; rw [hi _ (Ioo_subset_Icc_self hx), ← height]; exact s.up _ (i.interior hx)
  · intro x hx; rw [hj _ (Ioo_subset_Icc_self hx), ← height]; exact s.down _ (j.interior hx)
  · rw [hi₁, ← height]; exact s.bottom
  · rw [hi₂, ← height]; exact s.top
  · have he := s.bottom_force (hor_T c)
    rw [height,hor_force c (hy _)] at he
    exact pos_of_mul_pos_right he (hy _).le
  · have he := s.top_force (hor_T c)
    rw [height,hor_force c (hy _)] at he
    exact neg_of_mul_neg_right he (hy _).le

/-- Raw rise and fall times before choice of launch velocity. -/
structure Edges (L : Loop c.field) (s : Side c) where
  h : ℝ
  pos : 0 < h
  high : ∀ x ∈ Icc 0 h, 0 < s.y x
  force : s.e*c.R (s.y h) < 0
  u : ℝ → ℝ
  d : ℝ → ℝ
  uc : Continuous u
  dc : Continuous d
  uy : ∀ x ∈ Icc 0 h, (L.z (u x)).2 = s.y x
  dy : ∀ x ∈ Icc 0 h, (L.z (d x)).2 = s.y x
  bound : ∀ x ∈ Icc 0 h, u x ∈ uIcc (u 0) (d 0) ∧ d x ∈ uIcc (u 0) (d 0)
  uv : ∀ x ∈ Ico 0 h, 0 < (c.field.eval (L.z (u x))).2
  dv : ∀ x ∈ Ico 0 h, (c.field.eval (L.z (d x))).2 < 0
  turn : u h = d h
  rest : (c.field.eval (L.z (u h))).2 = 0

namespace Visits

variable (v : Visits L) (s : Side c) (hm : s.m ∈ Ioo v.l v.h)
include hm

theorem times : v.d s.m - v.u s.m ∈ Ioo 0 L.T := by
  have hu := Ioo_subset_Icc_self hm
  have hl := left_mem_Icc.mpr v.lh.le
  have hh := right_mem_Icc.mpr v.lh.le
  exact ⟨by linarith [v.top, v.up hu hh hm.2, v.down hu hh hm.2],
    by linarith [v.bottom, v.up hl hu hm.1, v.down hl hu hm.1]⟩

def upper (he : s.e = 1) : Edges L s := by
  have hzero : s.y 0 = s.m := by simp [Side.y]
  have hend : s.y (v.h-s.m) = v.h := by simp [Side.y,he]
  have hmap : MapsTo s.y (Icc 0 (v.h-s.m)) (Icc s.m v.h) := by
    intro x hx
    simp only [Side.y,he,one_mul,mem_Icc]; constructor <;> linarith [hx.1,hx.2]
  have hi := hmap.mono_right (Icc_subset_Icc_left hm.1.le)
  have ho : MapsTo s.y (Ico 0 (v.h-s.m)) (Ioo v.l v.h) := by
    intro x hx
    simp only [Side.y,he,one_mul,mem_Ioo]; constructor <;> linarith [hx.1,hx.2,hm.1]
  have hc : Continuous s.y := by unfold Side.y; fun_prop
  refine ⟨v.h-s.m, sub_pos.mpr hm.2, fun x hx => v.low.trans_le (hi hx).1,
    by rw [he,hend,one_mul]; exact v.force_h, v.u ∘ s.y, v.d ∘ s.y,
    v.uc.comp hc,v.dc.comp hc,fun _ hx => v.uy _ (hi hx), fun _ hx => v.dy _ (hi hx),
    ?_, fun _ hx => v.uv _ (ho hx), fun _ hx => v.dv _ (ho hx),
    by simp only [Function.comp_apply,hend,v.top], by simp only [Function.comp_apply,hend,v.rest_h]⟩
  intro x hx
  simp only [Function.comp_apply,hzero]
  have h₁ := hmap hx
  have h₂ := hi hx
  have h₃ := right_mem_Icc.mpr v.lh.le
  have h₄ := Ioo_subset_Icc_self hm
  have hp := v.up.monotoneOn h₄ h₂ h₁.1
  have hn := v.down.antitoneOn h₄ h₂ h₁.1
  have hmid : v.u (s.y x) ≤ v.d (s.y x) :=
    (v.up.monotoneOn h₂ h₃ h₁.2).trans (v.top.le.trans (v.down.antitoneOn h₂ h₃ h₁.2))
  exact ⟨mem_uIcc_of_le hp (hmid.trans hn), mem_uIcc_of_le (hp.trans hmid) hn⟩

def lower (he : s.e = -1) : Edges L s := by
  have hzero : s.y 0 = s.m := by simp [Side.y]
  have hend : s.y (s.m-v.l) = v.l := by unfold Side.y; rw [he]; ring
  have hmap : MapsTo s.y (Icc 0 (s.m-v.l)) (Icc v.l s.m) := by
    intro x hx
    simp only [Side.y,he,neg_one_mul,mem_Icc]; constructor <;> linarith [hx.1,hx.2]
  have hi := hmap.mono_right (Icc_subset_Icc_right hm.2.le)
  have ho : MapsTo s.y (Ico 0 (s.m-v.l)) (Ioo v.l v.h) := by
    intro x hx
    simp only [Side.y,he,neg_one_mul,mem_Ioo]; constructor <;> linarith [hx.1,hx.2,hm.2]
  have hc : Continuous s.y := by unfold Side.y; fun_prop
  have hp (t : ℝ) : L.z (t-L.T) = L.z t := by rw [← L.per (t-L.T),sub_add_cancel]
  refine ⟨s.m-v.l, sub_pos.mpr hm.1, fun x hx => v.low.trans_le (hi hx).1,
    by rw [he,hend,neg_one_mul]; exact neg_neg_of_pos v.force_l,
    v.u ∘ s.y, fun x => v.d (s.y x)-L.T,
    v.uc.comp hc,(v.dc.comp hc).sub continuous_const,fun _ hx => v.uy _ (hi hx),
    ?_, ?_, fun _ hx => v.uv _ (ho hx), ?_, ?_, by simp only [Function.comp_apply,hend,v.rest_l]⟩
  · intro x hx; rw [hp]; exact v.dy _ (hi hx)
  · intro x hx
    simp only [Function.comp_apply,hzero]
    have h₁ := hmap hx
    have h₂ := hi hx
    have h₃ := left_mem_Icc.mpr v.lh.le
    have h₄ := Ioo_subset_Icc_self hm
    have hu := v.up.monotoneOn h₂ h₄ h₁.2
    have hn := sub_le_sub_right (v.down.antitoneOn h₂ h₄ h₁.2) L.T
    have hmid : v.d (s.y x) - L.T ≤ v.u (s.y x) := by
      linarith [v.bottom, v.up.monotoneOn h₃ h₂ h₁.1, v.down.antitoneOn h₃ h₂ h₁.1]
    exact ⟨mem_uIcc_of_ge (hn.trans hmid) hu, mem_uIcc_of_ge hn (hmid.trans hu)⟩
  · intro x hx; rw [hp]; exact v.dv _ (ho hx)
  · simp only [Function.comp_apply,hend,v.bottom,add_sub_cancel_right]

end Visits

namespace Edges

variable {s : Side c} (v : Edges L s)

theorem shift {t a b : ℝ} (h : t ∈ uIcc a b) : t-a ∈ uIcc 0 (b-a) := by
  have hm : Monotone (fun x => x - a) := fun _ _ h => sub_le_sub_right h _
  simpa only [sub_self] using hm.mapsTo_uIcc h

variable {test : ℝ → Prop} (hd : ∀ x ∈ Ioc 0 v.h, test (s.a x))

def forward (hk : 0 < s.k) : s.Excursion (fun t => L.z (t+v.u 0)) (v.d 0 - v.u 0) test where
  h := v.h
  pos := v.pos
  high := v.high
  damping := hd
  restoring := v.force
  out := fun x => v.u x - v.u 0
  ret := fun x => v.d x - v.u 0
  co := v.uc.sub continuous_const
  cr := v.dc.sub continuous_const
  out_zero := sub_self _
  ret_zero := rfl
  ob := fun x hx => shift (v.bound x hx).1
  rb := fun x hx => shift (v.bound x hx).2
  oy x hx := by simpa only [sub_add_cancel] using v.uy x hx
  ry x hx := by simpa only [sub_add_cancel] using v.dy x hx
  ov x hx := by
    simp only [sub_add_cancel]
    have hi := Ico_subset_Icc_self hx
    exact (s.sign (by rw [v.uy _ hi]; exact v.high _ hi)).1.mpr (mul_pos hk (v.uv _ hx))
  rv x hx := by
    simp only [sub_add_cancel]
    have hi := Ico_subset_Icc_self hx
    exact (s.sign (by rw [v.dy _ hi]; exact v.high _ hi)).2.mpr (mul_neg_of_pos_of_neg hk (v.dv _ hx))
  meet := by simp only [v.turn]
  rest := by
    have hi := right_mem_Icc.mpr v.pos.le
    have hp : 0 < (L.z (v.u v.h)).2 := by rw [v.uy _ hi]; exact v.high _ hi
    simp only [sub_add_cancel, s.velocity _ hp.ne', v.rest, mul_zero]

def reverse (hk : s.k < 0) : s.Excursion (fun t => L.z (t+v.d 0)) (v.u 0 - v.d 0) test where
  h := v.h
  pos := v.pos
  high := v.high
  damping := hd
  restoring := v.force
  out := fun x => v.d x - v.d 0
  ret := fun x => v.u x - v.d 0
  co := v.dc.sub continuous_const
  cr := v.uc.sub continuous_const
  out_zero := sub_self _
  ret_zero := rfl
  ob := fun x hx => shift (by rw [uIcc_comm]; exact (v.bound x hx).2)
  rb := fun x hx => shift (by rw [uIcc_comm]; exact (v.bound x hx).1)
  oy x hx := by simpa only [sub_add_cancel] using v.dy x hx
  ry x hx := by simpa only [sub_add_cancel] using v.uy x hx
  ov x hx := by
    simp only [sub_add_cancel]
    have hi := Ico_subset_Icc_self hx
    exact (s.sign (by rw [v.dy _ hi]; exact v.high _ hi)).1.mpr (mul_pos_of_neg_of_neg hk (v.dv _ hx))
  rv x hx := by
    simp only [sub_add_cancel]
    have hi := Ico_subset_Icc_self hx
    exact (s.sign (by rw [v.uy _ hi]; exact v.high _ hi)).2.mpr (mul_neg_of_neg_of_pos hk (v.uv _ hx))
  meet := by simp only [v.turn]
  rest := by
    have hi := right_mem_Icc.mpr v.pos.le
    have hp : 0 < (L.z (v.u v.h)).2 := by rw [v.uy _ hi]; exact v.high _ hi
    simp only [sub_add_cancel, ← v.turn, s.velocity _ hp.ne', v.rest, mul_zero]

end Edges

end
end FourCycles.Response
