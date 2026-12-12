module

public import FourCycles.QuarterContact

@[expose] public section

/-!
# Determination of parabolic motion by three measurements

A difference of speed ratios for two convex quadratic forces
cannot exhibit three strictly alternating signs. If the two
durations and ratios agree, equality of the first responses
forces the ratios to agree throughout. The slope and
curvature are then read from the two lowest nonconstant
Taylor coefficients.
-/

namespace FourCycles.Quarter

open Response.Order Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {r s t : ℝ} {p : Profile r} {q : Profile s}
    {L B L' B' : ℝ}

theorem lines (h : p.Parabola L B) (h' : q.Parabola L' B')
    (hr : t ∈ Ioc 0 r) (hs : t ∈ Ioc 0 s) :
    (p.take hr).toWave.Lines (q.take hs).toWave := by
  refine ⟨Profile.low_take hr h.bounded,Profile.mono_take hr h.mono,?_⟩
  intro ν i j k a b c hν hi hij hjk hk ha hab hbc hc he he' hn hp
  exact Profile.line (Profile.down_take hr h.down) (Profile.up_take hs h'.up)
    (Profile.mono_take hr h.mono) hν hi (by linarith only [hi,q.toWave.base hs]) hij hjk hk ha hab hbc hc
    he he' hn.le hp (Or.inr (Or.inr hn))

theorem earlier (h : p.Parabola L B) (h' : q.Parabola L' B')
    (hr : t ∈ Ioc 0 r) (hs : t ∈ Ioc 0 s) (he : q.z t ≤ p.z t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t) (hb : p.z b < q.z b) : p.z a < q.z a :=
  (lines h h' hr hs).order.earlier ha hab hbt le_rfl he hb

theorem compare (h : p.Parabola L B) (h' : q.Parabola L' B')
    (hr : t ∈ Ioc 0 r) (hs : t ∈ Ioc 0 s) (he : q.z t = p.z t)
    (hz : ∃ a ∈ Ioo 0 t, p.z a < q.z a) : q.T t < p.T t := by
  obtain ⟨a,ha,hh⟩ := hz
  have hv : ∀ b ∈ Ioo 0 t, p.z b ≤ q.z b := by
    intro b hb
    rcases lt_trichotomy b a with hlt|rfl|hgt
    · exact (earlier h h' hr hs he.le hb.1 hlt ha.2 hh).le
    · exact hh.le
    by_contra! hn
    exact hh.not_gt (earlier h' h hs hr he.ge ha.1 hgt hb.2 hn)
  let e := p.take hr
  let i := q.take hs
  have ha' := Profile.below (Profile.low_take hr h.bounded)
  exact (Varying.Barrier.compare e.toVarying i.toVarying (ha'.barrier e.toVarying)
    ⟨hr.1,le_rfl⟩ hv).2 ⟨a,ha,hh⟩

theorem equal (h : p.Parabola L B) (h' : q.Parabola L' B')
    (hr : t ∈ Ioc 0 r) (hs : t ∈ Ioc 0 s) (he : q.z t = p.z t) (hT : q.T t = p.T t) :
    EqOn p.z q.z (Ioo 0 t) := by
  intro a ha
  rcases lt_trichotomy (p.z a) (q.z a) with hh|hh|hh
  · exact ((compare h h' hr hs he ⟨a,ha,hh⟩).ne hT).elim
  · exact hh
  · exact ((compare h' h hs hr he.symm ⟨a,ha,hh⟩).ne hT.symm).elim

/-- Regular force parameters before the physical restrictions
on the slope and curvature are imposed. -/
def shape : Set Data := {u | u.2.1 ≤ 1/4 ∧ 0 ≤ u.2.2}

structure Family where
  region : Set Data
  z : Data → ℝ
  T : Data → ℝ
  G : Data → ℝ
  A : Data → ℝ
  input : Data → ℝ
  open_region : IsOpen region
  pos : ∀ u ∈ region, 0 < u.1
  earlier : ∀ u ∈ region, ∀ t ∈ Ioc 0 u.1, (t,u.2) ∈ region
  z_smooth : ∀ u ∈ region, ContDiffAt ℝ 2 z u
  T_smooth : ∀ u ∈ region, ContDiffAt ℝ 2 T u
  G_smooth : ∀ u ∈ region, ContDiffAt ℝ 2 G u
  A_smooth : ∀ u ∈ region, ContDiffAt ℝ 2 A u
  input_smooth : ∀ u ∈ region, DifferentiableAt ℝ input u
  short_z : ∀ k, ContDiffAt ℝ ∞ z (0,k)
  short_T : ∀ k, ContDiffAt ℝ ∞ T (0,k)
  short_G : ∀ k, ContDiffAt ℝ ∞ G (0,k)
  short_region : ∀ k, ∀ᶠ u in 𝓝 (0,k), 0 < u.1 → u ∈ region
  reference : ∀ k : Plane, ∃ a : Taylor.Motion, a.data = k ∧ a.third = 0 ∧
    ∀ᶠ t in 𝓝[>] 0, a.z t = z (t,k) ∧ a.T t = T (t,k) ∧ a.G t = G (t,k)
  flight : ∀ u ∈ region, ∃ R > u.1, ∃ p : Profile R,
    (∀ x ∈ p.row, p.S x = u.2.1 + u.2.2*(x-p.U 0)) ∧
    ∀ t ∈ Ioo 0 R, p.z t = z (t,u.2) ∧ p.T t = T (t,u.2) ∧
      p.toCurve.a t = A (t,u.2) ∧ p.input t = input (t,u.2)
  second : ∀ u ∈ region, fderiv ℝ G u e₀ = G u / z u + Response.C u.1 (z u)

namespace Family

variable (f : Family) {u v : Data} {k : Plane}

def domain := f.region ∩ shape
def read (u : Data) : Data := (u.1,f.z u,f.T u)

theorem interior : IsOpen (f.domain ∩ strict) := by
  have hh : shape ∩ strict = strict := inter_eq_right.mpr fun _ h => ⟨h.1.le,h.2.le⟩
  rw [domain,inter_assoc,hh]
  exact f.open_region.inter ((isOpen_lt continuous_snd.fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd.snd))

theorem back (hu : u ∈ f.domain) (ht : t ∈ Ioc 0 u.1) : (t,u.2) ∈ f.domain :=
  ⟨f.earlier u hu.1 t ht,hu.2⟩

theorem model (hu : u ∈ f.domain) : ∃ R > u.1, ∃ p : Profile R, p.Parabola u.2.1 u.2.2 ∧
    ∀ t ∈ Ioo 0 R, p.z t = f.z (t,u.2) ∧ p.T t = f.T (t,u.2) := by
  obtain ⟨R,hR,p,hp,hm⟩ := f.flight u hu.1
  exact ⟨R,hR,p,⟨hu.2.1,hu.2.2,hp⟩,fun t ht => ⟨(hm t ht).1,(hm t ht).2.1⟩⟩

theorem injective : InjOn f.read f.domain := by
  rintro ⟨t,x⟩ hu ⟨s,y⟩ hv he
  have hh : t = s := congrArg Prod.fst he
  subst s
  obtain ⟨R,hR,p,hp,h⟩ := f.model hu
  obtain ⟨S,hS,q,hq,g⟩ := f.model hv
  have ht := f.pos _ hu.1
  have h₁ := h t ⟨ht,hR⟩
  have h₂ := g t ⟨ht,hS⟩
  have hz : q.z t = p.z t := h₂.1.trans ((congrArg (fun u : Data => u.2.1) he.symm).trans h₁.1.symm)
  have hT : q.T t = p.T t := h₂.2.trans ((congrArg (fun u : Data => u.2.2) he.symm).trans h₁.2.symm)
  have hi := equal hp hq ⟨ht,hR.le⟩ ⟨ht,hS.le⟩ hz hT
  obtain ⟨a,ha,_,ha'⟩ := f.reference x
  obtain ⟨b,hb,_,hb'⟩ := f.reference y
  have he : a.z.f =ᶠ[𝓝[>] 0] b.z.f := by
    filter_upwards [ha',hb',Ioo_mem_nhdsGT ht] with t h₁ h₂ ht
    rw [h₁.1,h₂.1,←(h _ ⟨ht.1,ht.2.trans hR⟩).1,←(g _ ⟨ht.1,ht.2.trans hS⟩).1,hi ht]
  have hl := Taylor.same _ _ he 3
  have hc := Taylor.same _ _ he 5
  rw [a.z3,b.z3] at hl
  have he : a.slope = b.slope := by linarith only [hl]
  rw [a.z5,b.z5,he] at hc
  have he' : a.bend = b.bend := by linarith only [hc]
  exact Prod.ext rfl (ha.symm.trans ((show a.data = b.data from Prod.ext he he').trans hb))

theorem single_switch {x y : Plane} {a b t : ℝ} (hu : (t,x) ∈ f.domain) (hv : (t,y) ∈ f.domain)
    (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (h₁ : f.z (a,x) ≤ f.z (a,y)) (h₂ : f.z (b,y) < f.z (b,x)) : f.z (t,y) < f.z (t,x) := by
  obtain ⟨R,hR,p,hp,h⟩ := f.model hu
  obtain ⟨S,hS,q,hq,g⟩ := f.model hv
  have hb := ha.trans hab
  have ht := hb.trans hbt
  rw [←(h _ ⟨ha,(hab.trans hbt).trans hR⟩).1,←(g _ ⟨ha,(hab.trans hbt).trans hS⟩).1] at h₁
  rw [←(h _ ⟨hb,hbt.trans hR⟩).1,←(g _ ⟨hb,hbt.trans hS⟩).1] at h₂
  rw [←(h _ ⟨ht,hR⟩).1,←(g _ ⟨ht,hS⟩).1]
  by_contra! hn
  exact h₁.not_gt (Parabolic.earlier hq hp ⟨ht,hS.le⟩ ⟨ht,hR.le⟩ hn ha hab hbt h₂)

theorem zexp (k : Plane) : Nonempty (Jet.z.Expansion f.z k) := by
  apply Jet.expand (f.short_z k)
  refine Eventually.of_forall fun y => ?_
  obtain ⟨a,ha,_,h⟩ := f.reference y
  exact ⟨a,a.z,_,ha,a.z_terms,h.mono fun _ h => h.1⟩

theorem Texp (k : Plane) : Nonempty (Jet.T.Expansion f.T k) := by
  apply Jet.expand (f.short_T k)
  refine Eventually.of_forall fun y => ?_
  obtain ⟨a,ha,_,h⟩ := f.reference y
  exact ⟨a,a.T,_,ha,a.T_terms,h.mono fun _ h => h.2.1⟩

theorem zrange (hu : u ∈ f.region) : f.z u ∈ Ioo 0 1 := by
  obtain ⟨R,hR,p,_,h⟩ := f.flight u hu
  have ht := f.pos u hu
  have he : p.z u.1 = f.z u := (h u.1 ⟨ht,hR⟩).1
  exact he ▸ p.zmem _ ⟨ht,hR.le⟩

def X (u : Data) := Response.Order.X (f.z u)

theorem X_smooth (hu : u ∈ f.region) : ContDiffAt ℝ 2 f.X u := by
  have hz := f.z_smooth u hu
  have hp := f.zrange hu
  have hn : 1-f.z u^2 ≠ 0 := by nlinarith only [hp.1,hp.2]
  exact ((hz.log hp.1.ne').div_const 2).sub (((contDiffAt_const.sub (hz.pow 2)).log hn).div_const 4)

theorem rates (hu : u ∈ f.region) :
    fderiv ℝ f.X u e₀ = H (f.z u) + f.A u ∧
    fderiv ℝ f.A u e₀ = M (f.z u) (f.A u) + f.input u / 4 ∧
    fderiv ℝ f.T u e₀ = f.T u / (2*f.z u) - Response.B u.1 (f.z u) := by
  obtain ⟨R,hR,p,_,h⟩ := f.flight u hu
  have ht : u.1 ∈ Ioo 0 R := ⟨f.pos u hu,hR⟩
  have hn := (show ∀ᶠ t in 𝓝 u.1, t ∈ Ioo 0 R from isOpen_Ioo.mem_nhds ht).mono (fun t ht => h t ht)
  have hx := (p.toCurve.xd ht).unique ((Models.direction (f.X_smooth hu)).congr_of_eventuallyEq
    (hn.mono fun _ h => congrArg Response.Order.X h.1))
  have ha := (p.toCurve.ad ht).unique ((Models.direction (f.A_smooth u hu)).congr_of_eventuallyEq
    (hn.mono fun _ h => h.2.2.1))
  have hT := (p.Td _ ht).unique ((Models.direction (f.T_smooth u hu)).congr_of_eventuallyEq
    (hn.mono fun _ h => h.2.1))
  obtain ⟨hz,hT',ha',hin⟩ := h _ ht
  rw [hz,ha'] at hx ha
  rw [hin] at ha
  rw [hz,hT'] at hT
  exact ⟨hx.symm,ha.symm,hT.symm⟩

theorem quarter (hu : u ∈ f.domain) :
    (1+f.z u)/(1-f.z u) ≤ rStar u.1 ∧ TStar u.1 ≤ f.T u := by
  obtain ⟨R,hR,p,hp,h⟩ := f.model hu
  have ht : u.1 ∈ Ioo 0 R := ⟨f.pos u hu.1,hR⟩
  have hh := p.toVarying.quarter (Profile.below hp.bounded) (Ioo_subset_Ioc_self ht)
  change (1+p.z u.1)/(1-p.z u.1) ≤ _ ∧ _ ≤ p.T u.1 at hh
  rw [(h _ ht).1,(h _ ht).2] at hh
  exact hh

end Family

def move (u d : Data) (s : ℝ) := u + s • d
def vary (f : Data → ℝ) (d : Data) (u : Data) := fderiv ℝ f u d

@[simp] theorem move_start (u d : Data) : move u d 0 = u := by simp [move]

theorem move_rate (u d : Data) : HasDerivAt (move u d) d 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add u

theorem move_lim (u d : Data) : Tendsto (move u d) (𝓝 0) (𝓝 u) := by
  simpa only [move_start] using (move_rate u d).continuousAt.tendsto

theorem push {f : Data → ℝ} {u : Data} (d : Data) (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (f ∘ move u d) (vary f d u) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (move_rate u d) (move_start _ _).symm

theorem regular {f : Data → ℝ} {u : Data} (d : Data) (hf : ContDiffAt ℝ 2 f u) :
    DifferentiableAt ℝ (vary f d) u :=
  (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))

theorem temporal {f : Data → ℝ} {u : Data} (d : Data) (hf : ContDiffAt ℝ 2 f u) :
    HasDerivAt (fun t => vary f d (t,u.2)) (deriv (vary f e₀ ∘ move u d) 0) u.1 := by
  have hg := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs := hf.isSymmSndFDerivAt (by simp)
  have h (v w : Data) : vary (vary f v) w u = fderiv ℝ (fderiv ℝ f) u w v := by
    have he := (hg.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v u)).fderiv
    unfold vary
    rw [he]
    simp
  rw [(push d (regular e₀ hf)).deriv,h,hs.eq d e₀,←h]
  exact (regular d hf).hasFDerivAt.comp_hasDerivAt u.1
    ((hasDerivAt_id' u.1).prodMk (hasDerivAt_const u.1 u.2))

end Parabolic

end
end FourCycles.Quarter
