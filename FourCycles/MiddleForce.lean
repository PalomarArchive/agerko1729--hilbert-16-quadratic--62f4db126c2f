module

public import FourCycles.PlanarFamily
public import FourCycles.PlanarLimit
public import FourCycles.SwingEscape
public import FourCycles.SwingSpan

@[expose] public section

/-!
# Force deformation on the left of the middle chart (§8.3)

In the regular distance coordinate the equation of motion has
acceleration b(x)−a(x)v. Its height has derivative a(x). The
divided force after deformation is γG(x)+B J(x)+s.
-/
namespace FourCycles.Shooting
open Set Filter
open scoped Topology ContDiff
noncomputable section

structure Wing where
  a : ℝ → ℝ
  b : ℝ → ℝ
  G : ℝ → ℝ
  γ : ℝ
  L : ℝ
  rate : 0 < γ
  pos : ∀ x ∈ Ioo 0 L, 0 < a x
  smoothA : ∀ x ∈ Ico 0 L, ContDiffAt ℝ ω a x
  smoothB : ∀ x ∈ Ico 0 L, ContDiffAt ℝ ω b x
  smoothG : ∀ x ∈ Ico 0 L, ContDiffAt ℝ ω G x
  slope : ∀ x ∈ Ico 0 L, HasDerivAt G (a x) x
  origin : G 0 = 0
  unbounded : ∀ t : ℝ, ∃ x ∈ Ioo 0 L, t < G x
  increase : StrictMonoOn (fun x => -b x/a x-γ*G x) (Ioo 0 L)

namespace Wing
variable (w : Wing) {x y : ℝ} {c : Plane}

def J (x : ℝ) := -w.b x/w.a x-w.γ*w.G x
def F (c : Plane) (x : ℝ) := c.1*w.b x+(c.1-1)*w.γ*w.G x*w.a x-c.2*w.a x
def W (c : Plane) (x : ℝ) := w.γ*w.G x + c.1*w.J x + c.2

theorem original : w.F (1,0) = w.b := by ext; simp [F]
theorem vary (c : Plane) : w.F c = boost w.a (w.F (c.1,0)) c.2 := by ext; simp [F,boost]
theorem fold (hx : x ∈ Ioo 0 w.L) : w.F c x = -w.a x*w.W c x := by
  have hv := (w.pos x hx).ne'
  unfold F W J
  field_simp
  ring

theorem grows : StrictMonoOn w.G (Ico 0 w.L) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun x hx => (w.slope x hx).continuousAt.continuousWithinAt)
  rw [interior_Ico]
  intro t ht
  rw [(w.slope t (Ioo_subset_Ico_self ht)).deriv]
  exact w.pos t ht

theorem rises (hc : 0 ≤ c.1) : StrictMonoOn (w.W c) (Ioo 0 w.L) := by
  intro x hx y hy ht
  have h₁ := mul_lt_mul_of_pos_left (w.grows (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) ht) w.rate
  have h₂ := mul_le_mul_of_nonneg_left (w.increase hx hy ht).le hc
  exact add_lt_add_left (add_lt_add_of_lt_of_le h₁ h₂) c.2

theorem signs (hc : 0 ≤ c.1) (hx : x < w.L) : Signs w.a (w.F c) x := by
  refine ⟨?_,fun t ht _ u hu => (w.pos _ ⟨ht.1.trans hu.1,hu.2.trans hx⟩).le⟩
  intro t ht hv u hu
  have ht' : t ∈ Ioo 0 w.L := ⟨ht.1,ht.2.trans_lt hx⟩
  have hu' : u ∈ Ioo 0 w.L := ⟨hu.1,hu.2.trans ht'.2⟩
  have ha := w.pos _ hu'
  rw [w.fold ht'] at hv
  have hm := nonpos_of_mul_nonneg_right hv (neg_neg_of_pos (w.pos _ ht'))
  rw [w.fold hu']
  exact ⟨ha.le,(mul_pos_of_neg_of_neg (neg_neg_of_pos ha) ((w.rises hc hu' ht' hu.2).trans_le hm)).le⟩

theorem analytic (c : Plane) (hx : x ∈ Ico 0 w.L) :
    ContDiffAt ℝ ω (Function.uncurry w.F) (c,x) := by
  have ha : ContDiffAt ℝ ω (fun q : Planar.Index => w.a q.2) (c,x) :=
    (w.smoothA x hx).comp _ contDiffAt_snd
  have hb : ContDiffAt ℝ ω (fun q : Planar.Index => w.b q.2) (c,x) :=
    (w.smoothB x hx).comp _ contDiffAt_snd
  have hg : ContDiffAt ℝ ω (fun q : Planar.Index => w.G q.2) (c,x) :=
    (w.smoothG x hx).comp _ contDiffAt_snd
  exact ((contDiffAt_fst.fst.mul hb).add
    ((((contDiffAt_fst.fst.sub contDiffAt_const).mul contDiffAt_const).mul hg).mul ha)).sub
      (contDiffAt_fst.snd.mul ha)

theorem analyticF (c : Plane) (hx : x ∈ Ico 0 w.L) : ContDiffAt ℝ ω (w.F c) x :=
  (w.analytic c hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem smooth (c : Plane) (hx : x < w.L) : Planar.Smooth w.a w.F c x :=
  fun t ht => ⟨w.smoothA t ⟨ht.1,ht.2.trans_lt hx⟩,w.analytic c ⟨ht.1,ht.2.trans_lt hx⟩⟩

theorem extent (R : ℝ) : ∃ A ∈ Ioo 0 w.L, ∀ {c : Plane} {E H : ℝ},
    (v : Swing w.a (w.F c) E H) → 0 ≤ c.1 → v.h < w.L → E ≤ R → v.h ≤ A := by
  let T := Real.sqrt (2*|R|)
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have ht' : 2*R ≤ T^2 := by unfold T; rw [Real.sq_sqrt (by positivity)]; gcongr; exact le_abs_self R
  obtain ⟨x,hx,hx'⟩ := w.unbounded T
  obtain ⟨A,hA,hA'⟩ := w.unbounded (w.G x+T)
  have hxA := (w.grows.lt_iff_lt (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hA)).mp
    ((le_add_of_nonneg_right ht).trans_lt hA')
  refine ⟨A,hA,?_⟩
  intro c E H v hc hv hE
  by_contra! hn
  have hg (t : ℝ) (h : t ∈ Icc 0 v.h) := w.slope t ⟨h.1,h.2.trans_lt hv⟩
  have hd (t : ℝ) (h : t ∈ Ioo 0 v.h) := w.pos t ⟨h.1,h.2.trans hv⟩
  have hh : x ∈ Icc 0 v.h := ⟨hx.1.le,(hxA.trans hn).le⟩
  have hs := w.signs hc hv
  rcases le_or_gt 0 (w.F c x) with hp|hp
  · have h := v.before_bound hg hd hh (fun _ hy => (hs.before x ⟨hx.1,hh.2⟩ hp _ hy).2)
    rw [w.origin,sub_zero] at h
    nlinarith only [h,hE,v.positive.2,ht',mul_pos (sub_pos.mpr hx') (show 0 < w.G x+T by linarith)]
  have h := v.after_bound hg hd hh (fun t hu => le_of_not_gt fun hp' =>
    hp.not_ge (hs.before t ⟨hx.1.trans hu.1,hu.2.le⟩ hp'.le _ ⟨hx.1,hu.1⟩).2)
  have hu := w.grows (Ioo_subset_Ico_self hA) ⟨v.pos.le,hv⟩ hn
  have hv' : T < w.G v.h-w.G x := by linarith
  nlinarith only [h,hE,v.positive.2,ht',mul_pos (sub_pos.mpr hv')
    (show 0 < w.G v.h-w.G x+T by linarith)]

end Wing
end
end FourCycles.Shooting
