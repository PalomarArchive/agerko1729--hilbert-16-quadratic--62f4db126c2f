module

public import FourCycles.MiddleFit
public import FourCycles.ImplicitFour
public import FourCycles.SlideGraph
public import FourCycles.Passage

@[expose] public section

/-!
# Fitting the deformed left swing to a right turn

The coordinate t=1−B advances from the physical system to
the affine endpoint. The trial coordinate x is right turn distance.
-/
namespace FourCycles.Shooting.Wing
open Set Filter Planar Flight.Implicit
open scoped Topology ContDiff
noncomputable section

variable (w : Wing) (q : Slide.Graph) {t x : ℝ}

def target (q : Slide.Graph) (p : Plane) : Index := ((1-p.1,q.E p.2),q.N p.2)
def fit := w.intercept ∘ target q
def atTurn (q : Slide.Graph) (p : Index) : Index := ((1-p.1.1,p.2),q.E p.1.2)
def displacement (p : Index) := w.M (atTurn q p)-q.N p.1.2
def gap := Flight.Implicit.gap (w.displacement q) (w.fit q)
def paired (t x : ℝ) : Prop := w.meets (1-t) (q.E x) (q.N x) (w.fit q (t,x))

theorem initial (h : w.meets 1 (q.E x) (q.N x) 0) : w.fit q (0,x) = 0 := by
  simpa only [fit,Function.comp_apply,target,sub_zero] using w.fit_eq h

theorem obtain_pair (hr : w.increasing) (hp : ∃ p ∈ allowed, p ∈ w.region)
    (ht : t ∈ Icc 0 1) (hh : 0<q.N x ∧ q.N x < q.E x) : w.paired q t x := by
  obtain ⟨p,hp,hp'⟩ := hp
  have hi : target q (t,x) ∈ allowed := ⟨⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,hh⟩
  exact w.fitted (w.all hr hp hi hp')

theorem pair_smooth (h : w.paired q t x) : ContDiffAt ℝ ω w.M ((1-t,w.fit q (t,x)),q.E x) :=
  (Planar.smooth (p := ((1-t,w.fit q (t,x)),q.E x)) h.choose (w.smooth _ h.choose_spec) h.choose_spec).1

theorem trial (h : w.paired q t x) (hr : w.increasing) (hq : q.Regular x) :
    Flight.Implicit.Trial (w.displacement q) (w.fit q) (t,x) := by
  have ht : ContDiffAt ℝ ω (target q) (t,x) :=
    ((contDiffAt_const.sub contDiffAt_fst).prodMk (hq.E.contDiffAt.comp _ contDiffAt_snd)).prodMk
      (hq.N.contDiffAt.comp _ contDiffAt_snd)
  let y := ((t,x),w.fit q (t,x))
  have hm := w.pair_smooth q h
  have hv : ContDiffAt ℝ ω (atTurn q) y :=
    ((contDiffAt_const.sub contDiffAt_fst.fst).prodMk contDiffAt_snd).prodMk
      (hq.E.contDiffAt.comp _ contDiffAt_fst.snd)
  obtain ⟨hi,hu⟩ := w.movement (p := target q (t,x)) ⟨_,h⟩ hr
  refine ⟨(hm.comp y hv).sub (hq.N.contDiffAt.comp _ contDiffAt_fst.snd),hi.comp _ ht,?_,?_⟩
  · filter_upwards [ht.continuousAt.tendsto.eventually hu] with p hp
    exact sub_eq_zero.mpr (w.value (w.fitted hp))
  change 0 < deriv (fun u => w.M ((1-t,u),q.E x)-q.N x) (w.fit q (t,x))
  rw [deriv_sub_const]
  exact hr h

def fixed (t x : ℝ) := output w.a (w.F (1-t,w.fit q (t,x)))

theorem fixed_sm (h : w.paired q t x) : ContDiffAt ℝ ω (w.fixed q t x) (q.E x) :=
  (w.pair_smooth q h).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem pull (k : q.Local x) :
    (fun y => w.displacement q ((t,y),w.fit q (t,x))) =ᶠ[𝓝 x] (w.fixed q t x-k.M) ∘ q.E := by
  filter_upwards [k.left] with a ha
  change k.i (q.E a)=a at ha
  change w.fixed q t x (q.E a)-q.N a = w.fixed q t x (q.E a)-q.N (k.i (q.E a))
  rw [ha]

theorem gap_eq (h : w.paired q t x) (hr : w.increasing) (hq : q.Regular x) (k : q.Local x) :
    w.gap q t x = (deriv (w.fixed q t x) (q.E x)-deriv k.M (q.E x))*deriv q.E x := by
  have hu := (w.fixed_sm q h).differentiableAt (by simp)
  have hv := (k.analytic hq).1.differentiableAt
  exact (direction (w.trial q h hr hq).reg).unique
    (((hu.hasDerivAt.sub hv.hasDerivAt).comp x hq.E.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (w.pull q k))

theorem bend (h : w.paired q t x) (hq : q.Regular x) (k : q.Local x)
    (hg : let f := w.fixed q t x - k.M
      f (q.E x)=0 → deriv f (q.E x)=0 → iteratedDeriv 2 f (q.E x)=0 →
        0 < iteratedDeriv 3 f (q.E x)) :
    let u := fun y => w.displacement q ((t,y),w.fit q (t,x))
    deriv u x=0 → iteratedDeriv 2 u x=0 → 0 < iteratedDeriv 3 u x := by
  dsimp only
  intro h₁ h₂
  let f := w.fixed q t x-k.M
  have hf : ContDiffAt ℝ ω f (q.E x) := (w.fixed_sm q h).sub (k.analytic hq).1.contDiffAt
  have he := w.pull q (t := t) k
  have h₀ : f (q.E x)=0 := sub_eq_zero.mpr ((w.value h).trans k.M_eq.symm)
  have hd : deriv f (q.E x)=0 := by
    rw [he.deriv_eq,((hf.differentiableAt (by simp)).hasDerivAt.comp x hq.E.differentiableAt.hasDerivAt).deriv] at h₁
    exact (mul_eq_zero.mp h₁).resolve_right hq.e.ne'
  have hv : ∀ i < 2, iteratedDeriv i f (q.E x)=0 := by
    intro i hi
    interval_cases i
    · simpa using h₀
    · simpa using hd
  have ht : iteratedDeriv 2 f (q.E x)=0 := by
    rw [he.iteratedDeriv_eq 2,precomp_leading (hf.of_le le_top) hq.E.contDiffAt hv] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hq.e.ne')
  have hw : ∀ i < 3, iteratedDeriv i f (q.E x)=0 := by
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ 2 by omega) with hi'|rfl
    · exact hv _ hi'
    exact ht
  rw [he.iteratedDeriv_eq 3,precomp_leading (hf.of_le le_top) hq.E.contDiffAt hw]
  exact mul_pos (pow_pos hq.e _) (hg h₀ hd ht)

end
end FourCycles.Shooting.Wing
