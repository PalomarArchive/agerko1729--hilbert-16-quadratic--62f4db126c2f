module

public import FourCycles.BelowBasin

@[expose] public section

/-!
# Counting below both roots when J is nonnegative

Three selected launch energies give a compact strip of
returning physical trajectories. The interior force stays
fixed while the exterior divided force increases.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting
variable {p : DoubleParams}

structure Selection (p : DoubleParams) where
  w : Basin p
  l : ℝ
  y : ℝ
  r : ℝ
  middle : y ∈ Ioo l r
  e : ∀ E ∈ Icc l r, ∃ v : Swing (left p).a (left p).b E (output (left p).a (left p).b E), v.h ≤ w.A
  i : ∀ E ∈ Icc l r, ∃ v : Swing (right p).a (right p).b E (output (right p).a (right p).b E), v.h ≤ w.B
  match_l : output (left p).a (left p).b l = output (right p).a (right p).b l
  match_y : output (left p).a (left p).b y = output (right p).a (right p).b y
  match_r : output (left p).a (left p).b r = output (right p).a (right p).b r
  low : ∃ (m : Plane) (t : ℝ) (d : p.BelowData w.s.hp m t), d.v.E = l

theorem selected (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L) (hV : 0 < p.V) {m : Plane}
    (hm : 0 < m.2) (hl : m.2 < 1) (h : 3 ≤ (p.field.nest m).encard) : Nonempty (Selection p) := by
  obtain ⟨hg,r₁,r₂,r₃,d₁,d₂,d₃,hx,hy⟩ := selection p hp m hm hl h
  let w := basin d₃ hg hq hL hV
  obtain ⟨⟨e₁,_⟩,⟨i₁,_⟩⟩ := swings d₁
  obtain ⟨⟨e₂,_⟩,⟨i₂,_⟩⟩ := swings d₂
  obtain ⟨⟨e₃,he⟩,⟨i₃,hi⟩⟩ := swings d₃
  refine ⟨⟨w,d₁.v.E,d₂.v.E,d₃.v.E,⟨hx,hy⟩,?_,?_,e₁.output.trans i₁.output.symm,
    e₂.output.trans i₂.output.symm,e₃.output.trans i₃.output.symm,⟨m,r₁,d₁,rfl⟩⟩⟩
  · intro E hE
    have hd : Shooting.Strip (left p).a (fun _ => (left p).b) 0 w.A := by
      have ht := (w.boosted 0).signs 0 ⟨le_rfl,le_rfl⟩
      rw [boost_zero] at ht
      exact ⟨fun _ _ => Smooth.const (fun _ h => (w.cf h).1) (fun _ h => (w.cf h).2),fun _ _ => ht⟩
    exact hd.fill (t := 0) ⟨le_rfl,le_rfl⟩ e₁ e₃ he.le hE
  intro E hE
  exact w.tail.strip.fill (t := 0) ⟨le_rfl,le_rfl⟩ i₁ i₃ hi.le hE

namespace Selection
variable (z : Selection p)
include z

theorem nonnegative_false (hj : 0 ≤ J p) : False := by
  let i := output (right p).a (right p).b
  let g := gap (left p).a (left p).b i
  let w := z.w
  have hi (E : ℝ) (hE : E ∈ Icc z.l z.r) : ContDiffAt ℝ ω i E := by
    obtain ⟨v,hv⟩ := z.i E hE
    exact w.tail.regular v hv
  have hm (E : ℝ) (hE : E ∈ Icc z.l z.r) :
      ∃ v : Swing (left p).a (boost (left p).a (left p).b 0) E (output (left p).a (boost (left p).a (left p).b 0) E),
        v.h ≤ w.A := by rw [boost_zero]; exact z.e E hE
  have hc (s : ℝ) (hs : 0 ≤ s) (E : ℝ) (hE : E ∈ Icc z.l z.r)
      (v : Swing (left p).a (boost (left p).a (left p).b s) E (i E)) (hv : v.h ≤ w.A)
      (hn : deriv (g s) E = 0) : 0 < deriv (deriv (g s)) E := by
    obtain ⟨u,hu⟩ := z.i E hE
    apply (w.landscape hj hs).bend w.tail u hu v hv _ hn
    intro x hx
    obtain ⟨ha,hb⟩ := w.cf (Icc_subset_Icc_right hv hx)
    exact hb.sub (contDiffAt_const.mul ha)
  have ht (E : ℝ) (hE : E ∈ Icc z.l z.r) (he : i E = E) : 1 < deriv i E := by
    obtain ⟨v,hv⟩ := z.i E hE
    exact w.tail.equal_speeds v hv he
  have hreg : FourCycles.Strip.Regular g 0 0 z.l z.r := by
    apply Shooting.regular
    · intro s hs E hE
      have h : s = 0 := le_antisymm hs.2 hs.1
      subst s
      obtain ⟨v,hv⟩ := hm E hE
      have he := (v.smooth (p := (0,E)) (((w.boosted 0).smooth 0 hs).of_le hv)).1
      exact ((hi E hE).comp (0,E) contDiffAt_snd).sub he
    intro s hs E hE he hd
    have h : s = 0 := le_antisymm hs.2 hs.1
    subst s
    have vv := hm E hE
    rw [←sub_eq_zero.mp he] at vv
    exact hc 0 le_rfl E hE vv.choose vv.choose_spec hd
  have hh (E : ℝ) (hE : output (left p).a (left p).b E = i E) : g 0 E = 0 := by
    unfold g gap
    rw [boost_zero,hE,sub_self]
  have hg := three_gap hreg ⟨le_rfl,le_rfl⟩ z.middle (hh _ z.match_l).le (hh _ z.match_r).le (hh _ z.match_y)
  exact no_gap (fun _ hx => w.drag hx) (fun R _ => w.boosted R) (fun E hE => ⟨_,hm E hE⟩) hi ht hc hg

end Selection

theorem nonnegative_count (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L) (hV : 0 < p.V) (hj : 0 ≤ J p)
    {m : Plane} (hm : 0 < m.2) (hl : m.2 < 1) : ¬ 3 ≤ (p.field.nest m).encard := by
  intro hn
  exact (selected hp hq hL hV hm hl hn).some.nonnegative_false hj

end
end FourCycles.DoubleParams.Below
