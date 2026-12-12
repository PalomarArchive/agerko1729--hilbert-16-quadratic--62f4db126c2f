module

public import FourCycles.SimpleShots
public import FourCycles.ShotExtend

@[expose] public section

/-!
# Four simple matches and the interval between their turns

A mark at distance w from the section lies strictly inside
each turn. Beyond the mark the strict restoring inequality
allows one to fill the interval between the extreme matches.
-/
namespace FourCycles.Slide
open Set
noncomputable section

variable {c : Perko.Chart} {s e : Response.Side c} {a w H : ℝ}

theorem Active.energies (h : Active s a) : 0 < (graph s).E a ∧ 0 < (graph s).N a := by
  let z := h.datum.arc
  have hn := z.n_pos
  have hp := hn.trans z.p_gt
  constructor
  · rw [z.launch]; positivity
  rw [←h.index.M_eq,z.terminal]; positivity

structure Matches (s e : Response.Side c) (w H : ℝ) where
  L : ℝ
  b : ℝ
  d : ℝ
  R : ℝ
  beyond : w < L
  first : L<b
  middle : b<d
  last : d<R
  roots : ∀ x ∈ ({L,b,d,R} : Set ℝ), x ∈ Slide.roots (graph s) (graph e) H
  active : ∀ x ∈ Icc L R, Active s x
  restore : ∀ x ∈ Ioc w R, s.e*c.R (s.y x) < 0
  before : ∀ x ∈ Ico 0 w, 0 < s.e*c.R (s.y x)

theorem Matches.lt (u : Matches s e w H) : u.L < u.R := u.first.trans (u.middle.trans u.last)

open Filter
open scoped Topology

theorem Matches.b_sign (u : Matches s e w H) (hw : 0 < w) :
    0 ≤ s.a 0 ∧ 0 < s.b 0 ∧ ∀ x ∈ Icc 0 w, 0 ≤ s.b x := by
  let k := u.active u.R ⟨u.lt.le,le_rfl⟩
  have hi : w ≤ u.R := (u.beyond.trans u.lt).le
  have hb (x : ℝ) (hx : x ∈ Ico 0 w) : 0 < s.b x := by
    have hy := k.toReturning.rows x ⟨hx.1,hx.2.le.trans hi⟩
    unfold Response.Side.b
    rw [mul_right_comm]
    exact div_pos (mul_pos (u.before x hx) (sq_pos_of_ne_zero (s.weight_ne _))) hy
  refine ⟨?_,hb 0 ⟨le_rfl,hw⟩,?_⟩
  · have hy := k.toReturning.rows 0 ⟨le_rfl,k.pos.le⟩
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ s.a x :=
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 u.R from Ioo_mem_nhdsGT k.pos).mono
        fun x hx => (k.damping x (Ioo_subset_Ioc_self hx)).le
    exact ge_of_tendsto ((s.smooth_a hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  intro x hx
  rcases hx.2.lt_or_eq with h|he
  · exact (hb x ⟨hx.1,h⟩).le
  rw [he]
  have hy := k.toReturning.rows w ⟨hw.le,hi⟩
  have he : ∀ᶠ x in 𝓝[<] w, 0 ≤ s.b x :=
    (show ∀ᶠ x in 𝓝[<] w, x ∈ Ioo 0 w from Ioo_mem_nhdsLT hw).mono
      fun x hx => (hb x ⟨hx.1.le,hx.2⟩).le
  exact ge_of_tendsto ((s.smooth_b hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he

theorem Matches.pattern (u : Matches s e w H) (h : Face (graph e).path H)
    (he : ∀ x ∈ Ioo 0 H, Active e x) :
    Slide.pattern (gap (graph s).path (target (graph e).path H)) u.L u.R := by
  obtain ⟨x,y,z,hx,hy,hz,hz',ha,hb,hc,_⟩ := pattern_of_four u.first u.middle u.last
    (u.roots _ (by simp)) (u.roots _ (by simp)) (u.roots _ (by simp)) (u.roots _ (by simp))
    (fun _ hx => (u.active _ hx).regular) (fun _ hx => (he _ hx).regular)
    (fun _ hx => (u.active _ hx).energies) h
  exact ⟨x,y,z,hx,hy,hz,hz',ha,hb,hc⟩

end
end FourCycles.Slide

namespace FourCycles.Saddle
open Set Slide
noncomputable section
variable {p : Params} {m : Plane}

theorem source_matches (hp : p.saddleRange) (hm : 0 < m.2) (h : 4 ≤ (p.field.hyperbolicNest m).encard) :
    ∃ v : Matches (Measure.upper p) (Measure.lower p) (m.2-p.A) p.A,
      ∀ x ∈ ({v.L,v.b,v.d,v.R} : Set ℝ), ∃ Γ ∈ p.field.hyperbolicNest m,
        ∃ u : SimpleShots p m Γ, u.upper=x := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,hh⟩ := four_simple_shots hp hm h true
  obtain ⟨_,_,u,hu⟩ := hh a (by simp)
  obtain ⟨_,_,v,hv⟩ := hh d (by simp)
  change u.upper=a at hu
  change v.upper=d at hv
  have hi : m.2-p.A < a := by rw [←hu]; linarith only [u.inside.2]
  have hr : ∀ x ∈ Ioc (m.2-p.A) d, (Measure.upper p).e*(chart p).back.R ((Measure.upper p).y x)<0 := by
    intro x hx
    rw [Perko.Chart.back_force,chart_R]
    change 1*p.R (p.A+1*x)<0
    rw [one_mul,one_mul]
    apply v.up
    rw [hv]
    constructor <;> linarith only [hx.1,hx.2]
  refine ⟨⟨a,b,c,d,hi,h₁,h₂,h₃,?_,(hu ▸ u.high).fill (hv ▸ v.high)
    (fun _ hx => hr _ ⟨hi.trans_le hx.1,hx.2⟩),hr,?_⟩,hh⟩
  · intro x hx
    obtain ⟨_,_,w,hw⟩ := hh x hx
    exact hw ▸ w.source_root
  intro x hx
  rw [Perko.Chart.back_force,chart_R]
  change 0 < 1*p.R (p.A+1*x)
  rw [one_mul,one_mul]
  apply u.down
  constructor <;> linarith only [hx.1,hx.2,u.low.pos]

theorem source_four (hp : p.saddleRange) (hm : 0 < m.2) (h : 4 ≤ (p.field.hyperbolicNest m).encard) :
    Nonempty (Matches (Measure.upper p) (Measure.lower p) (m.2-p.A) p.A) := by
  obtain ⟨v,_⟩ := source_matches hp hm h
  exact ⟨v⟩

theorem sink_four (hp : p.saddleRange) (hm : 0 < m.2) (h : 4 ≤ (p.field.hyperbolicNest m).encard)
    {H : ℝ} (hv : ∀ Γ ∈ p.field.hyperbolicNest m, ∀ v : SimpleShots p m Γ, v.upper < H) :
    Nonempty (Matches (Measure.lower p) (Measure.upper p) (p.A-m.2) H) := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,hh⟩ := four_simple_shots hp hm h false
  obtain ⟨_,_,u,hu⟩ := hh a (by simp)
  obtain ⟨_,_,v,hv'⟩ := hh d (by simp)
  change u.lower=a at hu
  change v.lower=d at hv'
  have hi : p.A-m.2 < a := by rw [←hu]; linarith only [u.inside.1]
  have hr : ∀ x ∈ Ioc (p.A-m.2) d, (Measure.lower p).e*(chart p).back.R ((Measure.lower p).y x)<0 := by
    intro x hx
    rw [Perko.Chart.back_force,chart_R]
    change (-1)*p.R (p.A+(-1)*x)<0
    rw [neg_one_mul,neg_one_mul]
    apply neg_neg_of_pos
    apply v.down
    rw [hv']
    constructor <;> linarith only [hx.1,hx.2]
  refine ⟨⟨a,b,c,d,hi,h₁,h₂,h₃,?_,(hu ▸ u.low).fill (hv' ▸ v.low)
    (fun _ hx => hr _ ⟨hi.trans_le hx.1,hx.2⟩),hr,?_⟩⟩
  · intro x hx
    obtain ⟨Γ,hΓ,w,hw⟩ := hh x hx
    exact hw ▸ w.sink_root (hv _ hΓ w)
  intro x hx
  rw [Perko.Chart.back_force,chart_R]
  change 0 < (-1)*p.R (p.A+(-1)*x)
  rw [neg_one_mul,neg_one_mul]
  apply neg_pos.mpr
  apply u.up
  constructor <;> linarith only [hx.1,hx.2,u.high.pos]

end
end FourCycles.Saddle
