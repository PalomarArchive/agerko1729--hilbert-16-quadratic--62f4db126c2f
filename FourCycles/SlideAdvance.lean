module

public import FourCycles.SlidePattern
public import FourCycles.ShotAnalytic

@[expose] public section

/-!
# Continuation of the response gap toward an affine exterior

All parameters here index *exterior sections*. At fixed interior
turn the comparison is by the duration and speed asymmetry. The
matching exterior need not have the same launch energy.
-/
namespace FourCycles.Slide
open Set Filter
open scoped Topology ContDiff
noncomputable section

def compare (i : Path) (v : ℝ → Path) (h : ℝ) (q : Plane) := gap i (target (v q.1) h) q.2

variable {i : Path} {v : ℝ → Path} {a b l r h : ℝ}

def progress (v : ℝ → Path) (h a b : ℝ) : Prop :=
  ∀ s ∈ Ico a b, ∀ t > 0, ∀ᶠ u in 𝓝[>] s, (target (v s) h).z t < (target (v u) h).z t

structure InteriorPath (i : Path) (l r : ℝ) : Prop where
  pos : ∀ x ∈ Icc l r, 0 < i.t x
  time : ∀ x ∈ Icc l r, AnalyticAt ℝ i.t x
  value : ∀ x ∈ Icc l r, AnalyticAt ℝ i.z x
  motion : ∀ x ∈ Icc l r, ∀ᶠ u in 𝓝 x, Motion i u

theorem interior_of_sample {d : Graph} (hs : ∀ x ∈ Icc l r, Nonempty (Sample d x (d.duration x))) :
    InteriorPath d.path l r := by
  have hv (x : ℝ) (hx : x ∈ Icc l r) := (hs x hx).some
  refine ⟨?_,fun _ hx => (hv _ hx).regular.τ,?_,fun _ hx => (hv _ hx).motion⟩
  · intro x hx
    let k := hv x hx
    exact k.arc.duration_pos.trans_eq k.actual.clock
  intro x hx
  let k := hv x hx
  have hn := k.arc.n_pos
  have hp := hn.trans k.arc.p_gt
  have h₁ : 0 < d.E x := by rw [k.arc.launch]; positivity
  have h₂ : 0 < d.N x := by rw [←k.i.M_eq,k.arc.terminal]; positivity
  have he := k.regular.E.contDiffAt (n := ω)
  have hd := k.regular.N.contDiffAt (n := ω)
  have h₃ : 0 < speed (d.E x)+speed (d.N x) := by unfold speed; positivity
  change AnalyticAt ℝ (fun u => Response.z (speed (d.E u)) (speed (d.N u))) x
  have hi : ContDiffAt ℝ ω (fun u => speed (d.E u)) x :=
    (contDiffAt_const.mul he).sqrt (by positivity)
  have ho : ContDiffAt ℝ ω (fun u => speed (d.N u)) x :=
    (contDiffAt_const.mul hd).sqrt (by positivity)
  exact ((hi.sub ho).div (hi.add ho) h₃.ne').analyticAt

def curvatureOrder (i : Path) (v : ℝ → Path) (h a b l r : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ x ∈ Icc l r, ∀ y ∈ Ioo 0 h,
    (v s).t y = i.t x → i.z x=(v s).z y → i.u x=(v s).u y → i.g x < (v s).g y

theorem Panel.comparison (p : Panel v (Icc a b) h) (q : InteriorPath i l r)
    (hc : curvatureOrder i v h a b l r) :
    Strip.Regular (row (compare i v h) a b) a b l r := by
  apply regular_of_germ
  · intro s hs x hx
    have hi : germ (Icc a b) (fun q : Plane => i.t q.2) (s,x) :=
      germ_of_analytic (((q.time x hx).contDiffAt.comp (s,x) contDiffAt_snd).analyticAt)
    have hj : germ (Icc a b) (fun q : Plane => i.z q.2) (s,x) :=
      germ_of_analytic (((q.value x hx).contDiffAt.comp (s,x) contDiffAt_snd).analyticAt)
    exact hj.sub ((p.profile hs (q.pos x hx)).comp hi hs)
  intro s hs x hx he hd
  have ht := q.pos x hx
  have ho : ∀ᶠ u in 𝓝 (i.t x), Unit (target (v s) h) u :=
    (eventually_gt_nhds ht).mono fun _ hu => p.unit hs hu
  exact strict_of_compare (q.motion x hx) ho
    (hc s hs x hx _ ((p.ok s hs).in_range ht) ((p.ok s hs).right ht)) he hd

theorem panel_opens (q : InteriorPath i l r) (hm : progress v h a b) :
    Strip.opens (row (compare i v h) a b) a b l r := by
  intro s hs x hx he z w hz hw
  change gap i (target (v (clamp a b s)) h) x=0 at he
  rw [clamp_eq ⟨hs.1,hs.2.le⟩] at he
  filter_upwards [hm s hs _ (q.pos x hx),Ioo_mem_nhdsGT hs.2] with t ht hj
  refine ⟨x,hx,hz,hw,?_⟩
  change gap i (target (v (clamp a b t)) h) x < 0
  rw [clamp_eq ⟨hs.1.trans hj.1.le,hj.2.le⟩]
  exact sub_neg.mpr ((sub_eq_zero.mp he).trans_lt ht)

theorem Panel.persist (p : Panel v (Icc a b) h) (q : InteriorPath i l r) (hab : a ≤ b)
    (hm : progress v h a b) (hc : curvatureOrder i v h a b l r)
    (hf : pattern (gap i (target (v a) h)) l r) : pattern (gap i (target (v b) h)) l r := by
  have eq (s : ℝ) (hs : s ∈ Icc a b) :
      Strip.gap (row (compare i v h) a b) l r s ↔ pattern (gap i (target (v s) h)) l r := by
    unfold Strip.gap pattern row compare
    rw [clamp_eq hs]
  exact (eq b ⟨hab,le_rfl⟩).mp ((p.comparison q hc).persist (panel_opens q hm) hab
    ((eq a ⟨le_rfl,hab⟩).mpr hf))

end
end FourCycles.Slide
