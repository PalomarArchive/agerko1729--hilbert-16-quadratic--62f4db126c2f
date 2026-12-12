module

public import FourCycles.SlidePattern

@[expose] public section

/-!
# Four simple matches force a separated pair of sublevel points

The exterior is normalized by energy to read the derivatives of the
matches and by duration to continue the separated pair.
-/
namespace FourCycles.Slide
open Set Filter
open scoped Topology
noncomputable section

def pick (e : Graph) (h : ℝ) := Function.invFunOn e.E (Ioo 0 h)
def D (i e : Graph) (h x : ℝ) := e.N (pick e h (i.E x))-i.N x
def roots (i e : Graph) (h : ℝ) : Set ℝ :=
  {x | ∃ y ∈ Ioo 0 h, e.E y=i.E x ∧ e.N y=i.N x ∧ e.duration y ≠ i.duration x}

variable {i e : Graph} {h a b c d x y : ℝ}

theorem regular_inc {S : Set ℝ} (hc : Convex ℝ S) (hi : ∀ x ∈ S, i.Regular x) :
    StrictMonoOn i.E S := by
  exact strictMonoOn_of_deriv_pos hc (fun t ht => (hi t ht).E.continuousAt.continuousWithinAt)
    (fun t ht => (hi _ (interior_subset ht)).e)

theorem pick_local (he : StrictMonoOn e.E (Ioo 0 h)) (hy : y ∈ Ioo 0 h)
    (w : e.Local y) : pick e h =ᶠ[𝓝 (e.E y)] w.i := by
  have hh : Ioo 0 h ∈ 𝓝 (w.i (e.E y)) := by rw [w.value]; exact isOpen_Ioo.mem_nhds hy
  filter_upwards [w.smooth.continuousAt.eventually_mem hh,w.right] with x hx hr
  have hi : pick e h (e.E (w.i x))=w.i x := he.injOn.leftInvOn_invFunOn hx
  change e.E (w.i x)=x at hr
  rwa [hr] at hi

theorem matched_d (hi : i.Regular x) (he : ∀ t ∈ Ioo 0 h, e.Regular t)
    (hy : y ∈ Ioo 0 h) (hm : e.E y=i.E x) :
    D i e h x=e.N y-i.N x ∧
    HasDerivAt (D i e h) ((Real.exp (-e.duration y)-Real.exp (-i.duration x))*deriv i.E x) x := by
  obtain ⟨u⟩ := (he y hy).exists_local
  have hu := pick_local (regular_inc (convex_Ioo _ _) he) hy u
  have hv : (e.N ∘ pick e h) =ᶠ[𝓝 (e.E y)] u.M :=
    hu.mono fun _ h => congrArg e.N h
  have ht := (u.analytic (he y hy)).1.differentiableAt.hasDerivAt.congr_of_eventuallyEq hv
  rw [(u.energy (he y hy)).eq_of_nhds,u.τ_eq,hm] at ht
  constructor
  · unfold D
    rw [←hm,hu.eq_of_nhds,u.value]
  apply ((ht.comp x hi.E.differentiableAt.hasDerivAt).sub hi.N.differentiableAt.hasDerivAt).congr_deriv
  have hh : Real.exp (-i.duration x)=deriv i.N x/deriv i.E x := by
    unfold Graph.duration
    rw [neg_neg,Real.exp_log (div_pos hi.n hi.e)]
  rw [hh,sub_mul,div_mul_cancel₀ _ hi.e.ne']

theorem simple (hi : i.Regular x) (he : ∀ t ∈ Ioo 0 h, e.Regular t)
    (hx : x ∈ roots i e h) : D i e h x=0 ∧ deriv (D i e h) x ≠ 0 := by
  obtain ⟨y,hy,hm,hn,hd⟩ := hx
  obtain ⟨hh,ht⟩ := matched_d hi he hy hm
  refine ⟨by rw [hh,hn,sub_self],?_⟩
  rw [ht.deriv]
  apply mul_ne_zero _ hi.e.ne'
  exact sub_ne_zero.mpr (fun h' => hd (neg_inj.mp (Real.exp_injective h')))

theorem bracket (had : a ≤ d) (ha : a ∈ roots i e h) (hd : d ∈ roots i e h)
    (hi : ∀ x ∈ Icc a d, i.Regular x) (he : ∀ x ∈ Ioo 0 h, e.Regular x) (hx : x ∈ Icc a d) :
    ∃ y ∈ Ioo 0 h, e.E y=i.E x := by
  obtain ⟨u,hu,hu',_⟩ := ha
  obtain ⟨v,hv,hv',_⟩ := hd
  have hm := (regular_inc (convex_Icc _ _) hi).monotoneOn
  have hs : i.E x ∈ Icc (e.E u) (e.E v) := by
    rw [hu',hv']
    exact ⟨hm ⟨le_rfl,had⟩ hx hx.1,hm hx ⟨had,le_rfl⟩ hx.2⟩
  have hvu := ((regular_inc (convex_Ioo _ _) he).le_iff_le hu hv).mp (hs.1.trans hs.2)
  have sub : Icc u v ⊆ Ioo 0 h := fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hv.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hvu
    (fun t ht => (he t (sub ht)).E.continuousAt.continuousWithinAt) hs
  exact ⟨t,sub ht,he⟩

theorem pattern_of_four (hab : a<b) (hbc : b<c) (hcd : c<d)
    (ha : a ∈ roots i e h) (hb : b ∈ roots i e h) (hc : c ∈ roots i e h) (hd : d ∈ roots i e h)
    (hi : ∀ x ∈ Icc a d, i.Regular x) (he : ∀ x ∈ Ioo 0 h, e.Regular x)
    (hp : ∀ x ∈ Icc a d, 0 < i.E x ∧ 0 < i.N x) (ho : Face e.path h) :
    ∃ u v w, a ≤ u ∧ u < v ∧ v < w ∧ w ≤ d ∧
      gap i.path (target e.path h) u ≤ 0 ∧ 0 < gap i.path (target e.path h) v ∧
      gap i.path (target e.path h) w ≤ 0 ∧
      0 < i.duration u ∧ 0 < i.duration v ∧ 0 < i.duration w := by
  have had := (hab.trans (hbc.trans hcd)).le
  let f := D i e h
  have step (x : ℝ) (hx : x ∈ Icc a d) : DifferentiableAt ℝ f x ∧
      ∃ y ∈ Ioo 0 h, e.E y=i.E x ∧ f x=e.N y-i.N x ∧
      (0 ≤ deriv f x ↔ e.path.t y ≤ i.path.t x) ∧
      (deriv f x=0 → e.path.t y=i.path.t x) := by
    obtain ⟨y,hy,hE⟩ := bracket had ha hd hi he hx
    obtain ⟨hN,hs⟩ := matched_d (hi _ hx) he hy hE
    refine ⟨hs.differentiableAt,y,hy,hE,hN,?_,?_⟩
    · rw [hs.deriv,mul_nonneg_iff_of_pos_right (hi _ hx).e,sub_nonneg,Real.exp_le_exp,neg_le_neg_iff]
      rfl
    · rw [hs.deriv]
      intro hzero
      exact neg_inj.mp (Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
        (hi _ hx).e.ne')))
  have plus (x : ℝ) (hx : x ∈ Icc a d) (hd : 0 ≤ deriv f x) : 0 < i.duration x := by
    obtain ⟨y,hy,_,_,hu,_⟩ := (step x hx).2
    exact (ho.pos y hy).trans_le (hu.mp hd)
  have hh := simple (hi b ⟨hab.le,(hbc.trans hcd).le⟩) he hb
  obtain ⟨x,y,z,h₁,h₂,h₃,h₄,hx,hy,hz⟩ := peaks hab hbc hcd (fun x hx => (step x hx).1)
    (simple (hi a ⟨le_rfl,had⟩) he ha).1 hh.1 (simple (hi c ⟨(hab.trans hbc).le,hcd.le⟩) he hc).1
    (simple (hi d ⟨had,le_rfl⟩) he hd).1 hh.2
  have ix : x ∈ Icc a d := ⟨h₁,(h₂.trans h₃).le.trans h₄⟩
  have iy : y ∈ Icc a d := ⟨h₁.trans h₂.le,h₃.le.trans h₄⟩
  have iz : z ∈ Icc a d := ⟨iy.1.trans h₃.le,h₄⟩
  obtain ⟨hn,hp'⟩ := signs ho (fun x hx => ⟨(hp _ hx).1,(hp _ hx).2,(step x hx).2⟩)
  exact ⟨x,y,z,h₁,h₂,h₃,h₄,hn x ix hx.1 hx.2,hp' y iy hy.1 hy.2,hn z iz hz.1 hz.2,
    plus x ix hx.2,plus y iy hy.2.ge,plus z iz hz.2⟩

end
end FourCycles.Slide
