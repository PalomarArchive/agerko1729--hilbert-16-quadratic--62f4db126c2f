module

public import FourCycles.SlidePanel

@[expose] public section

/-!
# The sign pattern forced by four distinct matches

Two ordered zeros with nonnegative derivative lie in the first and
last pair. Simplicity of the second of the four selected matches
forces a positive interior maximum between these two zeros.
-/
namespace FourCycles.Slide
open Set Filter
open scoped Topology
noncomputable section

variable {f : ℝ → ℝ} {a b c d : ℝ}

theorem weak_up (hab : a < b) (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (ha : f a=0) (hb : f b=0) : ∃ x ∈ Icc a b, f x=0 ∧ 0 ≤ deriv f x := by
  by_contra! hn
  have hm := Excursion.upcross (f := -f) hab (fun x hx => (hf x hx).neg)
    (fun x hx he => by
      rw [(hf x hx).hasDerivAt.neg.deriv]
      exact neg_pos.mpr (hn x hx (neg_eq_zero.mp he))) (by simp [ha])
  simp [hb] at hm

theorem peaks (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hf : ∀ x ∈ Icc a d, DifferentiableAt ℝ f x)
    (ha : f a=0) (hb : f b=0) (hc : f c=0) (hd : f d=0) (hu : deriv f b ≠ 0) :
    ∃ x y z, a ≤ x ∧ x < y ∧ y < z ∧ z ≤ d ∧
      (f x=0 ∧ 0 ≤ deriv f x) ∧ (0 < f y ∧ deriv f y=0) ∧ (f z=0 ∧ 0 ≤ deriv f z) := by
  obtain ⟨u,h₁,h₀,hu'⟩ := weak_up hab (fun x hx => hf x ⟨hx.1,hx.2.trans (hbc.trans hcd).le⟩) ha hb
  obtain ⟨v,h₂,hv,hv'⟩ := weak_up hcd (fun x hx => hf x ⟨(hab.trans hbc).le.trans hx.1,hx.2⟩) hc hd
  have hi : b < v := hbc.trans_le h₂.1
  have hm : ∃ x ∈ Ioo u v, 0 < f x := by
    rcases lt_or_gt_of_ne hu with hl | hl
    · have he : u < b := h₁.2.lt_of_ne (fun he => hl.not_ge (he ▸ hu'))
      have hh := eventually_nhdsWithin_sign_eq_of_deriv_neg hl hb
      have hj : ∀ᶠ x in 𝓝[<] b, x ∈ Ioo u b := Ioo_mem_nhdsLT he
      obtain ⟨x,hx,hk⟩ := (hj.and (hh.filter_mono nhdsWithin_le_nhds)).exists
      rw [sign_pos (sub_pos.mpr hx.2),sign_eq_one_iff] at hk
      exact ⟨x,⟨hx.1,hx.2.trans hi⟩,hk⟩
    have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hl hb
    have hj : ∀ᶠ x in 𝓝[>] b, x ∈ Ioo b v := Ioo_mem_nhdsGT hi
    obtain ⟨x,hx,hk⟩ := (hj.and (hh.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_pos (sub_pos.mpr hx.1),sign_eq_one_iff] at hk
    exact ⟨x,⟨h₁.2.trans_lt hx.1,hx.2⟩,hk⟩
  obtain ⟨x,hx,hp⟩ := hm
  obtain ⟨y,hy,hym⟩ := isCompact_Icc.exists_isMaxOn ⟨x,Ioo_subset_Icc_self hx⟩
    (fun k hk => (hf k ⟨h₁.1.trans hk.1,hk.2.trans h₂.2⟩).continuousAt.continuousWithinAt)
  have ht := hp.trans_le (hym (Ioo_subset_Icc_self hx))
  have hl : u < y := hy.1.lt_of_ne (fun he => ht.ne' (he ▸ h₀))
  have hr : y < v := hy.2.lt_of_ne (fun he => ht.ne' (he.symm ▸ hv))
  exact ⟨u,y,v,h₁.1,hl,hr,h₂.2,⟨h₀,hu'⟩,⟨ht,(hym.isLocalMax (Icc_mem_nhds hl hr)).deriv_eq_zero⟩,hv,hv'⟩

def pattern (f : ℝ → ℝ) (l r : ℝ) := ∃ x y z, l ≤ x ∧ x < y ∧ y < z ∧ z ≤ r ∧
  f x ≤ 0 ∧ 0 < f y ∧ f z ≤ 0

theorem ratio_anti {P N M : ℝ} (hP : 0 < P) (hN : 0 < N) (h : N < M) :
    Response.z (speed P) (speed M) < Response.z (speed P) (speed N) := by
  have hp : 0 < speed P := by unfold speed; positivity
  have hn : 0 < speed N := by unfold speed; positivity
  have hm : speed N < speed M := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  linarith only [mul_lt_mul_of_pos_left hm hp]

theorem Face.rises {v : Path} {h : ℝ} (o : Face v h) : StrictMonoOn (target v h).z (Ioi 0) := by
  have hi : StrictMonoOn v.z (Ioo 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (o.motion _ hx).value.continuousAt.continuousWithinAt)
    intro x hx
    rw [(o.motion _ (interior_subset hx)).value.deriv]
    exact mul_pos (o.motion _ (interior_subset hx)).pos (o.advance _ (interior_subset hx))
  intro t ht u hu he
  apply hi (o.in_range ht) (o.in_range hu)
  rwa [←o.inc.lt_iff_lt (o.in_range ht) (o.in_range hu),o.right ht,o.right hu]

/-- At the two weak upward crossings the matched clock is no larger
than the interior duration. At the separating maximum the durations
agree but the returned energies are strictly ordered. -/
theorem signs {i e : Graph} {l r h : ℝ} (o : Face e.path h)
    (read : ∀ x ∈ Icc l r, 0 < i.E x ∧ 0 < i.N x ∧ ∃ y ∈ Ioo 0 h,
      e.E y=i.E x ∧ f x=e.N y-i.N x ∧
      (0 ≤ deriv f x ↔ e.path.t y ≤ i.path.t x) ∧
      (deriv f x=0 → e.path.t y=i.path.t x)) :
    (∀ x ∈ Icc l r, f x=0 → 0 ≤ deriv f x → gap i.path (target e.path h) x ≤ 0) ∧
    (∀ x ∈ Icc l r, 0 < f x → deriv f x=0 → 0 < gap i.path (target e.path h) x) := by
  constructor
  · intro x hx h₀ hd
    obtain ⟨_,_,y,hy,he,hn,ht,_⟩ := read x hx
    have hl := ht.mp hd
    have hp := o.pos y hy
    have hh := o.rises.monotoneOn hp (hp.trans_le hl) hl
    rw [o.equal hy] at hh
    have hm : e.path.z y=i.path.z x := by
      have h : e.N y=i.N x := by linarith
      simp only [Graph.path,he,h]
    exact sub_nonpos.mpr (hm ▸ hh)
  intro x hx h₀ hd
  obtain ⟨hE,hN,y,hy,he,hn,_,ht⟩ := read x hx
  unfold gap
  rw [←ht hd,o.equal hy]
  apply sub_pos.mpr
  change Response.z (speed (e.E y)) (speed (e.N y)) < Response.z (speed (i.E x)) (speed (i.N x))
  rw [he]
  exact ratio_anti hE hN (by linarith)

end
end FourCycles.Slide
