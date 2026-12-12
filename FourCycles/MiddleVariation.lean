module

public import FourCycles.MiddleVary
public import FourCycles.SwingVariation

@[expose] public section

/-! # Strict variation of the middle-chart deformation (Section 8.3) -/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Shooting.Wing
noncomputable section
variable (w : Wing) {B s h x : ℝ}

theorem track_smooth {p : ℝ → Plane} (hp : ContDiffAt ℝ ω p B) (hl : h < w.L) :
    Smooth w.a (fun t => w.F (p t)) B h := by
  intro x hx
  have hi : ContDiffAt ℝ ω (fun q : Plane => (p q.1,q.2)) (B,x) :=
    (hp.comp (B,x) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
  have he : x ∈ Ico 0 w.L := ⟨hx.1,hx.2.trans_lt hl⟩
  have hforce := (w.analytic (p B) he).comp (B,x) hi
  exact ⟨w.smoothA _ he,hforce⟩

theorem increasing_proof : w.increasing := by
  intro B E H s hm
  obtain ⟨z,hz⟩ := hm
  let f := fun s => w.F (B,s)
  have hs : Smooth w.a f s z.h := w.track_smooth (p := fun s => (B,s)) (by fun_prop) hz
  have hd (x) (hx : x ∈ Ioc 0 z.h) := w.pos x ⟨hx.1,hx.2.trans_lt hz⟩
  have hφ (x : ℝ) : φ f s x = w.a x := by
    have h : HasDerivAt (fun t => f t x) (-w.a x) s := by
      exact (((hasDerivAt_id' s).mul_const (w.a x)).const_sub
        (B*w.b x+(B-1)*w.γ*w.G x*w.a x)).congr_deriv (by ring)
    rw [φ,h.deriv,neg_neg]
  exact z.variation_pos hs hd (fun x hx => (hφ x).symm ▸ hd x (Ioo_subset_Ioc_self hx))

theorem track_force {ν : ℝ → ℝ} (hn : ContDiffAt ℝ ω ν B) (hx : x ∈ Ioo 0 w.L) :
    φ (fun t => w.F (t,ν t)) B x/w.a x = w.J x + deriv ν B := by
  have he : (fun t => w.F (t,ν t) x) = fun t => -w.a x*(w.γ*w.G x+t*w.J x + ν t) := by
    ext t
    exact w.fold hx
  have hd := ((((hasDerivAt_id' B).mul_const (w.J x)).const_add (w.γ*w.G x)).add
    (hn.differentiableAt (by simp)).hasDerivAt).const_mul (-w.a x)
  have h : HasDerivAt (fun t => w.F (t,ν t) x) (-w.a x*(w.J x + deriv ν B)) B := by
    rw [he]
    exact hd.congr_deriv (by ring)
  have hpos := (w.pos _ hx).ne'
  unfold φ
  change -deriv (fun t => w.F (t,ν t) x) B/w.a x = _
  rw [h.deriv]
  field_simp

theorem ordered_proof (hu : ∀ (B s E l : ℝ), B ∈ Ioc 0 1 → l < w.L →
    ∀ d : Data w.a (w.F (B,s)) E l, d.curve.Upward) : w.ordered := by
  intro B E H hB ν hn hm hv
  obtain ⟨z,hz⟩ := hm
  let f := fun t => w.F (t,ν t)
  have hs : Smooth w.a f B z.h := w.track_smooth (p := fun t => (t,ν t)) (contDiffAt_id.prodMk hn) hz
  have hd (x) (hx : x ∈ Ioc 0 z.h) := w.pos x ⟨hx.1,hx.2.trans_lt hz⟩
  have hf : StrictMonoOn (fun x => φ f B x / w.a x) (Ioo 0 z.h) := by
    intro x hx y hy hxy
    have h₁ : x ∈ Ioo 0 w.L := ⟨hx.1,hx.2.trans hz⟩
    have h₂ : y ∈ Ioo 0 w.L := ⟨hy.1,hy.2.trans hz⟩
    dsimp only [f]
    rw [w.track_force hn h₁,w.track_force hn h₂]
    exact add_lt_add_left (w.increase h₁ h₂ hxy) (deriv ν B)
  exact z.mixed_pos hs hd hv hf (hu B (ν B) E z.h hB hz)

end
end FourCycles.Shooting.Wing
