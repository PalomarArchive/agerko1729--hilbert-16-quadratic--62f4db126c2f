module

public import FourCycles.PerkoChart
public import FourCycles.Transport
public import FourCycles.TwoNests

@[expose] public section

/-!
# Horizontal directions and the scalar chart (§2, (2.2))

Shears, a coordinate exchange and a final affine transformation suffice.
For two occupied nests the horizontal mixed coefficient cannot vanish.
-/

namespace FourCycles
open Perko

noncomputable section

namespace Conjugacy
variable {F G J : Field}

def trans (e : Conjugacy F G) (f : Conjugacy G J) : Conjugacy F J where
  map := e.map.trans f.map
  scale := f.scale * e.scale
  nz := mul_ne_zero f.nz e.nz
  df := f.df.comp e.df
  db := e.db.comp f.db
  velocity z := by
    change J.eval (f.map (e.map z)) = _ • (fderiv ℝ (f.map ∘ e.map) z) _
    rw [f.velocity, e.velocity, map_smul, smul_smul, fderiv_comp z (f.df _) (e.df _)]
    rfl

def affine (M : Mat) (h : M.det ≠ 0) (c : Plane)
    (hv : ∀ z, G.eval (M.apply z + c) = M.apply (F.eval z)) : Conjugacy F G where
  map := M.affine h c
  scale := 1
  nz := one_ne_zero
  df z := (M.affine_deriv h c z).differentiableAt
  db := M.affine_symm_diff h c
  velocity z := by rw [one_smul, (M.affine_deriv h c z).fderiv]; exact hv z

theorem mark (e : Conjugacy F G) {a : Plane} (ha : a ∈ F.marks) : e.map a ∈ G.marks := by
  obtain ⟨Γ, hΓ⟩ := ha
  exact ⟨_, e.nest hΓ⟩

end Conjugacy

/-- The supplementary invariants needed when passing to the scalar chart. -/
structure ChartChange (F G : Field) extends Conjugacy F G where
  trace : ∀ z, G.trace (map z) = F.trace z
  lin : Plane → Plane
  onto : Function.Surjective lin
  zero : lin 0 = 0
  homogeneous : ∀ z, G.H (lin z) = F.H z
  disc : ∃ k : ℝ, 0 < k ∧ F.discT = k * G.discT
  smooth : ContDiff ℝ 3 map

namespace ChartChange
variable {F G J : Field}

def trans (e : ChartChange F G) (f : ChartChange G J) : ChartChange F J where
  toConjugacy := e.toConjugacy.trans f.toConjugacy
  trace z := (f.trace _).trans (e.trace z)
  lin := f.lin ∘ e.lin
  onto := f.onto.comp e.onto
  zero := by simp [e.zero, f.zero]
  homogeneous z := (f.homogeneous _).trans (e.homogeneous z)
  smooth := f.smooth.comp e.smooth
  disc := by
    obtain ⟨a, ha, he⟩ := e.disc
    obtain ⟨b, hb, hf⟩ := f.disc
    exact ⟨a*b, mul_pos ha hb, by rw [he, hf, mul_assoc]⟩

theorem indefinite (e : ChartChange F G) (h : F.indefinite) : G.indefinite := by
  obtain ⟨⟨x,hx⟩, y,hy⟩ := h
  exact ⟨⟨e.lin x, by rwa [e.homogeneous]⟩, e.lin y, by rwa [e.homogeneous]⟩

theorem positiveDefinite (e : ChartChange F G) (h : F.positiveDefinite) : G.positiveDefinite := by
  intro y hy
  obtain ⟨x,rfl⟩ := e.onto y
  rw [e.homogeneous]
  exact h x (fun he => hy (he ▸ e.zero))

def ofMat (M : Mat) (hn : M.det ≠ 0) (b : Plane)
    (hv : ∀ z, G.eval (M.apply z + b) = M.apply (F.eval z))
    (ht : ∀ z, G.trace (M.apply z + b) = F.trace z)
    (hH : ∀ z, G.H (M.apply z) = F.H z)
    (hd : ∃ k : ℝ, 0 < k ∧ F.discT = k * G.discT) : ChartChange F G where
  toConjugacy := Conjugacy.affine M hn b hv
  trace := ht
  lin := M.apply
  onto z := ⟨M.inv.apply z, M.apply_inv hn z⟩
  zero := M.linear.map_zero
  homogeneous := hH
  disc := hd
  smooth := M.linear.contDiff.add contDiff_const

end ChartChange

namespace Horizontal

def swapPoly (p : Poly) : Poly := ⟨p.yy, p.xy, p.xx, p.y, p.x, p.c⟩
def swap (F : Field) : Field := ⟨swapPoly F.Y, swapPoly F.X⟩

def swapChange (F : Field) : ChartChange F (swap F) := by
  refine ChartChange.ofMat ⟨0,1,1,0⟩ (by norm_num [Mat.det]) 0 ?_ ?_ ?_ ⟨1, by norm_num, ?_⟩
  · intro z
    apply Prod.ext <;> dsimp [swap, swapPoly, Mat.apply, Field.eval, Poly.eval] <;> ring
  · intro z; dsimp [swap, swapPoly, Mat.apply, Field.trace, Poly.dx, Poly.dy]; ring
  · intro z; simp only [Field.H_apply, Field.hXX, Field.hXY, Field.hYY, Mat.apply, swap, swapPoly]
    ring
  · dsimp [swap, swapPoly, Field.discT]
    ring

def pull (p : Poly) (t : ℝ) : Poly :=
  ⟨p.xx + t*p.xy + t^2*p.yy, p.xy + 2*t*p.yy, p.yy, p.x + t*p.y, p.y, p.c⟩

def mix (p q : Poly) (t : ℝ) : Poly :=
  ⟨p.xx - t*q.xx, p.xy - t*q.xy, p.yy - t*q.yy, p.x - t*q.x, p.y - t*q.y, p.c - t*q.c⟩

def shear (F : Field) (t : ℝ) : Field :=
  ⟨pull F.X t, pull (mix F.Y F.X t) t⟩

private def discr (a b c d : ℝ) := b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

private theorem discr_shift (a b c d t : ℝ) :
    discr (a+t*b+t^2*c+t^3*d) (b+2*t*c+3*t^2*d) (c+3*t*d) d = discr a b c d := by
  unfold discr
  ring

theorem shear_disc (F : Field) (t : ℝ) : (shear F t).discT = F.discT := by
  let a := F.Y.xx
  let b := F.Y.xy - F.X.xx
  let c := F.Y.yy - F.X.xy
  let d := -F.X.yy
  let G := shear F t
  change discr G.Y.xx (G.Y.xy-G.X.xx) (G.Y.yy-G.X.xy) (-G.X.yy) = discr a b c d
  rw [← discr_shift a b c d t]
  congr 1 <;> dsimp [G, a, b, c, d, shear, pull, mix] <;> ring

def shearChange (F : Field) (t : ℝ) : ChartChange F (shear F t) := by
  refine ChartChange.ofMat ⟨1,0,-t,1⟩ (by simp [Mat.det]) 0 ?_ ?_ ?_ ⟨1, by norm_num, ?_⟩
  · intro z
    apply Prod.ext <;> dsimp [shear, pull, mix, Mat.apply, Field.eval, Poly.eval] <;> ring
  · intro z; dsimp [shear, pull, mix, Mat.apply, Field.trace, Poly.dx, Poly.dy]; ring
  · intro z; simp only [Field.H_apply, Field.hXX, Field.hXY, Field.hYY, Mat.apply, shear, pull, mix]
    ring
  · simp [shear_disc]

/-- Any chosen projective root can be put on the horizontal axis. -/
theorem of_direction (F : Field) {v : Plane} (hv : v ≠ 0) (ht : F.T v = 0) :
    ∃ (G : Field) (m : ChartChange F G), (m.lin v).2 = 0 ∧ G.Y.xx = 0 := by
  rw [Field.T_apply] at ht
  rcases eq_or_ne v.1 0 with hz | hn
  · have hy : v.2 ≠ 0 := fun he => hv (Prod.ext hz he)
    refine ⟨_, swapChange F, ?_, ?_⟩
    · change 1*v.1 + 0*v.2 = 0
      simp [hz]
    · change F.X.yy = 0
      simpa [hz, hy] using ht
  · let t := v.2 / v.1
    refine ⟨_, shearChange F t, ?_, ?_⟩
    · change -t*v.1 + 1*v.2 = 0
      dsimp only [t]; field_simp; ring
    · dsimp only [shear, pull, mix, t]
      field_simp
      linear_combination ht

theorem exists_horizontal (F : Field) :
    ∃ G : Field, Nonempty (ChartChange F G) ∧ G.Y.xx = 0 := by
  obtain ⟨B,h⟩ := radial_frame F
  obtain ⟨G,m,_,hh⟩ := of_direction F B.nonzero h
  exact ⟨G, ⟨m⟩, hh⟩

theorem mixed_ne {F : Field} {a b : Plane} (hx : F.Y.xx = 0)
    (ha : a ∈ F.marks) (hb : b ∈ F.marks) (hne : a ≠ b) : F.Y.xy ≠ 0 := by
  have ho := good_opposite ((disk_marks F).subset_good ha) ((disk_marks F).subset_good hb) hne
  intro he
  simp only [Poly.dx, hx, he, mul_zero, zero_mul, zero_add] at ho
  exact ho.not_ge (mul_self_nonneg _)

end Horizontal
end
end FourCycles
