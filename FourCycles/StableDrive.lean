module

public import FourCycles.SaddleFlight

@[expose] public section

/-! # Oppositely ordered flights under a positive horizontal perturbation -/

open Set
noncomputable section
namespace FourCycles.Excursion
variable {W V : ℝ → ℝ} {a b ε : ℝ}

namespace Leg

theorem ordered_after (v : Leg a b ε W) (w : Leg a b ε V) (hε : ε ≤ 1)
    (ha : v.speed a ^ 2 ≤ w.speed a ^ 2) (hf : ∀ x ∈ Ioo a b, V x < W x) :
    ∀ x ∈ Ioo a b, v.speed x < w.speed x := by
  intro x hx
  apply (gap_pos v w (-2) hx).mp
  refine positive_after (gap_cont v w _) (by
    unfold gap;exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by linarith only [ha]))) ?_ x hx
  intro t ht hh
  have hv := v.pos t ht
  have hw := w.pos t ht
  have hs : w.speed t ≤ v.speed t := le_of_not_gt (fun h => hh.not_gt ((gap_pos _ _ _ ht).mpr h))
  have hp : ε + -2 * (w.speed t + v.speed t) / (2 * v.speed t) ≤ 0 := by
    have h₁ : -2 * (w.speed t + v.speed t) / (2 * v.speed t) ≤ -1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [gap_deriv _ _ _ ht]
  exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (sub_pos.mpr (hf t ht))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hp))

end Leg

namespace Flight

theorem return_larger (v : Flight W) (w : Flight V) (he : v.p.speed 0 = w.p.speed 0)
    (hf : ∀ x ∈ Ioo 0 (min v.h w.h), V x < W x) : w.n.speed 0 < v.n.speed 0 := by
  by_contra! hn
  rcases le_or_gt v.h w.h with hh|hh
  · rw [min_eq_left hh] at hf
    have hs := pow_le_pow_left₀ v.n_pos.le hn 2
    have hp := v.p.compare_after (w.p.restrict le_rfl hh) (by norm_num) he hf
    have hv := v.n.ordered_after (w.n.restrict le_rfl hh) le_rfl hs hf
    have hu := v.loss_comparison w le_rfl v.h_pos le_rfl hh hp hv
    have h₀ : 0 ≤ v.loss 0 - w.loss 0 := by unfold loss;rw [he];linarith only [hs]
    exact (v.loss_end w hh).not_gt (h₀.trans_lt hu)
  rw [min_eq_right hh.le] at hf
  have hp := (v.p.restrict le_rfl hh.le).compare_after w.p (by norm_num) he hf
  have hk := nonneg_end w.h_pos (w.p.cont.sub (v.p.cont.mono (Icc_subset_Icc_right hh.le)))
    (fun x hx => sub_pos.mpr (hp x hx))
  change 0 ≤ w.p.speed w.h - v.p.speed w.h at hk
  rw [w.p_rest] at hk
  linarith only [hk, v.p.pos w.h ⟨w.h_pos,hh⟩]

end Flight
end FourCycles.Excursion

namespace FourCycles.One.Stable
structure Drive where
  quad : ℝ
  lin : ℝ
  const : ℝ

namespace Drive
variable (g : Drive) (p : Params) (t : ℝ)

def eval (y : ℝ) := g.quad*y^2 + g.lin*y + g.const
def shift : Params := {p with C := p.C+t*g.quad, e := p.e+t*g.lin, j := p.j+t*g.const}

@[simp] theorem zero : g.shift p 0 = p := by simp [shift]
@[simp] theorem shifted_q : (g.shift p t).q = p.q := rfl
@[simp] theorem shifted_k : (g.shift p t).k = p.k := rfl
@[simp] theorem shifted_A : (g.shift p t).A = p.A := rfl
@[simp] theorem shifted_p : (g.shift p t).p = p.p := rfl
@[simp] theorem shifted_θ : (g.shift p t).θ = p.θ+t*g.quad := by unfold Params.θ;dsimp [shift,Params.k];ring
@[simp] theorem shifted_R (y : ℝ) : (g.shift p t).R y = p.R y+t*g.eval y := by
  unfold Params.R shift eval
  dsimp [Params.xNull,Params.t];ring
@[simp] theorem shifted_α : (g.shift p t).α = p.α-t*g.eval p.A/(1+p.A) := by
  unfold Params.α;rw [shifted_A,shifted_R];ring
@[simp] theorem shifted_β : (g.shift p t).β = p.β+t*g.eval (-1)/(1+p.A) := by
  unfold Params.β;rw [shifted_A,shifted_R];ring
@[simp] theorem shifted_height : Saddle.height (g.shift p t) = Saddle.height p := rfl

variable {p t}

theorem left_strict (hp : 0 < t) (hg : ∀ y > 0, 0 < g.eval y)
    {x : ℝ} (hx : x ∈ Ioo 0 p.A) : Saddle.W p x < Saddle.W (g.shift p t) x := by
  have h := mul_pos hp (hg _ hx.1)
  unfold Saddle.W
  rw [shifted_R,shifted_A,show Saddle.S (g.shift p t) x = Saddle.S p x from rfl]
  simp only [div_eq_mul_inv]
  apply mul_lt_mul_of_neg_right _ (inv_lt_zero.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (show 0 < 1+x by linarith [hx.1])))
  exact mul_lt_mul_of_neg_left (lt_add_of_pos_right _ h) (neg_neg_of_pos (Saddle.S_pos p hx.1))

theorem right_strict (hp : 0 < t) (hg : ∀ y > 0, 0 < g.eval y)
    {x : ℝ} (ha : 0 < p.A) (hx : p.A < x) : Saddle.W (g.shift p t) x < Saddle.W p x := by
  have h := mul_pos hp (hg _ (ha.trans hx))
  unfold Saddle.W
  rw [shifted_R,shifted_A,show Saddle.S (g.shift p t) x = Saddle.S p x from rfl]
  apply div_lt_div_of_pos_right _ (mul_pos (sub_pos.mpr hx) (by linarith))
  exact mul_lt_mul_of_neg_left (lt_add_of_pos_right _ h) (neg_neg_of_pos (Saddle.S_pos p (ha.trans hx)))

/-- The high launch speed of any original match is excluded
throughout the open deformation. -/
theorem distinct (hp : p.saddleRange) (ht : 0 < t) (hg : ∀ y > 0, 0 < g.eval y)
    (v : Saddle.Flights p) (w : Saddle.Flights (g.shift p t)) : w.i.p.speed 0 ≠ v.i.p.speed 0 := by
  intro he
  have hi := w.i.return_larger v.i he (by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := v.left x ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
    obtain ⟨h₄,h₅,h₆⟩ := w.left x ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
    have hh : w.l x = v.l x := (Saddle.height_anti p hp).injOn
      ⟨h₄,h₅.le⟩ ⟨h₁,h₂.le⟩ (h₆.trans h₃.symm)
    change Saddle.W p (v.l x) < Saddle.W (g.shift p t) (w.l x)
    rw [hh];exact g.left_strict ht hg ⟨h₁,h₂⟩)
  have he' := v.common.1.trans (he.symm.trans w.common.1.symm)
  have ho := v.e.return_larger w.e he' (by
    intro x hx
    obtain ⟨h₁,h₂⟩ := v.right x ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
    obtain ⟨h₃,h₄⟩ := w.right x ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
    have hh : w.n x = v.n x := (Saddle.height_mono p hp).injOn h₃.le h₁.le (h₄.trans h₂.symm)
    change Saddle.W (g.shift p t) (w.n x) < Saddle.W p (v.n x)
    rw [hh];exact g.right_strict ht hg hp.1 h₁)
  rw [v.common.2,w.common.2] at ho
  exact hi.not_gt ho

end Drive
end FourCycles.One.Stable
end
