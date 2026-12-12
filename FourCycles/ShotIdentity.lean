module

public import FourCycles.ShotCriterion

@[expose] public section

/-! # Canonical terminal state and duration of a monotone leg -/
namespace FourCycles.Slide
open Set
noncomputable section
variable {F : Field} {w : Plane} {m : ℝ}

def acc (F : Field) (u : Plane) := F.Y.dx u*F.X.eval u+F.Y.dy u*F.Y.eval u

theorem acc_d {z : ℝ → Plane} {t s : ℝ} (h : HasDerivAt z (F.eval (z t)) t) :
    HasDerivAt (V s F ∘ z) (s*acc F (z t)) t := by
  have hx : HasDerivAt (fun u => (z u).1) (F.X.eval (z t)) t := h.fst
  have hy : HasDerivAt (fun u => (z u).2) (F.Y.eval (z t)) t := h.snd
  let p := F.Y
  have ha := ((hx.pow 2).const_mul p.xx).add ((hx.const_mul p.xy).mul hy)
  have hb := ((ha.add ((hy.pow 2).const_mul p.yy)).add (hx.const_mul p.x)).add (hy.const_mul p.y)
  apply ((hb.add_const p.c).const_mul s).congr_deriv
  dsimp [p,acc,Poly.dx,Poly.dy]; ring

namespace Shot
variable (q : Shot F w m)

theorem progress : StrictMonoOn (Y (m-w.2) ∘ q.z) (Icc 0 q.d) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u hu => (row_d (s := m-w.2) (q.ode u hu)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro u hu
  rw [(row_d (q.ode u (Ioo_subset_Icc_self hu))).deriv]
  exact q.forward u (Ioo_subset_Ioc_self hu)

theorem not_end {t : ℝ} (ht : t ∈ Ico 0 q.d) : (q.z t).2 ≠ m := by
  have he := q.progress ⟨ht.1,ht.2.le⟩ ⟨q.pos.le,le_rfl⟩ ht.2
  rintro hn
  simp only [Function.comp_apply,Y,hn,q.endrow,lt_self_iff_false] at he

theorem agrees (v : Shot F w m) : q.d = v.d ∧ EqOn q.z v.z (Icc 0 q.d) := by
  have h₁ (q v : Shot F w m) (h : q.d ≤ v.d) : EqOn q.z v.z (Icc 0 q.d) :=
    Field.segment_unique q.ode (fun t ht => v.ode t ⟨ht.1,ht.2.trans h⟩) (q.start.trans v.start.symm)
  have h₂ (q v : Shot F w m) : v.d ≤ q.d := by
    by_contra! h
    have he := h₁ q v h.le ⟨q.pos.le,le_rfl⟩
    exact v.not_end ⟨q.pos.le,h⟩ (he ▸ q.endrow)
  exact ⟨le_antisymm (h₂ v q) (h₂ q v),h₁ q v (h₂ v q)⟩

end Shot

open Classical in
def terminal (F : Field) (w : Plane) (m : ℝ) : ℝ × Plane :=
  if h : Nonempty (Shot F w m) then (h.some.d,h.some.z h.some.d) else (0,w)

theorem Shot.terminal (q : Shot F w m) : terminal F w m = (q.d,q.z q.d) := by
  have h : Nonempty (Shot F w m) := ⟨q⟩
  obtain ⟨he,hz⟩ := h.some.agrees q
  rw [Slide.terminal,dif_pos h,hz ⟨h.some.pos.le,le_rfl⟩,he]

theorem Shot.travel (q : Shot F w m) {s : ℝ} (h : Y s w < s*m) :
    StrictMonoOn (Y s ∘ q.z) (Icc 0 q.d) := by
  have hm : 0 < s*(m-w.2) := by unfold Y at h; linarith
  intro t ht u hu htu
  have hv := q.progress ht hu htu
  change (m-w.2)*(q.z t).2 < (m-w.2)*(q.z u).2 at hv
  change s*(q.z t).2 < s*(q.z u).2
  rcases mul_pos_iff.mp hm with ⟨hs,hn⟩ | ⟨hs,hn⟩
  · exact mul_lt_mul_of_pos_left ((mul_lt_mul_iff_right₀ hn).mp hv) hs
  exact mul_lt_mul_of_neg_left ((mul_lt_mul_left_of_neg hn).mp hv) hs

theorem Shot.duration (q : Shot F w m) {s ε H : ℝ} {W : Plane → ℝ}
    (h : Corridor F s w m W ε H) :
    ε*q.d^2 ≤ 2*H*(s*m-Y s w)*(1+q.d) := by
  have hu (t : ℝ) (ht : t ∈ Icc 0 q.d) : Y s (q.z t) ≤ s*m := by
    have hm := (q.travel h.forward).monotoneOn ht ⟨q.pos.le,le_rfl⟩ ht.2
    simpa only [Function.comp_apply,Y,q.endrow] using hm
  exact (h.run q.pos.le q.start q.ode hu).2.duration

end
end FourCycles.Slide
