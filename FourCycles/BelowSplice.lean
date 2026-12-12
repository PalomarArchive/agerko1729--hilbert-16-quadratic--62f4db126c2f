module

public import FourCycles.BelowInterior

@[expose] public section

/-!
# Joining the analytic branches on the deformed interior (§6.3)

The common label is the energy at the original launch. Between
the cut and the turn the two section maps and their derivatives
coincide with those of the undeformed swing.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.Shooting
open Response
variable {a b U M : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {s l h E : ℝ} {f : Flight.Family}

theorem joined_family (hl : l ∈ Ioo 0 h) (hG : ∀ s : ℝ, Smooth a G s l)
    (hb : G s l = b l) (h₀ : G 0 = b)
    (hs : s ∈ Icc 0 1) (hle : ∀ t ∈ Ioc 0 1, ∀ x ∈ Ioo 0 l, G t x ≤ b x)
    (ht : ∀ x ∈ Ico 0 h, Law f a b (E,x) ∧ D f (E,x) = U x)
    (he : (fun t => f (t,0)) =ᶠ[𝓝 E] M) (hp : ∀ x ∈ Icc 0 h, 0 < U x)
    (hc : ContinuousOn (fun x => f (E,x)) (Icc 0 h)) (hd : ContinuousOn U (Icc 0 h))
    (hz : f (E,h) = 0) :
    let P := fun s => extend a b (G s) l M
    P 0 E = M E ∧ ContDiffAt ℝ ω (Function.uncurry P) (s,E) ∧
    (∃ j : Front a (G s) l (arrive a b l (M E)), j.u 0 = P s E ∧ Nonempty (Front.Data (g := G) j)) ∧
    Nonempty (Join a b (G s) U (P s) f E l h) := by
  let F := arrive a b l ∘ M
  let P := fun s => extend a b (G s) l M
  have ha : ContinuousOn a (Icc 0 l) := fun _ hx => (hG 0 _ hx).1.continuousAt.continuousWithinAt
  have hk (x : ℝ) (hx : x ∈ Icc 0 l) := (ht _ ⟨hx.1,hx.2.trans_lt hl.2⟩).1
  have hF := arrive_eq hl.1.le ha hk he
  have heq : F E = f (E,l) := hF.eq_of_nhds
  have hin : ContDiffAt ℝ ω F E :=
    ((hk _ (right_mem_Icc.mpr hl.1.le)).smooth.comp E (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq hF
  let u := Front.ofLaw hk
  have hu : Nonempty (Front a (G 0) l (F E)) := by rw [h₀,heq];exact ⟨u⟩
  have hf := hu.some.continue_force (k := G) hl.1 hs (fun r _ => hG r) (by rw [h₀];exact hle)
  obtain ⟨v⟩ := hf
  have hs' := (v.smooth hl.1 (hG s)).1
  have hi : ContDiffAt ℝ ω (fun q : Plane => (q.1,F q.2)) (s,E) :=
    contDiffAt_fst.prodMk (hin.comp (s,E) (f := Prod.snd) contDiffAt_snd)
  have hsm := hs'.comp (s,E) hi
  refine ⟨?_,hsm,⟨v,(v.start hl.1.le ha).symm,v.data hl.1 (hG s)⟩,?_⟩
  · change extend a b (G 0) l M E = _
    rw [h₀];exact unmodified hl.1.le ha u he.eq_of_nhds
  have hw : Nonempty (Front a (G s) l (f (E,l))) := by rw [←heq]; exact ⟨v⟩
  exact joined hl ha hb ht he hp hc hd hz (hw.some.data hl.1 (hG s)).some

end FourCycles.Shooting

namespace FourCycles.DoubleParams.Below.Transition
open Shooting Response
variable {p : DoubleParams} {s E H : ℝ} (t : Transition p) (z : Selection p)

private theorem from_data {test : ℝ → Prop} {h : ℝ} (hs : s ∈ Icc 0 1)
    (hu : t.Y-1 < h) (hh : h ≤ z.w.B) (d : Data (right p).a (right p).b E h test)
    (hp : ∀ x ∈ Icc 0 d.v.h, 0 < d.v.U x ∧ 0 < d.v.R x)
    (hi : ∀ w : Splice (right p).a (right p).b (t.jf s) (t.iE s) (t.iH s)
        E (t.Y-1) (min (p.K-1) d.v.h) d.v.h, w.f = d.v.f → w.g = d.v.g → w.Initial) :
    t.Interior z s E := by
  have hl : t.Y-1 ∈ Ioo 0 d.v.h := ⟨sub_pos.mpr t.Yp,hu.trans_eq d.height.symm⟩
  have hd := d.height.le.trans hh
  have hle (r) (hr : r ∈ Ioc 0 1) (x) (hx : x ∈ Ioo 0 (t.Y-1)) :=
    t.jf_le z.w.s hr.1.le (Ioo_subset_Icc_self hx)
  have hg (s : ℝ) : Smooth (-(right p).a) t.jf s (t.Y-1) :=
    fun x hx => ⟨(t.jf_smooth s x hx).1.neg,(t.jf_smooth s x hx).2⟩
  have hf (x : ℝ) (hx : x ∈ Ico 0 d.v.h) :
      Law d.v.f (-(right p).a) (right p).b (E,x) ∧ Response.D d.v.f (E,x) = d.v.U x := by
    have h := d.v.left hx
    rwa [d.drag,d.force] at h
  have hv (x : ℝ) (hx : x ∈ Ico 0 d.v.h) :
      Law d.v.g (right p).a (right p).b (E,x) ∧ Response.D d.v.g (E,x) = d.v.R x := by
    have h := d.v.right hx
    rwa [d.drag,d.force] at h
  have h₁ := right_mem_Icc.mpr d.v.pos.le
  have hf₀ : d.v.f (E,d.v.h) = 0 := by rw [d.v.energy_f h₁,energy,d.v.rest];norm_num
  have hg₀ : d.v.g (E,d.v.h) = 0 := by rw [d.v.energy_g h₁,energy,←d.v.turn,d.v.rest];norm_num
  obtain ⟨e₁,h₁,u₁,⟨j₁⟩⟩ := joined_family hl hg (t.jf_cut _) t.jf_zero hs hle hf d.v.initial
    (fun _ hx => (hp _ hx).1) d.v.energies.1 d.v.continuous_U hf₀
  obtain ⟨e₂,h₂,u₂,⟨j₂⟩⟩ := joined_family hl t.jf_smooth (t.jf_cut _) t.jf_zero hs hle hv d.v.final
    (fun _ hx => (hp _ hx).2) d.v.energies.2 d.v.continuous_R hg₀
  let w : Splice (right p).a (right p).b (t.jf s) (t.iE s) (t.iH s)
        E (t.Y-1) (min (p.K-1) d.v.h) d.v.h := {
    f := d.v.f
    g := d.v.g
    U := d.v.U
    R := d.v.R
    u := j₁
    v := j₂
    turn := by unfold Traversal.U Traversal.R; rw [d.v.turn]
    force := fun _ hx => t.ib_neg z.w hs.1 (Icc_subset_Icc_right hd hx)
    edge := ⟨lt_min (sub_lt_sub_right t.Yk 1) hl.2,min_le_right _ _⟩
    before := fun _ hx => before z.w.s.hp ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
    after := fun _ hx => beyond z.w.s.hp ((min_lt_iff.mp hx.1).resolve_right hx.2.not_gt)
  }
  exact ⟨e₁,e₂,h₁,h₂,fun _ hx => t.ib_neg z.w hs.1 hx,u₁,u₂,d.v.h,hd,w,hi w rfl rfl⟩

theorem interior (hj : J p < 0) (hc : 3/2 < δ p) (hs : s ∈ Icc 0 1) (hE : E ∈ Icc z.l z.r) :
    t.Interior z s E := by
  obtain ⟨u,hu⟩ := z.i E hE
  have hl := t.seam z hj hc hE.1 u
  rcases le_or_gt (p.K-1) u.h with hp|hp
  · obtain ⟨d⟩ := z.w.tail.measured u hu (T := fun _ => True) (fun _ _ => trivial)
    have h := z.w.tail.fold d hu hp
    apply t.from_data z hs hl hu d (fun _ hx => h.labels hx)
    intro w hf hg
    left
    intro x hx
    rw [hf,hg]
    exact h.negative ⟨(sub_pos.mpr t.Yp).le.trans hx.1,hx.2.trans_le (min_le_left _ _)⟩
  obtain ⟨d⟩ := z.w.tail.measured u hu (T := fun x => 0<x)
    (fun x hx => before z.w.s.hp ⟨hx.1,hx.2.trans_lt hp⟩)
  apply t.from_data z hs hl hu d (fun _ hx => d.v.labels hx)
  intro w hf hg
  right
  refine ⟨min_eq_right (d.height.le.trans hp.le),_,d.curve,d.v.duration_pos,?_⟩
  intro x hx
  have h : x ∈ Ico 0 d.v.h := ⟨(sub_pos.mpr t.Yp).le.trans hx.1,hx.2⟩
  have he : w.t x = d.v.t x := by rw [w.tail_time hx,d.v.t_eq h,hf,hg]
  rw [he]
  change d.v.z (d.v.t x) = w.z x ∧ d.v.T (d.v.t x) = w.T x
  rw [Traversal.z,Traversal.T,d.v.XT (Ico_subset_Icc_self h),Splice.z,Splice.T,
    (w.u.right hx.1).1,(w.v.right hx.1).1,paste.right hx.1,hf,hg]
  exact ⟨rfl,rfl⟩

end FourCycles.DoubleParams.Below.Transition
end
