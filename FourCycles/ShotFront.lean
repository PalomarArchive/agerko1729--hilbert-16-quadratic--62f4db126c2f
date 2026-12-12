module

public import FourCycles.ShotInverse

@[expose] public section

/-!
# Crossing a section with a positive initial velocity

The reference shot starts at rest. The second solution starts on
the same row with strictly positive oriented velocity. At equal
rows the second velocity stays strictly higher, by uniqueness of
the ODE and the injectivity of the row and velocity coordinates.
-/
namespace FourCycles.Slide
open Set
noncomputable section
variable {F : Field} {σ a b m t u : ℝ} {w v : Plane} {z f : ℝ → Plane}

theorem aligned {y : ℝ} (h : σ*a < σ*b) : 0 < (b-a)*y ↔ 0 < σ*y := by
  have hh : 0 < σ*(b-a) := by linarith only [h]
  rcases mul_pos_iff.mp hh with ⟨hs,hv⟩ | ⟨hs,hv⟩
  · simp [hs,hv]
  · simp [mul_pos_iff,hs,hv,hs.not_gt,hv.not_gt]

private theorem trace_back (h : F.ArcODE z 0 t) (h' : F.ArcODE f 0 u) (ht : 0 ≤ t) (hu : t ≤ u)
    (he : z t=f u) : z 0=f (u-t) := by
  have hd : F.ArcODE (fun x => f (x+(u-t))) 0 t := by
    intro x hx
    exact (h' _ ⟨by linarith [hx.1],by linarith [hx.2]⟩).comp_add_const x (u-t)
  have hi := Field.segment_unique_left h hd (by simpa only [add_sub_cancel] using he) ⟨le_rfl,ht⟩
  simpa only [zero_add] using hi

private theorem separated (h : F.ArcODE z 0 a) (h' : F.ArcODE f 0 b)
    (hz : StrictMonoOn (Y σ ∘ z) (Icc 0 a)) (hf : StrictMonoOn (Y σ ∘ f) (Icc 0 b))
    (hr : Y σ (z 0)=Y σ (f 0)) (hne : z 0 ≠ f 0) (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 b) :
    z t ≠ f u := by
  intro he
  have hh : F.ArcODE z 0 t := fun x hx => h x ⟨hx.1,hx.2.trans ht.2⟩
  have hi : F.ArcODE f 0 u := fun x hx => h' x ⟨hx.1,hx.2.trans hu.2⟩
  rcases lt_trichotomy t u with htu|rfl|htu
  · have hv := trace_back hh hi ht.1 htu.le he
    have hj := hf ⟨le_rfl,hu.1.trans hu.2⟩ ⟨sub_nonneg.mpr htu.le,by linarith [hu.2,ht.1]⟩
      (sub_pos.mpr htu)
    simp only [Function.comp_apply,←hv,hr,lt_self_iff_false] at hj
  · exact hne (Field.segment_unique_left hh hi he ⟨le_rfl,ht.1⟩)
  have hv := trace_back hi hh hu.1 htu.le he.symm
  have hj := hz ⟨le_rfl,ht.1.trans ht.2⟩ ⟨sub_nonneg.mpr htu.le,by linarith [ht.2,hu.1]⟩
    (sub_pos.mpr htu)
  simp only [Function.comp_apply,←hv,hr,lt_self_iff_false] at hj

structure Front (F : Field) (σ : ℝ) (w v : Plane) (m : ℝ) : Prop where
  forward : σ*w.2 < σ*m
  row : v.2=w.2
  rest : V σ F w=0
  launch : 0 < V σ F v
  injective : ∀ x y, Y σ x ∈ Icc (Y σ w) (σ*m) → Y σ x=Y σ y → V σ F x=V σ F y → x=y

private theorem v_cont (h : F.ArcODE z 0 t) : ContinuousOn (V σ F ∘ z) (Icc 0 t) :=
  fun x hx => (acc_d (h x hx)).continuousAt.continuousWithinAt

private theorem y_mono (h : F.ArcODE z 0 t) (hv : ∀ x ∈ Ioo 0 t, 0 < V σ F (z x)) :
    StrictMonoOn (Y σ ∘ z) (Icc 0 t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (row_d (h x hx)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(row_d (h x (Ioo_subset_Icc_self hx))).deriv]
  exact hv x hx

namespace Front
variable (h : Front F σ w v m) (q : Shot F w m)
include h q

theorem higher (hf : F.ArcODE z 0 t) (hz : z 0=v) (ht : 0 ≤ t)
    (hm : StrictMonoOn (Y σ ∘ z) (Icc 0 t)) (he : Y σ (z t) ≤ σ*m) :
    (∀ x ∈ Icc 0 t, 0 < V σ F (z x)) ∧
    ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 q.d, Y σ (z x)=Y σ (q.z y) → V σ F (q.z y)<V σ F (z x) := by
  have h₀ : Y σ (z 0)=Y σ w := by simp only [hz,Y,h.row]
  have h₁ : Y σ (q.z 0)=Y σ w := by rw [q.start]
  have h₂ : Y σ (q.z q.d)=σ*m := by rw [Y,q.endrow]
  have inc := q.travel h.forward
  obtain ⟨i⟩ := DoubleParams.Pullback.of_mono q.pos.le
    (fun x hx => (row_d (s := σ) (q.ode x hx)).continuousAt.continuousWithinAt) inc h₁ h₂
  let a := Y σ ∘ z
  let j := i.x ∘ a
  have ha : MapsTo a (Icc 0 t) (Icc (Y σ w) (σ*m)) := fun _ hx =>
    ⟨h₀.symm.trans_le (hm.monotoneOn ⟨le_rfl,ht⟩ hx hx.1),
      (hm.monotoneOn hx ⟨ht,le_rfl⟩ hx.2).trans he⟩
  have hj : MapsTo j (Icc 0 t) (Icc 0 q.d) := fun _ hx => i.closed (ha hx)
  have hrow (x : ℝ) (hx : x ∈ Icc 0 t) : Y σ (z x)=Y σ (q.z (j x)) := (i.right _ (ha hx)).symm
  have heq {x y : ℝ} (hy : y ∈ Icc 0 q.d) (he : Y σ (z x)=Y σ (q.z y)) : j x=y := by
    change i.x (Y σ (z x))=y
    rw [he]
    exact i.left y hy
  have hj₀ : j 0=0 := heq ⟨le_rfl,q.pos.le⟩ (h₀.trans h₁.symm)
  have hne : z 0 ≠ q.z 0 := by
    intro hn
    have hh := h.launch
    rw [←hz,hn,q.start,h.rest] at hh
    exact hh.false
  let g := fun x => V σ F (z x)-V σ F (q.z (j x))
  have hh : ContinuousOn j (Icc 0 t) := i.cont.comp
    (fun x hx => (row_d (hf x hx)).continuousAt.continuousWithinAt) ha
  have hc : ContinuousOn g (Icc 0 t) := (v_cont hf).sub ((v_cont q.ode).comp hh hj)
  have hg : 0 < g 0 := by simp only [g,hz,hj₀,q.start,h.rest,sub_zero]; exact h.launch
  have upper (x : ℝ) (hx : x ∈ Icc 0 t) : V σ F (q.z (j x)) < V σ F (z x) := by
    by_contra! hn
    obtain ⟨u,hu,he,_⟩ := first_bad hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) hg (sub_nonpos.mpr hn)
    have hu' : u ∈ Icc 0 t := ⟨hu.1.le,hu.2.trans hx.2⟩
    exact separated hf q.ode hm inc (h₀.trans h₁.symm) hne hu' (hj hu')
      (h.injective _ _ (ha hu') (hrow u hu') (sub_eq_zero.mp he))
  constructor
  · intro x hx
    apply lt_of_le_of_lt _ (upper x hx)
    rcases (hj hx).1.eq_or_lt with hz|hp
    · rw [←hz,q.start,h.rest]
    exact ((aligned h.forward).mp (q.forward _ ⟨hp,(hj hx).2⟩)).le
  intro x hx y hy he
  rw [←heq hy he]
  exact upper x hx

theorem forward_speed (hf : F.ArcODE z 0 t) (hz : z 0=v)
    (he : ∀ x ∈ Icc 0 t, Y σ (z x) ≤ σ*m) : ∀ x ∈ Icc 0 t, 0 < V σ F (z x) := by
  intro x hx
  by_contra! hn
  have hg : 0 < (V σ F ∘ z) 0 := by rw [Function.comp_apply,hz]; exact h.launch
  obtain ⟨u,hu,h₀,h₁⟩ := first_bad hx.1 ((v_cont hf).mono (Icc_subset_Icc_right hx.2)) hg hn
  have hu' : u ∈ Icc 0 t := ⟨hu.1.le,hu.2.trans hx.2⟩
  have ho : F.ArcODE z 0 u := fun t ht => hf _ (Icc_subset_Icc_right hu'.2 ht)
  have hm : StrictMonoOn (Y σ ∘ z) (Icc 0 u) := y_mono ho (fun x hx => h₁ _ ⟨hx.1.le,hx.2⟩)
  exact ((h.higher q ho hz hu'.1 hm (he u hu')).1 u ⟨hu'.1,le_rfl⟩).ne' h₀

theorem crosses (hf : F.ArcODE z 0 t) (hz : z 0=v) (ht : 0 ≤ t)
    (he : σ*m ≤ Y σ (z t)) : Nonempty (Shot F v m) := by
  have ha : σ*v.2 < σ*m := by rw [h.row]; exact h.forward
  have hn : σ ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨u,hu,he,hi⟩ := first_bad (f := fun t => σ*m-Y σ (z t)) ht
    (fun x hx => ((row_d (s := σ) (hf x hx)).const_sub _).continuousAt.continuousWithinAt)
    (by rw [hz]; exact sub_pos.mpr ha) (sub_nonpos.mpr he)
  have hh : Y σ (z u)=σ*m := (sub_eq_zero.mp he).symm
  have ho : F.ArcODE z 0 u := fun x hx => hf _ (Icc_subset_Icc_right hu.2 hx)
  have hp := h.forward_speed q ho hz (by
    intro t ht
    rcases ht.2.lt_or_eq with hl|rfl
    · exact (sub_pos.mp (hi t ⟨ht.1,hl⟩)).le
    exact hh.le)
  exact ⟨⟨z,u,hu.1,ho,hz,mul_left_cancel₀ hn hh,fun t ht => (aligned ha).mpr
    (hp _ (Ioc_subset_Icc_self ht))⟩⟩

theorem reaches {K : Set Plane} (hK : IsCompact K) (hv : v ∈ K)
    (bound : ∀ x ∈ Icc 0 q.d, ∀ z : ℝ → Plane, z 0=v → F.ArcODE z 0 x →
      (∀ t ∈ Icc 0 x, Y σ (z t) ∈ Icc (Y σ w) (σ*m) ∧ 0 < V σ F (z t)) → z x ∈ K) :
    Nonempty (Shot F v m) := by
  by_contra hn
  have below {x : ℝ} {z : ℝ → Plane} (hz : z 0=v) (ho : F.ArcODE z 0 x)
      (t : ℝ) (ht : t ∈ Icc 0 x) : Y σ (z t) ≤ σ*m := by
    by_contra! hj
    exact hn (h.crosses q (fun u hu => ho _ (Icc_subset_Icc_right ht.2 hu)) hz ht.1 hj.le)
  have inc {x : ℝ} {z : ℝ → Plane} (hz : z 0=v) (ho : F.ArcODE z 0 x) :
      StrictMonoOn (Y σ ∘ z) (Icc 0 x) :=
    y_mono ho (fun u hu => h.forward_speed q ho hz (below hz ho) _ (Ioo_subset_Icc_self hu))
  obtain ⟨z,hz,ho⟩ := prolong F v q.pos hK hv (by
    intro x hx z hz ho
    apply bound x hx z hz ho
    intro t ht
    have he := (inc hz ho).monotoneOn ⟨le_rfl,hx.1⟩ ht ht.1
    simp only [Function.comp_apply,hz,Y,h.row] at he
    exact ⟨⟨he,below hz ho _ ht⟩,h.forward_speed q ho hz (below hz ho) _ ht⟩)
  have ht : q.d ∈ Icc 0 q.d := ⟨q.pos.le,le_rfl⟩
  have hhi := (h.higher q ho hz q.pos.le (inc hz ho) (below hz ho _ ht)).2
  let f := fun t => Y σ (z t)-Y σ (q.z t)
  have hd (x : ℝ) (hx : x ∈ Icc 0 q.d) : HasDerivAt f (V σ F (z x)-V σ F (q.z x)) x :=
    (row_d (ho x hx)).sub (row_d (q.ode x hx))
  have he : 0 < f q.d := Excursion.upcross q.pos (fun x hx => (hd _ hx).differentiableAt)
    (fun x hx he => (hd _ hx).deriv.symm ▸ sub_pos.mpr (hhi x hx x hx (sub_eq_zero.mp he)))
    (by simp [f,Y,hz,q.start,h.row])
  unfold f Y at he
  rw [q.endrow] at he
  exact (sub_pos.mp he).not_ge (below hz ho _ ht)

end Front

end
end FourCycles.Slide
