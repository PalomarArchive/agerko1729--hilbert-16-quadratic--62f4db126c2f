module

public import FourCycles.ResponseVarying
public import FourCycles.ResponseSwitch

@[expose] public section

/-! # Transport of order for the first variation (Lemmas 3.10 and 3.12) -/

namespace FourCycles.Response.Order
open Set Filter
open scoped Topology
noncomputable section

def velocity (t T z : ℝ) := T/(2*z)-B t z

namespace Varying
variable {r b t : ℝ} (p q : Varying r)

def take (hb : b ≤ r) : Varying b where
  z := p.z
  σ := p.σ
  input := p.input
  zmem t ht := p.zmem t ⟨ht.1,ht.2.trans hb⟩
  zcont := p.zcont.mono (Ioc_subset_Ioc_right hb)
  zd t ht := p.zd t ⟨ht.1,ht.2.trans_le hb⟩
  σd t ht := p.σd t ⟨ht.1,ht.2.trans_le hb⟩
  zlim := p.zlim
  σlim := p.σlim
  T := p.T
  Tcont := p.Tcont.mono (Ioc_subset_Ioc_right hb)
  Td t ht := p.Td t ⟨ht.1,ht.2.trans_le hb⟩
  Tlim := p.Tlim
  zexp := by
    obtain ⟨w,hc,hw⟩ := p.zexp
    exact ⟨w,hc.mono (Icc_subset_Icc_right hb),fun t ht => hw t ⟨ht.1,ht.2.trans hb⟩⟩

def difference (t : ℝ) := velocity t (p.T t) (p.z t)-velocity t (q.T t) (q.z t)

theorem gap_limit : Tendsto (fun t => (p.T t-q.T t)/t^3) (𝓝[>] 0) (𝓝 0) := by
  simpa only [← sub_div,sub_sub_sub_cancel_right,sub_self] using p.Tlim.sub q.Tlim

theorem gap_deriv (ht : t ∈ Ioo 0 r) : HasDerivAt (p.T-q.T) (p.difference q t) t :=
  (p.Td t ht).sub (q.Td t ht)

theorem compare (v : Varying r) (hb : b ∈ Ioc 0 r)
    (h : ∀ t ∈ Ioo 0 b, 1/(2*v.z t)*(p.T t-q.T t) ≤ p.difference q t) :
    q.T b ≤ p.T b ∧
      ((∃ t ∈ Ioo 0 b, 1/(2*v.z t)*(p.T t-q.T t) < p.difference q t) → q.T b < p.T b) := by
  have hr := v.regular hb.2
  have hd (t : ℝ) (ht : t ∈ Ioo 0 b) := p.gap_deriv q ⟨ht.1,ht.2.trans_le hb.2⟩
  have hg := growth hb.1 ((p.Tcont.sub q.Tcont).mono (Ioc_subset_Ioc_right hb.2))
    (p.gap_limit q) hr (fun t ht => ⟨_,hd t ht,h t ht⟩)
  obtain ⟨hn,hp⟩ := hg.compare hb.1 hr
  refine ⟨sub_nonneg.mp (hn b ⟨hb.1,le_rfl⟩),?_⟩
  rintro ⟨t,ht,hp'⟩
  exact sub_pos.mp (hp (Singular.exists_ne_zero_of_defect_pos (a := fun s => 1/(2*v.z s)) ht
    ((hd t ht).deriv.symm ▸ hp')))

def Barrier : Prop := ∀ t ∈ Ioo 0 r, StrictAntiOn (velocity t (p.T t)) (Ico (p.z t) 1)

theorem Barrier.compare (h : p.Barrier) (hb : b ∈ Ioc 0 r)
    (hz : ∀ t ∈ Ioo 0 b, p.z t ≤ q.z t) :
    q.T b ≤ p.T b ∧ ((∃ t ∈ Ioo 0 b, p.z t < q.z t) → q.T b < p.T b) := by
  have hh (t : ℝ) (ht : t ∈ Ioo 0 b) :
      p.difference q t-1/(2*q.z t)*(p.T t-q.T t) =
        velocity t (p.T t) (p.z t)-velocity t (p.T t) (q.z t) := by
    unfold difference velocity; ring
  have hm (t : ℝ) (ht : t ∈ Ioo 0 b) :
      p.z t ∈ Ico (p.z t) 1 ∧ q.z t ∈ Ico (p.z t) 1 :=
    ⟨⟨le_rfl,(p.zmem t ⟨ht.1,ht.2.le.trans hb.2⟩).2⟩,
     ⟨hz t ht,(q.zmem t ⟨ht.1,ht.2.le.trans hb.2⟩).2⟩⟩
  have hd := p.compare q q hb (fun t ht => by
    rw [← sub_nonneg,hh t ht,sub_nonneg]
    exact (h t ⟨ht.1,ht.2.trans_le hb.2⟩).antitoneOn (hm t ht).1 (hm t ht).2 (hz t ht))
  refine ⟨hd.1,?_⟩
  rintro ⟨t,ht,hn⟩
  apply hd.2
  refine ⟨t,ht,?_⟩
  rw [← sub_pos,hh t ht,sub_pos]
  exact h t ⟨ht.1,ht.2.trans_le hb.2⟩ (hm t ht).1 (hm t ht).2 hn

theorem above_reference (hb : b ∈ Ioc 0 r)
    (h : ∀ t ∈ Ioo 0 b, velocity t (q.T t) (q.z t) ≤ velocity t (q.T t) (p.z t)) :
    q.T b ≤ p.T b := by
  apply (p.compare q p hb ?_).1
  intro t ht
  have hm := h t ht
  unfold difference velocity at *
  simp only [div_eq_mul_inv] at *
  linarith only [hm]

end Varying
end
end FourCycles.Response.Order
