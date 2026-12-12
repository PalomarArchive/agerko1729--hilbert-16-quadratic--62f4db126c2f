module

public import FourCycles.ShotInverse
public import FourCycles.ShotPassage

@[expose] public section

/-! # The undivided excursion obtained by joining two shots -/
namespace FourCycles.Slide.Passage
open Set sideShot
noncomputable section

variable {c : Perko.Chart} {s : Response.Side c} {a x : ℝ}
    (p : Passage s a) (ha : 0 < a)

def out (x : ℝ) := p.when (-(visit p.launch ha x))
def back (x : ℝ) := p.when (visit p.ret ha x)

theorem out_z (hx : x ∈ Icc 0 a) :
    p.z (p.out ha x) = p.launch.z (visit p.launch ha x) := by
  rw [out,p.z_eq,p.left (neg_nonpos.mpr (visit_range p.launch ha hx).1)]
  simp only [neg_neg]

theorem back_z (hx : x ∈ Icc 0 a) :
    p.z (p.back ha x)=p.ret.z (visit p.ret ha x) := by
  rw [back,p.z_eq,p.right (visit_range p.ret ha hx).1]

theorem out_sign (hs : s.k=1) (hx : x ∈ Ico 0 a) (hy : 0 < s.y x) :
    0 < s.v (p.z (p.out ha x)) := by
  have hx' := Ico_subset_Icc_self hx
  have h := sideShot.sign p.launch ha (rev_unit s) hs (visit_pos p.launch ha hx)
    (by rwa [visit_row p.launch ha hx'])
  rw [p.out_z ha hx']
  simpa only [←pow_two,neg_sq,s.unit,one_mul] using h

theorem back_sign (hs : s.k=1) (hx : x ∈ Ico 0 a) (hy : 0 < s.y x) :
    s.v (p.z (p.back ha x)) < 0 := by
  have hx' := Ico_subset_Icc_self hx
  have h := sideShot.sign p.ret ha s.unit hs (visit_pos p.ret ha hx)
    (by rwa [visit_row p.ret ha hx'])
  rw [p.back_z ha hx']
  simpa only [neg_mul,←pow_two,s.unit,one_mul,neg_pos] using h

def swing (hs : s.k=1) (hy : ∀ x ∈ Icc 0 a, 0 < s.y x) (hr : s.e*c.R (s.y a)<0)
    {test : ℝ → Prop} (hd : ∀ x ∈ Ioc 0 a, test (s.a x)) :
    s.Excursion p.z p.duration test where
  h := a
  pos := ha
  high := hy
  damping := hd
  restoring := hr
  out := p.out ha
  ret := p.back ha
  co := continuous_const.mul (continuous_const.add (visit_c p.launch ha).neg)
  cr := continuous_const.mul (continuous_const.add (visit_c p.ret ha))
  out_zero := by rw [out,visit_zero,when]; ring
  ret_zero := by rw [back,visit_zero]; rfl
  ob := by
    intro x hx
    rw [p.time_span,out,p.when_eq]
    have ht := visit_range p.launch ha hx
    exact ⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1).trans p.ret.pos.le⟩
  rb := by
    intro x hx
    rw [p.time_span,back,p.when_eq]
    have ht := visit_range p.ret ha hx
    exact ⟨(neg_nonpos.mpr p.launch.pos.le).trans ht.1,ht.2⟩
  oy := fun _ hx => by rw [p.out_z ha hx,visit_row p.launch ha hx]
  ry := fun _ hx => by rw [p.back_z ha hx,visit_row p.ret ha hx]
  ov := fun _ hx => p.out_sign ha hs hx (hy _ (Ico_subset_Icc_self hx))
  rv := fun _ hx => p.back_sign ha hs hx (hy _ (Ico_subset_Icc_self hx))
  meet := by rw [out,back,visit_top,visit_top,neg_zero]
  rest := by
    rw [p.out_z ha ⟨ha.le,le_rfl⟩,visit_top,p.launch.start]
    simp [turn,Response.Side.v,neg_div]

end
end FourCycles.Slide.Passage
