module

public import FourCycles.PoleBasis

@[expose] public section

/-! # Signs for the polynomial and simple pole in §10 -/

namespace FourCycles.PoleBasis
noncomputable section

set_option maxHeartbeats 2000000 in
theorem Ddefect_positive {j z s : ℝ} (hj : 0 < j) (hz : 0 < z) (hs : 0 < s) :
    let b := z+s
    let a := (1+5*b+j)/2
    0 < P (H a b z) (D a b z-D a b 0/9) (D1 a b z) (D2 a b z) := by
  dsimp only [P,L,H,D,D1,D2]
  simp only [add_sub_cancel_left, sub_zero]
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
theorem Tdefect_positive {j z s : ℝ} (hj : 0 < j) (hz : 0 < z) (hs : 0 < s) :
    let b := z+s
    let a := (1+5*b+j)/2
    0 < P (H a b z) (T b z-T b 0/9) (T1 b z) (T2 b z) := by
  dsimp only [P,L,H,T,T1,T2]
  simp only [add_sub_cancel_left, sub_zero]
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
theorem D_inner_concave {j b t : ℝ} (hj : 0 < j) (hb : 0 < b) (ht : 0 ≤ t) :
    let a := (1+5*b+j)/2
    let z := b+(j/3+t)
    L (H a b z) (D1 a b z) (D2 a b z) < 0 := by
  dsimp only [L,H,D1,D2]
  rw [show b-(b+(j/3+t)) = -(j/3+t) by ring, neg_div_neg_eq]
  apply neg_pos.mp
  field_simp
  ring_nf
  positivity

end
end FourCycles.PoleBasis
