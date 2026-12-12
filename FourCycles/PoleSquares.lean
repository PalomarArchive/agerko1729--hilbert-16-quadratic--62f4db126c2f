module

public import FourCycles.PoleBasis

@[expose] public section

/-! # Positive rational certificate for the N derivative in §10

The polynomial left after subtracting the squares has strictly positive
nonzero coefficients. All operations in the certificate are exact.
-/

namespace FourCycles.PoleBasis
noncomputable section

private def squares (j z s : ℝ) :=
  265/4096*z^2*(j*s-4*z^2)^2 +
  515/4096*z^2*(j*s-2*z^2)^2 +
  261/1024*z*s*(z^2-1*j*s)^2 +
  2685/8192*z*(j*s-4*z^2)^2 +
  7/128*z^2*(j*s-4*z)^2 +
  261/1024*s*(z^2-1*j*s)^2 +
  963/8192*1*(j*s-4*z^2)^2 +
  421/4096*z*(j*s-8*z)^2 +
  243/4096*z*(j*s-4*z)^2 +
  261/2048*1*(j*s-4*z)^2 +
  359/256*z^2*(s^2-1*z^2)^2 +
  261/512*z*s*(s^2-1*z^2)^2 +
  2335/2048*z^2*(s^2-1*z)^2 +
  6021/2048*z*s*(s-1*z^2)^2 +
  3917/1024*z*(s^2-1*z)^2 +
  1843/2048*1*(s^2-1*z)^2 +
  123/1024*s*(s-1*z)^2

set_option maxRecDepth 7500 in
set_option maxHeartbeats 18000000 in
theorem Gs_positive {j z s : ℝ} (hj : 0 < j) (hz : 0 < z) (hs : 0 < s) :
    0 < Gs ((1+5*(z+s)+j)/2) (z+s) z := by
  have h₀ : 0 ≤ squares j z s := by unfold squares; positivity
  have h : 0 < Gs ((1+5*(z+s)+j)/2) (z+s) z-squares j z s := by
    unfold Gs G1 G w w1 squares
    ring_nf
    positivity
  exact h₀.trans_lt (sub_pos.mp h)

end
end FourCycles.PoleBasis
