module

public import FourCycles.PoleBasis

@[expose] public section

/-! # Positive rational certificate for the N curvature in §10

The polynomial left after subtracting the squares has strictly positive
nonzero coefficients. All operations in the certificate are exact.
-/

namespace FourCycles.PoleBasis
noncomputable section

set_option maxHeartbeats 2000000 in
private def squares (j z s : ℝ) : ℝ :=
  979/4096*j^3*z^4*s*(j*s-2*z^2)^2 +
  3617/8192*j^3*z^3*s*(j*s-4*z^2)^2 +
  75/2048*j^3*z^4*s*(j*s-4*z)^2 +
  63/2048*j^3*z*s*(j*s-4*z^3)^2 +
  363/1024*j^3*z^2*s*(j*s-4*z^2)^2 +
  2281/8192*j^3*z^3*s*(j*s-4*z)^2 +
  219/2048*j^3*z^3*s*(j*s-2*z)^2 +
  47/8192*j^3*z*s*(j*s-4*z^2)^2 +
  3869/8192*j^3*z^2*s*(j*s-4*z)^2 +
  979/4096*j^3*z*s*(j*s-2*z)^2 +
  4305/2048*j^2*z^4*(z^3-1*j*s^2)^2 +
  147/64*j^2*z^5*s*(z^2-1*j*s)^2 +
  1805/2048*j^3*z^4*s*(s^2-1*z^2)^2 +
  477/64*j^2*z^2*(z^4-1*j*s^3)^2 +
  3337/1024*j^2*z^4*s^2*(z^2-1*j*s)^2 +
  1129/2048*j*z^2*s*(z^4-1*j^2*s^2)^2 +
  10967/512*j^2*z^3*(z^3-1*j*s^2)^2 +
  73879/2048*j^2*z*s*(z^4-1*j*s^2)^2 +
  16795/2048*j^2*z*(z^4-1*j*s^3)^2 +
  47981/2048*j^2*z*(z^4-1*j*s^2)^2 +
  7181/1024*j^2*z^2*(z^3-1*j*s^2)^2 +
  2305/256*j^2*z^4*s*(z-1*j*s)^2 +
  3951/2048*j*z^2*(z^3-1*j^2*s^2)^2 +
  30621/2048*j^2*z*(z^3-1*j*s^3)^2 +
  43833/1024*j^2*z^2*s^2*(z^2-1*j*s)^2 +
  1669/1024*j^3*z*s*(s-1*z^3)^2 +
  4847/2048*j^2*(z^4-1*j*s^2)^2 +
  10241/2048*j^2*z^3*s*(z-1*j*s)^2 +
  60957/2048*j^2*z^3*(z-1*j*s^2)^2 +
  1693/2048*j*z^3*(z-1*j^2*s^2)^2 +
  81/64*j^2*s*(z^3-1*j*s^2)^2 +
  7371/512*j^2*z*s*(z^2-1*j*s^2)^2 +
  3661/256*j^2*z^2*s^2*(1-1*j*z*s)^2 +
  18897/2048*j^2*z^2*(z-1*j*s^2)^2 +
  2091/256*j^2*z^3*s*(1-1*j*s)^2 +
  345/256*j*z*(z^2-1*j^2*s^2)^2 +
  493/256*j^2*s*(z^2-1*j*s^2)^2 +
  1129/1024*j*z*s*(z-1*j^2*s^2)^2 +
  1805/2048*j^3*z*s*(s-1*z)^2 +
  21/64*j^2*(z^2-1*j*s^2)^2 +
  2101/1024*j^2*z*s*(z-1*j*s)^2 +
  251/1024*j*(z^2-1*j^2*s^2)^2 +
  48805/2048*j^2*z^5*s*(s^2-1*z^2)^2 +
  4831/512*j*z^4*s*(z^3-1*j*s^2)^2 +
  2111/512*z^2*(z^5-1*j^2*s^3)^2 +
  5973/512*j^2*z^3*s*(s^3-1*z^3)^2 +
  64727/1024*j*z*(z^5-1*j*s^3)^2 +
  54981/512*j*z^3*s*(z^3-1*j*s^2)^2 +
  146765/1024*j^2*z^4*(s^3-1*z)^2 +
  334847/2048*j^2*z^2*s*(s^2-1*z^3)^2 +
  1669/1024*j*z^4*s*(z*s^2-1*j)^2 +
  281683/1024*j^2*z^4*s*(1-1*s^2)^2 +
  61053/512*j^2*s*(s^2-1*z^3)^2 +
  9433/512*j*z*s*(z-1*j*s^2)^2

set_option maxRecDepth 7500 in
set_option maxHeartbeats 18000000 in
theorem numerator_positive {j z s : ℝ} (hj : 0 < j) (hz : 0 < z) (hs : 0 < s) :
    0 < numerator ((1+5*(z+s)+j)/2) (z+s) z := by
  have h₀ : 0 ≤ s^2*squares j z s := by unfold squares; positivity
  have h : 0 < numerator ((1+5*(z+s)+j)/2) (z+s) z-s^2*squares j z s := by
    unfold numerator Gss Gs F G2 G1 G w2 w1 w squares
    ring_nf
    positivity
  exact h₀.trans_lt (sub_pos.mp h)

end
end FourCycles.PoleBasis
