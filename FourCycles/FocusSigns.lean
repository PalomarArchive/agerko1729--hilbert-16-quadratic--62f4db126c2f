module

public import FourCycles.FocusJets

@[expose] public section

/-! # The first three Lyapunov obstructions in the oscillator frame -/

namespace FourCycles.Focus
noncomputable section

def P (a : Modes) :=
  a.b^2*a.q + a.b^2 + 2*a.b*a.e - 4*a.e^2*a.q + 4*a.q^3 - 3*a.q - 1

theorem d4_eq (a : Modes) : 8*d4 a = a.b*a.c + a.b*a.q + 2*a.c*a.e - a.e := by
  norm_num [d4,mean4,rhs,c3,solve3,c2]
  ring

def correction6 (a : Modes) :=
  -2*(-a.b^3 + 39*a.b^2*a.e + 10*a.b*a.c^2 + 114*a.b*a.c*a.q + 37*a.b*a.c + 158*a.b*a.e^2
    + 124*a.b*a.q^2 + 101*a.b*a.q + 27*a.b + 20*a.c^2*a.e + 228*a.c*a.e*a.q + 74*a.c*a.e
    + 152*a.e^3 + 288*a.e*a.q^2 + 182*a.e*a.q + 34*a.e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem d6_corrected (a : Modes) :
    48*(a.b+2*a.e)*d6 a = a.e*(a.b-3*a.e)*P a + d4 a*correction6 a := by
  simp [d6,d4,P,correction6,mean6,mean4,rhs,c5,solve5,c4,solve4,c3,solve3,c2]
  ring

theorem d6_eq (a : Modes) (h : d4 a = 0) :
    48*(a.b+2*a.e)*d6 a = a.e*(a.b-3*a.e)*P a := by
  simpa [h] using d6_corrected a

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem d8_eq (a : Modes) (hb : a.b = 3*a.e) (hc : a.c = (1-3*a.q)/5) :
    1600*d8 a = -a.e*(a.q-2)*(3*a.q-1)*P a := by
  simp [d8,mean8,P,rhs,c7,solve7,c6,solve6,c5,solve5,c4,solve4,c3,solve3,c2,hb,hc]
  ring


end
end FourCycles.Focus
