module

public import FourCycles.FocusModes

@[expose] public section

/-! # Homological equations in degrees three through eight -/

namespace FourCycles.Focus
noncomputable section

def solve3 (u : Coeff) : Coeff
  | 0 => (-u 1 - 2*u 3)/3
  | 1 => u 0
  | 2 => -u 3
  | 3 => (2*u 0 + u 2)/3
  | _ => 0

theorem solve3_eq (u : Coeff) (z : Plane) :
    hom 3 u z + dir 3 (solve3 u) z (rot z) = 0 * sq z ^ 1 := by
  norm_num [hom,dir,rot,solve3,sq,Finset.sum_range_succ]
  ring

def c3 (a : Modes) := solve3 (rhs a 2 c2)

def jet3 (a : Modes) : Jet a 3 (c3 a) 0 :=
  (jet2 a).next (by decide) rfl fun z => by
    rw [dir_rhs a 2 (by decide)]
    exact solve3_eq (rhs a 2 c2) z

def mean4 (u : Coeff) := (3*u 0 + u 2 + 3*u 4)/8

def solve4 (u : Coeff) : Coeff
  | 1 => (5*u 0 - u 2 - 3*u 4)/8
  | 2 => (u 1)/2
  | 3 => (3*u 0 + u 2 - 5*u 4)/8
  | 4 => (u 1 + u 3)/4
  | _ => 0

theorem solve4_eq (u : Coeff) (z : Plane) :
    hom 4 u z + dir 4 (solve4 u) z (rot z) = mean4 u * sq z ^ 2 := by
  norm_num [hom,dir,rot,solve4,mean4,sq,Finset.sum_range_succ]
  ring

def c4 (a : Modes) := solve4 (rhs a 3 (c3 a))

def d4 (a : Modes) := mean4 (rhs a 3 (c3 a))

def jet4 (a : Modes) : Jet a 4 (c4 a) (d4 a) :=
  (jet3 a).next (by decide) rfl fun z => by
    rw [dir_rhs a 3 (by decide)]
    exact solve4_eq (rhs a 3 (c3 a)) z

def solve5 (u : Coeff) : Coeff
  | 0 => (-3*u 1 - 2*u 3 - 8*u 5)/15
  | 1 => u 0
  | 2 => (-u 3 - 4*u 5)/3
  | 3 => (4*u 0 + u 2)/3
  | 4 => -u 5
  | 5 => (8*u 0 + 2*u 2 + 3*u 4)/15
  | _ => 0

theorem solve5_eq (u : Coeff) (z : Plane) :
    hom 5 u z + dir 5 (solve5 u) z (rot z) = 0 * sq z ^ 2 := by
  norm_num [hom,dir,rot,solve5,sq,Finset.sum_range_succ]
  ring

def c5 (a : Modes) := solve5 (rhs a 4 (c4 a))

def jet5 (a : Modes) (h4 : d4 a = 0) : Jet a 5 (c5 a) 0 :=
  (jet4 a).next (by decide) h4 fun z => by
    rw [dir_rhs a 4 (by decide)]
    exact solve5_eq (rhs a 4 (c4 a)) z

def mean6 (u : Coeff) := (5*u 0 + u 2 + u 4 + 5*u 6)/16

def solve6 (u : Coeff) : Coeff
  | 1 => (11*u 0 - u 2 - u 4 - 5*u 6)/16
  | 2 => (u 1)/2
  | 3 => (5*u 0 + u 2 - u 4 - 5*u 6)/6
  | 4 => (2*u 1 + u 3)/4
  | 5 => (5*u 0 + u 2 + u 4 - 11*u 6)/16
  | 6 => (2*u 1 + u 3 + 2*u 5)/12
  | _ => 0

theorem solve6_eq (u : Coeff) (z : Plane) :
    hom 6 u z + dir 6 (solve6 u) z (rot z) = mean6 u * sq z ^ 3 := by
  norm_num [hom,dir,rot,solve6,mean6,sq,Finset.sum_range_succ]
  ring

def c6 (a : Modes) := solve6 (rhs a 5 (c5 a))

def d6 (a : Modes) := mean6 (rhs a 5 (c5 a))

def jet6 (a : Modes) (h4 : d4 a = 0) : Jet a 6 (c6 a) (d6 a) :=
  (jet5 a h4).next (by decide) rfl fun z => by
    rw [dir_rhs a 5 (by decide)]
    exact solve6_eq (rhs a 5 (c5 a)) z

def solve7 (u : Coeff) : Coeff
  | 0 => (-15*u 1 - 6*u 3 - 8*u 5 - 48*u 7)/105
  | 1 => u 0
  | 2 => (-3*u 3 - 4*u 5 - 24*u 7)/15
  | 3 => (6*u 0 + u 2)/3
  | 4 => (-u 5 - 6*u 7)/3
  | 5 => (24*u 0 + 4*u 2 + 3*u 4)/15
  | 6 => -u 7
  | 7 => (48*u 0 + 8*u 2 + 6*u 4 + 15*u 6)/105
  | _ => 0

theorem solve7_eq (u : Coeff) (z : Plane) :
    hom 7 u z + dir 7 (solve7 u) z (rot z) = 0 * sq z ^ 3 := by
  norm_num [hom,dir,rot,solve7,sq,Finset.sum_range_succ]
  ring

def c7 (a : Modes) := solve7 (rhs a 6 (c6 a))

def jet7 (a : Modes) (h4 : d4 a = 0) (h6 : d6 a = 0) : Jet a 7 (c7 a) 0 :=
  (jet6 a h4).next (by decide) h6 fun z => by
    rw [dir_rhs a 6 (by decide)]
    exact solve7_eq (rhs a 6 (c6 a)) z

def mean8 (u : Coeff) := (35*u 0 + 5*u 2 + 3*u 4 + 5*u 6 + 35*u 8)/128

def solve8 (u : Coeff) : Coeff
  | 1 => (93*u 0 - 5*u 2 - 3*u 4 - 5*u 6 - 35*u 8)/128
  | 2 => (u 1)/2
  | 3 => (511*u 0 + 73*u 2 - 33*u 4 - 55*u 6 - 385*u 8)/384
  | 4 => (3*u 1 + u 3)/4
  | 5 => (385*u 0 + 55*u 2 + 33*u 4 - 73*u 6 - 511*u 8)/384
  | 6 => (3*u 1 + u 3 + u 5)/6
  | 7 => (35*u 0 + 5*u 2 + 3*u 4 + 5*u 6 - 93*u 8)/128
  | 8 => (3*u 1 + u 3 + u 5 + 3*u 7)/24
  | _ => 0

theorem solve8_eq (u : Coeff) (z : Plane) :
    hom 8 u z + dir 8 (solve8 u) z (rot z) = mean8 u * sq z ^ 4 := by
  norm_num [hom,dir,rot,solve8,mean8,sq,Finset.sum_range_succ]
  ring

def c8 (a : Modes) := solve8 (rhs a 7 (c7 a))

def d8 (a : Modes) := mean8 (rhs a 7 (c7 a))

def jet8 (a : Modes) (h4 : d4 a = 0) (h6 : d6 a = 0) : Jet a 8 (c8 a) (d8 a) :=
  (jet7 a h4 h6).next (by decide) rfl fun z => by
    rw [dir_rhs a 7 (by decide)]
    exact solve8_eq (rhs a 7 (c7 a)) z

end
end FourCycles.Focus
