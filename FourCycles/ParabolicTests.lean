module

public import FourCycles.ParabolicExponentials

@[expose] public section

/-!
# Affine ratio tests

Each inequality holds on the entire indicated half-line.
The two integers supplied to the Horner test give a
rational lower bound for the excess of the exponential.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set

noncomputable section

namespace Tests

set_option maxRecDepth 8192

variable {t : ℝ}

def Check (t k : ℝ) := ∃ a : Ref, a.k=k ∧ Reject a t

theorem test0 (ht : 0<t) (hx : 0≤t) : Check t (5/12) := by
  let s : Poly.Slope := ⟨6,5,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 0) (n := 1) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.big ht hz (by decide) (by decide +kernel)

theorem test1 (ht : 0<t) (hx : 17/10≤t) : Check t (1/3) := by
  let s : Poly.Slope := ⟨3,2,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 8) (n := 25) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.big ht hz (by decide) (by decide +kernel)

theorem test2 (ht : 0<t) (hx : 27/10≤t) : Check t (2/7) := by
  let s : Poly.Slope := ⟨7,4,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 4) (n := 19) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.big ht hz (by decide) (by decide +kernel)

theorem test3 (ht : 0<t) (hx : 191/50≤t) : Check t (1/4) := by
  let s : Poly.Slope := ⟨2,1,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 19) (n := 12) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.big ht hz (by decide) (by decide +kernel)

theorem test4 (ht : 0<t) (hx : 27/5≤t) : Check t (2/9) := by
  let s : Poly.Slope := ⟨9,4,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 8) (n := 23) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.big ht hz (by decide) (by decide +kernel)

theorem test5 (ht : 0<t) (hx : 31/5≤t) : Check t (3/14) := by
  let s : Poly.Slope := ⟨7,3,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 5) (n := 9) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.big ht hz (by decide) (by decide +kernel)

theorem test6 (ht : 0<t) (hx : 48/5≤t) : Check t (1/5) := by
  let s : Poly.Slope := ⟨15,6,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 3) (n := 8) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.low ht 10 (by decide) hz (by decide) (by decide +kernel)

theorem test7 (ht : 0<t) (hx : 12≤t) : Check t (3/16) := by
  let s : Poly.Slope := ⟨24,9,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 7) (n := 25) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.low ht 16 (by decide) hz (by decide) (by decide +kernel)

theorem test8 (ht : 0<t) (hx : 19≤t) : Check t (7/40) := by
  let s : Poly.Slope := ⟨60,21,by decide,by decide⟩
  refine ⟨s.model,by norm_num [s,Poly.Slope.model],?_⟩
  have hz := s.excess_le (m := 6) (n := 35) (by norm_num) hx
    (by norm_num [Pade.bot,Pade.a,s])
  exact s.low ht 40 (by decide) hz (by decide) (by decide +kernel)

end Tests

end
end FourCycles.Quarter.Parabolic.Dirichlet
