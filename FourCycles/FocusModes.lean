module

public import FourCycles.Field
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Real homogeneous forms for the three weak-focus tests

The oscillator has velocity w times the sum of a quarter-turn and
a small multiple of a quadratic. At each degree solve the equation
for the angular derivative. The residual of even degree is radial.
-/

namespace FourCycles.Focus
open Set
noncomputable section

structure Modes where
  q : ℝ
  b : ℝ
  c : ℝ
  e : ℝ

def rot (z : Plane) : Plane := (-z.2,z.1)
def sq (z : Plane) := z.1^2+z.2^2
def quad (a : Modes) (z : Plane) : Plane :=
  (a.q*z.1^2+a.b*z.1*z.2+a.c*z.2^2,z.1*z.2+a.e*z.2^2)

abbrev Coeff := ℕ → ℝ

def hom (n : ℕ) (c : Coeff) (z : Plane) :=
  ∑ i ∈ Finset.range (n+1), c i * z.1^i * z.2^(n-i)

def dir (n : ℕ) (c : Coeff) (z v : Plane) :=
  ∑ i ∈ Finset.range (n+1), c i *
    (i * z.1^(i-1) * v.1 * z.2^(n-i) + z.1^i * (n-i : ℕ) * z.2^(n-i-1) * v.2)

def divdiff (n : ℕ) (c : Coeff) (x : ℝ) := c n * ∑ i ∈ Finset.range n, x^i

theorem derivative (n : ℕ) (c : Coeff) {z : ℝ → Plane} {t : ℝ} {v : Plane}
    (hz : HasDerivAt z v t) : HasDerivAt (fun s => hom n c (z s)) (dir n c (z t) v) t := by
  unfold hom dir
  apply HasDerivAt.fun_sum
  intro i hi
  have hx : HasDerivAt (fun s => (z s).1) v.1 t := hz.fst
  have hy : HasDerivAt (fun s => (z s).2) v.2 t := hz.snd
  convert! ((hx.fun_pow i).const_mul (c i)).fun_mul (hy.fun_pow (n-i)) using 1
  ring

theorem linear (n : ℕ) (c : Coeff) (z v u : Plane) (w r : ℝ) :
    dir n c z (w • (v + r • u)) = w * (dir n c z v + r * dir n c z u) := by
  unfold dir
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem line (n : ℕ) (c : Coeff) (x : ℝ) : hom n c (x,0) = c n * x^n := by
  unfold hom
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have hh : n-i ≠ 0 := by simp only [Finset.mem_range] at hi; omega
    simp [hh]
  · simp

theorem endpoints (n : ℕ) (c : Coeff) (x : ℝ) :
    hom n c (x,0) - hom n c (1,0) = (x-1) * divdiff n c x := by
  rw [line,line,one_pow,divdiff,mul_left_comm,mul_geom_sum]
  ring

def rhs (a : Modes) (n : ℕ) (c : Coeff) (i : ℕ) :=
  (if i = 0 then 0 else ((i-1 : ℕ)*a.q+(n+1-i : ℕ)) * c (i-1)) +
  (if i ≤ n then (i*a.b+(n-i : ℕ)*a.e) * c i else 0) +
  (if i < n then (i+1 : ℕ)*a.c * c (i+1) else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem dir_rhs (a : Modes) (n : ℕ) (hn : n ≤ 7) (c : Coeff) (z : Plane) :
    dir n c z (quad a z) = hom (n+1) (rhs a n c) z := by
  interval_cases n <;> norm_num [dir,hom,rhs,quad,Finset.sum_range_succ] <;> ring

structure Jet (a : Modes) (n : ℕ) (c : Coeff) (d : ℝ) where
  E : ℝ → Plane → ℝ
  K : ℝ × ℝ → ℝ
  k0 : K (0,1) = 1
  contK : Continuous K
  ends : ∀ r x, E r (x,0) - E r (1,0) = (x-1)*K (r,x)
  rate : ∀ (w r : ℝ) {z : ℝ → Plane} {t : ℝ},
    HasDerivAt z (w • (rot (z t) + r • quad a (z t))) t →
    HasDerivAt (fun s => E r (z s))
      (w*r^(n-2) * (d*sq (z t)^(n/2) + r*dir n c (z t) (quad a (z t)))) t

def c2 : Coeff
  | 0 => 1/2
  | 2 => 1/2
  | _ => 0

noncomputable def jet2 (a : Modes) : Jet a 2 c2 0 where
  E _ := hom 2 c2
  K w := divdiff 2 c2 w.2
  k0 := by norm_num [divdiff,c2,Finset.sum_range_succ]
  contK := by unfold divdiff; fun_prop
  ends _ x := endpoints 2 c2 x
  rate w r _ _ h := by
    have hd := derivative 2 c2 h
    rw [linear] at hd
    have he (z : Plane) : dir 2 c2 z (rot z) = 0 := by
      norm_num [dir,c2,rot,Finset.sum_range_succ]
      ring
    simpa [he] using hd

noncomputable def Jet.next {a : Modes} {n : ℕ} {c g : Coeff} {u d : ℝ} (J : Jet a n c u)
    (hn : 2 ≤ n) (h0 : u = 0)
    (he : ∀ z, dir n c z (quad a z) + dir (n+1) g z (rot z) = d*sq z^((n+1)/2)) :
    Jet a (n+1) g d where
  E r z := J.E r z + r^(n-1) * hom (n+1) g z
  K w := J.K w + w.1^(n-1) * divdiff (n+1) g w.2
  k0 := by simp [J.k0,show n-1 ≠ 0 by omega]
  contK := by apply J.contK.add; unfold divdiff; fun_prop
  ends r x := by
    linear_combination J.ends r x + r^(n-1) * endpoints (n+1) g x
  rate w r z t hz := by
    have hd := (J.rate w r hz).fun_add ((derivative (n+1) g hz).const_mul (r^(n-1)))
    rw [linear] at hd
    convert! hd using 1
    rw [← he,h0,show n+1-2=n-1 by omega,show n-1=(n-2)+1 by omega,pow_succ]
    ring


end
end FourCycles.Focus
