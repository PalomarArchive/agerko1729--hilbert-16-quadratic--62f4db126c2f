module

public import FourCycles.JacobiUpperPacked
public import FourCycles.JacobiPreReference

@[expose] public section

/-!
# Evaluation and homogeneity of the upper certificates

We read the packed cells over the reals and pass from homogeneous
coordinates to the chart where the section position is one.
-/

noncomputable section
namespace FourCycles.Jacobi.Sector
open Set

def sectionTriple (i : Region) (x y z : ℝ) : Triple ℝ :=
  let n := 6*(1+x)
  let b := match i with
    | .capped => 2+6*x
    | .far => 4+6*x
    | .small | .smallPlus => 2+3*x
    | .large | .largePlus => 3+6*x
  let e := match i with
    | .capped => y*(14*b)
    | .far => 11*n+y*(14*n)
    | .small => (4*n-6*b)+y*(14*b)
    | .smallPlus => y*(4*n-6*b)
    | .large => 3*(n-b)+y*(14*b)
    | .largePlus => y*(3*(n-b))
  let b := 12*(1+y)*b
  let a := 3*(1+y)*n
  let u := match i with
    | .far => 75*a
    | _ => 10*e
  let m := 15*(1+z)
  ⟨m*2*a,m*b,m*e,u+z*(16*e+16*a)⟩

def data (s : Triple ℝ) : Data ℝ :=
  let n := 2*s.m
  let b := s.b
  let e := s.e
  let u := s.u
  let r := n-b
  let d := s.m+e-u
  let t := b+e-s.m
  let y := b+u
  let h := 3*s.m+b+e
  let D := h+r
  let p := 5*b+2*e
  let z := n+u
  let v := 3*u-2*e
  let H := (4*y+D)*u-y*z
  let Hp := -(4*y+D)*y*u^2-D*z*u^2+(y*z)^2
  ⟨n,b,e,u,r,d,t,y,h,D,p,z,v,H,Hp⟩

def trial (i : Region) (s : Data ℝ) : Trial ℝ :=
  let B := 3*s.n
  let G := (5*s.y+s.D)*s.u*s.v+2*s.e*s.z*s.y
  match i with
  | .capped => ⟨B,6*s.h*s.u*s.n,s.n,0,1⟩
  | .far => ⟨B,(4*s.y*s.u+s.H)*s.n,s.n,0,1⟩
  | .small => ⟨B,G,s.v,0,1⟩
  | .smallPlus => ⟨B,G,s.v,2*s.n-3*s.b-6*s.e,9⟩
  | .large => ⟨B+2*s.v,G,s.v,0,1⟩
  | .largePlus => ⟨B+2*s.v,G,s.v,s.r-4*s.e,8⟩

def gain (i : Region) (s : Data ℝ) (t : Trial ℝ) : ℝ :=
  match i with
  | .smallPlus => 3*(s.h-s.r)*(s.h-3*s.r)*s.b*s.n^2*t.C-
    4*s.h^2*(s.b*(s.h-s.n)+s.u^2)*(s.t*t.C+t.c)
  | .largePlus => (3*(s.h-s.r)*(s.h-3*s.r)*s.n^2*4-4*s.h^2*(s.h-s.n)*(4*s.t+t.c))*s.n
  | _ => 0

def score (i : Region) (s : Data ℝ) (t : Trial ℝ) : Score ℝ :=
  let K := s.n*t.G*(s.h*s.u+s.b*s.n)-5*t.B*s.h*s.u*t.T*s.u*s.d
  let W := t.C*t.B*s.p^2*s.n^2*s.h*s.u*t.T*s.u
  let J := t.C*t.B*s.h*s.u*t.T*s.u*(s.D*(s.h-4*s.r)*s.n^2-25*s.t*s.z^2*s.d)+
    5*t.C*s.n*t.G*s.u^2*s.h*((3*s.b+2*s.e)*s.n+s.t*s.u)+5*t.c*s.z^2*K
  let M := 5*t.C*s.n*t.G*s.u^2*s.h*s.n*(s.h-s.r)
  let F₂ := (7*t.B-s.n)*t.G^2
  let F₁ := 2*F₂-5*t.B*(2*s.y*s.u+3*s.H)*t.G*t.T
  let F₀ := F₁-F₂+5*t.B*t.T^2*(s.H^2+2*s.H*s.y*s.u+2*(s.y*s.u)^2-s.Hp)
  let L := (t.B+3*s.n)^2*W*t.G^2
  ⟨K,J,M,W,F₀,F₁,F₂,L,gain i s t⟩

def values (t : Trial ℝ) (v : Score ℝ) : Values ℝ :=
  ⟨v.K,v.J,4*t.B*v.J*v.F₀-v.L,4*t.B*(v.J*v.F₁+v.M*v.F₀)-2*v.L,
    4*t.B*(v.J*v.F₂+v.M*v.F₁)-v.L,v.R⟩

def witness (i : Region) (y : ℝ) : ℝ :=
  match i with
  | .smallPlus | .largePlus | .capped => y^4
  | _ => 1

def tests (i : Region) (x : Triple ℝ) :=
  let s := data x
  let t := trial i s
  values t (score i s t)

namespace Packed
variable (x : Fin 3 → ℝ) (i : Region)

def readTriple (s : Triple P) : Triple ℝ :=
  ⟨Packing.Poly.eval x s.m,Packing.Poly.eval x s.b,Packing.Poly.eval x s.e,
    Packing.Poly.eval x s.u⟩

def readData (s : Data P) : Data ℝ :=
  ⟨Packing.Poly.eval x s.n,Packing.Poly.eval x s.b,Packing.Poly.eval x s.e,
    Packing.Poly.eval x s.u,Packing.Poly.eval x s.r,Packing.Poly.eval x s.d,Packing.Poly.eval x s.t,
    Packing.Poly.eval x s.y,Packing.Poly.eval x s.h,Packing.Poly.eval x s.D,Packing.Poly.eval x s.p,
    Packing.Poly.eval x s.z,Packing.Poly.eval x s.v,Packing.Poly.eval x s.H,Packing.Poly.eval x s.Hp⟩

def readTrial (s : Trial P) : Trial ℝ :=
  ⟨Packing.Poly.eval x s.B,Packing.Poly.eval x s.G,Packing.Poly.eval x s.T,
    Packing.Poly.eval x s.c,Packing.Poly.eval x s.C⟩

def readScore (s : Score P) : Score ℝ :=
  ⟨Packing.Poly.eval x s.K,Packing.Poly.eval x s.J,Packing.Poly.eval x s.M,
    Packing.Poly.eval x s.W,Packing.Poly.eval x s.F₀,Packing.Poly.eval x s.F₁,Packing.Poly.eval x s.F₂,
    Packing.Poly.eval x s.L,Packing.Poly.eval x s.R⟩

def readValues (s : Values P) : Values ℝ :=
  ⟨Packing.Poly.eval x s.K,Packing.Poly.eval x s.J,Packing.Poly.eval x s.c₀,
    Packing.Poly.eval x s.c₁,Packing.Poly.eval x s.c₂,Packing.Poly.eval x s.R⟩

theorem eval_section (a b c : P) : readTriple x (sectionTriple i a b c) =
    Sector.sectionTriple i (Packing.Poly.eval x a) (Packing.Poly.eval x b) (Packing.Poly.eval x c) := by
  cases i <;> simp [readTriple,sectionTriple,Sector.sectionTriple]

theorem eval_data (s : Triple P) : readData x (data s) = Sector.data (readTriple x s) := by
  simp [readData,readTriple,data,Sector.data]

theorem eval_trial (s : Data P) : readTrial x (trial i s) = Sector.trial i (readData x s) := by
  cases i <;> simp [readData,readTrial,trial,Sector.trial]

theorem eval_gain (s : Data P) (t : Trial P) :
    Packing.Poly.eval x (gain i s t) = Sector.gain i (readData x s) (readTrial x t) := by
  cases i <;> simp [readData,readTrial,gain,Sector.gain]

theorem eval_score (s : Data P) (t : Trial P) :
    readScore x (score i s t) = Sector.score i (readData x s) (readTrial x t) := by
  simp [readData,readTrial,readScore,score,Sector.score,eval_gain]

theorem eval_values (s : Trial P) (t : Score P) :
    readValues x (values s t) = Sector.values (readTrial x s) (readScore x t) := by
  simp [readTrial,readScore,readValues,values,Sector.values]

theorem eval_witness (y : P) : Packing.Poly.eval x (witness i y) = Sector.witness i (Packing.Poly.eval x y) := by
  cases i <;> simp [witness,Sector.witness]

theorem eval_tests : readValues x (row i) = tests i (Sector.sectionTriple i (x 0) (x 1) (x 2)) := by
  simp only [tests,row,eval_values,eval_score,eval_trial,eval_data,eval_section,Packing.Poly.eval_var]

end Packed

structure Signs (v : Values ℝ) : Prop where
  K : 0 < v.K
  J : 0 < v.J
  c₀ : 0 < v.c₀
  c₁ : 0 < v.c₁
  c₂ : 0 < v.c₂
  R : 0 ≤ v.R

theorem signs (i : Region) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 < witness i y) :
    Signs (tests i (sectionTriple i x y z)) := by
  let u : Fin 3 → ℝ := ![x,y,z]
  have hu : ∀ i, 0 ≤ u i := by intro j; fin_cases j <;> simp [u,hx,hy,hz]
  have he : Packed.readValues u (Packed.row i)=tests i (sectionTriple i x y z) := Packed.eval_tests u i
  rw [←he]
  have h₀ : 0 < witness i (u 1) := hw
  constructor
  · have h := Packing.Poly.sound (Packed.K i) hu
    rw [Packing.Poly.eval_sub,Packed.eval_witness,Packing.Poly.eval_var] at h
    exact h₀.trans_le (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.J i) hu
    rw [Packing.Poly.eval_sub,Packed.eval_witness,Packing.Poly.eval_var] at h
    exact h₀.trans_le (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.c₀ i) hu
    rw [Packing.Poly.eval_sub,Packed.eval_witness,Packing.Poly.eval_var] at h
    exact h₀.trans_le (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.c₁ i) hu
    rw [Packing.Poly.eval_sub,Packed.eval_witness,Packing.Poly.eval_var] at h
    exact h₀.trans_le (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.c₂ i) hu
    rw [Packing.Poly.eval_sub,Packed.eval_witness,Packing.Poly.eval_var] at h
    exact h₀.trans_le (sub_nonneg.mp h)
  · exact Packing.Poly.sound (Packed.R i) hu

def Data.scale (s : Data ℝ) (v : ℝ) : Data ℝ :=
  ⟨v*s.n,v*s.b,v*s.e,
    v*s.u,v*s.r,v*s.d,v*s.t,
    v*s.y,v*s.h,v*s.D,v*s.p,
    v*s.z,v*s.v,v^2*s.H,v^4*s.Hp⟩

def Triple.scale (s : Triple ℝ) (v : ℝ) : Triple ℝ :=
  ⟨v*s.m,v*s.b,v*s.e,
    v*s.u⟩

def Trial.scale (s : Trial ℝ) (v : ℝ) : Trial ℝ :=
  ⟨v*s.B,v^3*s.G,v*s.T,
    v*s.c,s.C⟩

def Score.scale (s : Score ℝ) (v : ℝ) : Score ℝ :=
  ⟨v^6*s.K,v^9*s.J,v^9*s.M,
    v^9*s.W,v^7*s.F₀,v^7*s.F₁,v^7*s.F₂,
    v^17*s.L,v^5*s.R⟩

def Values.scale (s : Values ℝ) (v : ℝ) : Values ℝ :=
  ⟨v^6*s.K,v^9*s.J,v^17*s.c₀,
    v^17*s.c₁,v^17*s.c₂,v^5*s.R⟩

theorem data_scale (x : Triple ℝ) (v : ℝ) : data (x.scale v)=(data x).scale v := by
  simp only [data,Triple.scale,Data.scale]
  congr 1 <;> ring

theorem trial_scale (i : Region) (s : Data ℝ) (v : ℝ) : trial i (s.scale v)=(trial i s).scale v := by
  cases i <;> simp only [trial,Data.scale,Trial.scale] <;> congr 1 <;> ring

theorem gain_scale (i : Region) (s : Data ℝ) (t : Trial ℝ) (v : ℝ) :
    gain i (s.scale v) (t.scale v)=v^5*gain i s t := by
  cases i <;> simp only [gain,Data.scale,Trial.scale] <;> ring

theorem score_scale (i : Region) (s : Data ℝ) (t : Trial ℝ) (v : ℝ) :
    score i (s.scale v) (t.scale v)=(score i s t).scale v := by
  simp only [score,Score.scale,gain_scale]
  simp only [Data.scale,Trial.scale]
  congr 1 <;> ring

theorem values_scale (s : Trial ℝ) (t : Score ℝ) (v : ℝ) :
    values (s.scale v) (t.scale v)=(values s t).scale v := by
  simp only [values,Values.scale,Trial.scale,Score.scale]
  congr 1 <;> ring

theorem tests_scale (i : Region) (x : Triple ℝ) (v : ℝ) : tests i (x.scale v)=(tests i x).scale v := by
  simp only [tests,data_scale,trial_scale,score_scale,values_scale]

theorem Signs.unscale {s : Values ℝ} {v : ℝ} (h : Signs (s.scale v)) (hp : 0 < v) : Signs s := by
  constructor
  · exact pos_of_mul_pos_right h.K (pow_nonneg hp.le _)
  · exact pos_of_mul_pos_right h.J (pow_nonneg hp.le _)
  · exact pos_of_mul_pos_right h.c₀ (pow_nonneg hp.le _)
  · exact pos_of_mul_pos_right h.c₁ (pow_nonneg hp.le _)
  · exact pos_of_mul_pos_right h.c₂ (pow_nonneg hp.le _)
  · exact nonneg_of_mul_nonneg_right h.R (pow_pos hp _)

end FourCycles.Jacobi.Sector
