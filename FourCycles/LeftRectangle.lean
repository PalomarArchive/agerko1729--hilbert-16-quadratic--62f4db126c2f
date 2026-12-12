module

public import FourCycles.LeftBatch

@[expose] public section

/-! # The six rectangle rows of §7.2 -/

namespace FourCycles.Source
open Packing
noncomputable section

structure Rectangle where
  band : Band
  i : ℤ
  j : ℤ
  h : ℤ
  c : ℤ
  d : ℤ
  k : ℤ
  near : Bool

namespace Rectangle

def J (b : Rectangle) (m : ℝ) := (b.i+b.j*m)/(b.h:ℝ)
def factor (b : Rectangle) (m : ℝ) := (b.c+b.d*m)/(b.k:ℝ)
def upper (b : Rectangle) (m : ℝ) := if b.near then 2*(2-m) else 1/(1+2*m)^2

def point (b : Rectangle) (high upper : Bool) (s x : ℝ) : Point ℝ :=
  let M := b.band.M s
  let N := b.band.N s
  let a := (b.i:ℝ) * N + (b.j:ℝ) * M
  let u := (b.h:ℝ) * N * (1+x)^2
  let r := ((b.c:ℝ)*N + (b.d:ℝ)*M) * (b.h:ℝ) * M * (1+x)
  let t := (b.k:ℝ) * a * N
  let e := if b.near then 2*(2*N-M) else N^2
  let f := if b.near then N else (N+2*M)^2
  ⟨M,N,a,u,if high then r else 1,if high then t else 1,
    if upper then e else 0,if upper then f else 1⟩


def grid (b : Rectangle) (high upper : Bool) : Point (Poly 4) :=
  let s := Poly.var 0
  let x := Poly.var 1
  let M := Poly.const b.band.hi+Poly.const b.band.lo*s
  let N := Poly.const b.band.base*(1+s)
  let a := Poly.const b.i * N + Poly.const b.j * M
  let u := Poly.const b.h * N * (1+x)^2
  let r := (Poly.const b.c*N + Poly.const b.d*M) * Poly.const b.h * M * (1+x)
  let t := Poly.const b.k * a * N
  let e := if b.near then 2*(2*N-M) else N^2
  let f := if b.near then N else (N+2*M)^2
  ⟨M,N,a,u,if high then r else 1,if high then t else 1,
    if upper then e else 0,if upper then f else 1⟩


theorem grid_eval (b : Rectangle) (i j : Bool) (u : Fin 4 → ℝ) :
    (grid b i j).map (Poly.eval u)=point b i j (u 0) (u 1) := by
  simp only [Point.map,grid,point,Band.M,Band.N,eval_ite,Poly.eval_add,Poly.eval_sub,Poly.eval_mul,
    Poly.eval_pow,Poly.eval_ofNat,Poly.eval_one,Poly.eval_zero,Poly.eval_var,Poly.eval_const]

def certificate (b : Rectangle) (w : ℕ) : Prop :=
  ∀ i j : Bool, Poly.Test w ((b.grid i j).check false b.band.last)

theorem point_ok {b : Rectangle} {w : ℕ} (hc : b.certificate w)
    {s x : ℝ} (hs : 0 ≤ s) (hs' : b.band.last=true → 0 < s) (hx : 0 ≤ x) (i j : Bool) :
    (b.point i j s x).ok := by
  intro z hz
  have he := Point.sound (hc i j) ![s,x,0,z] (vector_nonneg hs hx le_rfl hz) hs'
  rw [grid_eval] at he
  exact he

set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

def row1 : Rectangle := ⟨⟨0,3,2,false⟩,0,1,1,3,0,2,false⟩
theorem check1 : row1.certificate 255 := by unfold certificate; decide +kernel

def row2 : Rectangle := ⟨⟨75,92,50,false⟩,-4,7,5,3,0,2,false⟩
theorem check2 : row2.certificate 255 := by unfold certificate; decide +kernel

def row3 : Rectangle := ⟨⟨46,50,25,true⟩,1,0,2,3,0,2,false⟩
theorem check3 : row3.certificate 255 := by unfold certificate; decide +kernel

def row4 : Rectangle := ⟨⟨184,195,100,false⟩,-4,7,5,7,-3,1,false⟩
theorem check4 : row4.certificate 255 := by unfold certificate; decide +kernel

def row5 : Rectangle := ⟨⟨39,40,20,true⟩,3,0,2,7,-3,1,false⟩
theorem check5 : row5.certificate 255 := by unfold certificate; decide +kernel

def row6 : Rectangle := ⟨⟨39,40,20,true⟩,-4,7,5,7,-3,1,true⟩
theorem check6 : row6.certificate 255 := by unfold certificate; decide +kernel

theorem normalized {b : Rectangle} {w : ℕ} (hc : b.certificate w)
    {m x : ℝ} (hm : b.band.contains m) (hpos : 0 < m) (hJ : 0 < b.J m)
    (hh : (0:ℝ) < b.h) (hk : (0:ℝ) < b.k) (hx : 0 ≤ x) (i j : Bool) :
    good m (b.J m/(1+x)^2) (if i then b.factor m*m*(1+x)/b.J m else 1)
      (if j then b.upper m else 0) := by
  obtain ⟨s,hs,hs',hN,he⟩ := Band.param hm
  let p := b.point i j s x
  let M := b.band.M s
  let N := b.band.N s
  let a := (b.i:ℝ)*N+b.j*M
  have hN' : 0 < N := hN
  have hM : M=m*N := (div_eq_iff hN.ne').mp he
  have hm' : 0 < M := by rw [hM]; positivity
  have ha : a=(b.h:ℝ)*N*b.J m := by unfold a J; rw [hM]; field_simp
  have ha' : 0 < a := by rw [ha]; positivity
  have hpN : 0 < p.N := hN
  have hpb : 0 < p.b := by change 0 < (b.h:ℝ)*N*(1+x)^2; positivity
  have hps : 0 < p.s := by change 0 < (if i then (b.k:ℝ)*a*N else 1); split_ifs <;> positivity
  have hpf : 0 < p.f := by
    change 0 < (if j then (if b.near then N else (N+2*M)^2) else 1)
    split_ifs <;> positivity
  have hp := Point.good (point_ok hc hs hs' hx i j) hpN hpb hps hpf
  change good (M/N) (p.a/p.b) (p.r/p.s) (p.e/p.f) at hp
  have hpa : p.a/p.b=b.J m/(1+x)^2 := by
    change a/((b.h:ℝ)*N*(1+x)^2)=_
    rw [ha]; field_simp
  have hpr : p.r/p.s=(if i then b.factor m*m*(1+x)/b.J m else 1) := by
    change (if i then ((b.c:ℝ)*N+b.d*M)*b.h*M*(1+x) else 1) /
      (if i then (b.k:ℝ)*a*N else 1)=_
    split_ifs
    · rw [ha,hM,factor]; field_simp
    norm_num
  have hpe : p.e/p.f=(if j then b.upper m else 0) := by
    change (if j then (if b.near then 2*(2*N-M) else N^2) else 0) /
      (if j then (if b.near then N else (N+2*M)^2) else 1)=_
    unfold upper
    rw [hM]
    split_ifs <;> field_simp
  rwa [show M/N=m from he,hpa,hpr,hpe] at hp

theorem apply {b : Rectangle} {w : ℕ} (hc : b.certificate w)
    {m A ρ η : ℝ} (hb : b.band.contains m) (hh : (0:ℝ)<b.h) (hk : (0:ℝ)<b.k)
    (hA : 0 < A) (hJ : A ≤ b.J m) (hM : b.J m ≤ m) (hρ : A ≤ ρ)
    (hhigh : ρ ≤ b.factor m*Real.sqrt (m*A)) (he : 0 ≤ η) (hf : η ≤ b.upper m) :
    good m A (ρ/A) η := by
  have hJ' := hA.trans_le hJ
  have hm := hJ'.trans_le hM
  have hr := hA.trans_le hρ
  have hfac := pos_of_mul_pos_left (hr.trans_le hhigh) (Real.sqrt_nonneg _)
  let x := Real.sqrt (b.J m/A)-1
  have hx : 0 ≤ x := by
    apply sub_nonneg.mpr
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow,one_le_div hA]
    exact hJ
  have hy : 0 < 1+x := by positivity
  have hj : (1+x)^2=b.J m/A := by
    unfold x
    rw [show 1+(Real.sqrt (b.J m/A)-1)=Real.sqrt (b.J m/A) by ring,Real.sq_sqrt (by positivity)]
  have hi := (eq_div_iff hA.ne').mp hj
  have hroot : Real.sqrt (m*A) ≤ m/(1+x) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hy)]
    linarith only [mul_le_mul_of_nonneg_left (hi.le.trans hM) hm.le]
  let r := b.factor m*m*(1+x)/b.J m
  have hr' : ρ/A ≤ r := by
    have he : r = b.factor m*(m/(1+x))/A := by
      unfold r; rw [← hi]; field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (hhigh.trans
      (mul_le_mul_of_nonneg_left hroot hfac.le)) hA.le
  have H (i j : Bool) : good m A (if i then r else 1) (if j then b.upper m else 0) := by
    have h := normalized hc hb hm hJ' hh hk hx i j
    rwa [show b.J m/(1+x)^2=A by rw [← hi]; field_simp] at h
  have ht (j : Bool) : good m A (ρ/A) (if j then b.upper m else 0) :=
    good.shift (H false j) (H true j) hm zero_lt_one ((one_le_div hA).mpr hρ) hr'
  exact good.eta (ht false) (ht true) hm (div_pos hr hA) he hf

end Rectangle

end
end FourCycles.Source
