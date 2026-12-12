module

public import FourCycles.Normal
public import FourCycles.Retention
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Affine perturbation of the field (Lemma 2.3)

The direction is a positive quarter-turn applied to the gradient of
the product of an affine separator and the divergence. The weighted
determinant identity below is for given trajectory and variation columns.
-/

namespace FourCycles.Retention

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

structure Affine where
  x : ℝ
  y : ℝ
  c : ℝ

def Affine.eval (a : Affine) (z : Plane) := a.x * z.1 + a.y * z.2 + a.c

def Affine.scale (a : Affine) (k : ℝ) : Affine := ⟨k*a.x,k*a.y,k*a.c⟩
def Affine.add (a b : Affine) : Affine := ⟨a.x+b.x,a.y+b.y,a.c+b.c⟩
def Affine.const (c : ℝ) : Affine := ⟨0,0,c⟩

def divergence (F : Field) : Affine :=
  ⟨2*F.X.xx + F.Y.xy, F.X.xy + 2*F.Y.yy, F.X.x + F.Y.y⟩

def vx (F : Field) (a : Affine) : Affine :=
  (a.scale (-(divergence F).y)).add ((divergence F).scale (-a.y))
def vy (F : Field) (a : Affine) : Affine :=
  (a.scale (divergence F).x).add ((divergence F).scale a.x)
def direction (F : Field) (a : Affine) (z : Plane) : Plane :=
  ((vx F a).eval z, (vy F a).eval z)

def Affine.perturb (v : Affine) (f : Poly) (e : ℝ) :=
  { f with x := f.x + e*v.x, y := f.y + e*v.y, c := f.c + e*v.c }

def perturb (F : Field) (a : Affine) (e : ℝ) : Field :=
  ⟨(vx F a).perturb F.X e, (vy F a).perturb F.Y e⟩

theorem quad_fixed (F : Field) (a : Affine) (e : ℝ) : (perturb F a e).quad = F.quad := rfl

theorem perturb_eval (F : Field) (a : Affine) (e : ℝ) (z : Plane) :
    (perturb F a e).eval z = F.eval z + e • direction F a z := by
  ext <;> simp [perturb,Field.eval,Poly.eval,Affine.perturb,direction,Affine.eval] <;> ring

theorem divergence_eval (F : Field) (z : Plane) : (divergence F).eval z = F.trace z := by
  unfold Field.trace Poly.dx Poly.dy Affine.eval divergence
  ring

private lemma first {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => (z s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

private lemma second {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => (z s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

private lemma Affine.rate (a : Affine) {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt z v t) :
    HasDerivAt (fun s => a.eval (z s)) (a.x * v.1 + a.y * v.2) t :=
  ((((first h).const_mul a.x).add ((second h).const_mul a.y)).add_const a.c)

private lemma poly_rate (p : Poly) {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt z v t) :
    HasDerivAt (fun s => p.eval (z s)) (p.dx (z t) * v.1 + p.dy (z t) * v.2) t := by
  have dx := first h
  have dy := second h
  have d₁ := (dx.pow 2).const_mul p.xx
  have d₂ := (dx.const_mul p.xy).mul dy
  have d₃ := (dy.pow 2).const_mul p.yy
  have d₄ := dx.const_mul p.x
  have d₅ := dy.const_mul p.y
  convert! ((((d₁.add d₂).add d₃).add d₄).add d₅).add_const p.c using 1
  simp only [Poly.dx,Poly.dy,Nat.cast_ofNat]
  ring

/-- Jacobian action at a point. -/
def jac (F : Field) (z v : Plane) : Plane :=
  (F.X.dx z * v.1 + F.X.dy z * v.2, F.Y.dx z * v.1 + F.Y.dy z * v.2)

theorem field_rate (F : Field) {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt z v t) : HasDerivAt (fun s => F.eval (z s)) (jac F (z t) v) t :=
  (poly_rate F.X h).prodMk (poly_rate F.Y h)

private lemma wedge_rate {u v : ℝ → Plane} {z w : Plane} {t : ℝ}
    (hu : HasDerivAt u z t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => wedge (u s) (v s)) (wedge z (v t) + wedge (u t) w) t := by
  convert! ((first hu).mul (second hv)).sub ((second hu).mul (first hv)) using 1
  unfold wedge
  ring

theorem variation_rate (F : Field) {z ξ : ℝ → Plane} {Y : Plane} {t : ℝ}
    (hz : HasDerivAt z (F.eval (z t)) t) (hv : HasDerivAt ξ (jac F (z t) (ξ t) + Y) t) :
    HasDerivAt (fun s => wedge (F.eval (z s)) (ξ s))
      (F.trace (z t) * wedge (F.eval (z t)) (ξ t) + wedge (F.eval (z t)) Y) t := by
  convert! wedge_rate (field_rate F hz) hv using 1
  simp only [Field.trace,jac,wedge,Prod.fst_add,Prod.snd_add]
  ring

private lemma affine_product (F : Field) (a : Affine) {z : ℝ → Plane} {t : ℝ}
    (h : HasDerivAt z (F.eval (z t)) t) :
    HasDerivAt (fun s => a.eval (z s) * F.trace (z s))
      (wedge (F.eval (z t)) (direction F a (z t))) t := by
  simp_rw [← divergence_eval]
  convert! (a.rate h).mul ((divergence F).rate h) using 1
  simp only [direction,vx,vy,Affine.add,Affine.scale,Affine.eval,wedge]
  ring

/-- Data of the variational equation on a neutral periodic tour.
The terminal variation is the section motion plus a time correction
parallel to the field. -/
structure Tour (F : Field) (a : Affine) (K : Set Plane) (c : ℝ) where
  T : ℝ
  period_pos : 0 < T
  z : ℝ → Plane
  ξ : ℝ → Plane
  w : ℝ → ℝ
  sec : Plane
  dt : ℝ
  closed : z T = z 0
  bounds : ∀ t ∈ Icc 0 T, z t ∈ K
  solution : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t
  column : ∀ t ∈ Icc 0 T, HasDerivAt ξ (jac F (z t) (ξ t) + direction F a (z t)) t
  integrating : ∀ t ∈ Icc 0 T, HasDerivAt w (-F.trace (z t) * w t) t
  positive : ∀ t ∈ Icc 0 T, 0 < w t
  start : w 0 = 1
  neutral : w T = 1
  initial : ξ 0 = 0
  terminal : ξ T = c • sec + dt • F.eval (z 0)
  active : ∃ t ∈ Icc 0 T, F.trace (z t) ≠ 0

variable {F : Field} {a : Affine} {K : Set Plane} {c : ℝ}

def Tour.flux (h : Tour F a K c) (t : ℝ) := h.w t * a.eval (h.z t) * F.trace (h.z t)^2
def Tour.normal (h : Tour F a K c) := wedge (F.eval (h.z 0)) h.sec

private lemma Tour.continuous_flux (h : Tour F a K c) :
    ContinuousOn h.flux (Icc 0 h.T) := by
  intro t ht
  have da := (a.rate (h.solution t ht)).continuousAt
  have db := ((divergence F).rate (h.solution t ht)).continuousAt
  simp_rw [divergence_eval] at db
  exact (((h.integrating t ht).continuousAt.mul da).mul (db.pow 2)).continuousWithinAt

/-- The return variation identity after integration by parts. -/
theorem Tour.weighted_identity (h : Tour F a K c) : h.normal * c = ∫ t in 0..h.T, h.flux t := by
  let g := fun t => h.w t * (wedge (F.eval (h.z t)) (h.ξ t) - a.eval (h.z t) * F.trace (h.z t))
  have d (t : ℝ) (ht : t ∈ uIcc 0 h.T) : HasDerivAt g (h.flux t) t := by
    rw [uIcc_of_le h.period_pos.le] at ht
    have dv := variation_rate F (h.solution t ht) (h.column t ht)
    have dw := affine_product F a (h.solution t ht)
    convert! (h.integrating t ht).mul (dv.sub dw) using 1
    simp only [Tour.flux,Pi.sub_apply]
    ring
  have hi := h.continuous_flux
  rw [← uIcc_of_le h.period_pos.le] at hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hi.intervalIntegrable]
  simp [g,h.neutral,h.start,h.closed,h.initial,h.terminal,wedge,Tour.normal]
  ring

/-- The sign of the direction and the orientation of the section
together determine the sign of the return variation. -/
theorem Tour.sign (h : Tour F a K c) {s : ℝ} (ha : ∀ z ∈ K, 0 < s * a.eval z) :
    0 < s * h.normal * c := by
  have hf (t : ℝ) (ht : t ∈ Icc 0 h.T) : 0 < s * (h.w t * a.eval (h.z t)) := by
    rw [mul_left_comm]
    exact mul_pos (h.positive t ht) (ha _ (h.bounds _ ht))
  have hx : 0 < ∫ t in 0..h.T, s * h.flux t := by
    apply intervalIntegral.integral_pos h.period_pos (continuousOn_const.mul h.continuous_flux)
    · intro t ht
      rw [Pi.mul_apply,Tour.flux,← mul_assoc]
      exact mul_nonneg (hf _ (Ioc_subset_Icc_self ht)).le (sq_nonneg _)
    · obtain ⟨t,ht,hv⟩ := h.active
      refine ⟨t,ht,?_⟩
      rw [Pi.mul_apply,Tour.flux,← mul_assoc]
      exact mul_pos (hf _ ht) (sq_pos_of_ne_zero hv)
  rwa [intervalIntegral.integral_const_mul,← h.weighted_identity,← mul_assoc] at hx

@[simp] theorem Affine.const_eval (s : ℝ) (z : Plane) : (Affine.const s).eval z = s := by
  simp [Affine.eval,Affine.const]

/-- A single affine function can realize any prescribed pair of
strict signs on disjoint compact convex disks. -/
theorem separate {K H : Set Plane} (ck : Convex ℝ K) (ch : Convex ℝ H)
    (hk : IsCompact K) (hh : IsCompact H) (hd : Disjoint K H)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ a : Affine, (∀ z ∈ K, 0 < s * a.eval z) ∧ (∀ z ∈ H, 0 < t * a.eval z) := by
  rcases lt_or_gt_of_ne (mul_ne_zero ht hs) with hn | hp
  · obtain ⟨f,u,v,hf,hu,hg⟩ := geometric_hahn_banach_compact_closed ck hk ch hh.isClosed hd
    let a : Affine := ⟨-s * f (1,0), -s * f (0,1), s*u⟩
    have ha (z : Plane) : a.eval z = s * (u - f z) := by
      have he : z = z.1 • ((1,0) : Plane) + z.2 • ((0,1) : Plane) := by ext <;> simp
      have hz : f z = z.1 * f (1,0) + z.2 * f (0,1) := by
        conv_lhs => rw [he,map_add,map_smul,map_smul]
        rfl
      rw [hz]
      simp only [a,Affine.eval]
      ring
    refine ⟨a,?_,?_⟩
    · intro z hz
      rw [ha,←mul_assoc]
      exact mul_pos (mul_self_pos.mpr hs) (sub_pos.mpr (hf _ hz))
    · intro z hz
      rw [ha,←mul_assoc]
      exact mul_pos_of_neg_of_neg hn (sub_neg.mpr (hu.trans (hg _ hz)))
  · exact ⟨Affine.const s,fun _ _ => by simpa using mul_self_pos.mpr hs,
      fun _ _ => by simpa using hp⟩

private def sgn (σ : Bool) : ℝ := if σ then 1 else -1
private lemma sgn_ne (σ : Bool) : sgn σ ≠ 0 := by cases σ <;> simp [sgn]

/-- Local dynamics needed to pass from displacement germs to actual
hyperbolic cycles. Each assignment is injective on the disjoint
union of the chosen section neighborhoods. -/
def Data (F : Field) (mark : Plane) (K : Set Plane) (n : ℕ) : Prop :=
  ∃ (M : Fin n → Mark) (k : ℝ), k ≠ 0 ∧
    ∀ a : Affine, ∃ (D : Fin n → Family) (eq : ℝ → Plane),
      eq 0 = mark ∧ ContinuousAt eq 0 ∧
      (∀ i, AnalyticAt ℝ (D i) ((M i).x,0) ∧ slice (D i) 0 =ᶠ[𝓝 (M i).x] (M i).f ∧
        (deriv (M i).f (M i).x = 0 →
          ∃ h : Tour F a K (rate (D i) (M i).x), 0 < k * h.normal)) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ),
        Nonempty ({p : Fin n × ℝ // Simple (M p.1) (D p.1) e p.2} ↪
          (perturb F a e).hyperbolicNest (eq e))

variable {mark : Plane} {n : ℕ}

private lemma Data.direction_sign (hd : Data F mark K n) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ a : Affine, (∀ z ∈ K, 0 < s * a.eval z) →
      ∃ eq : ℝ → Plane, eq 0 = mark ∧ ContinuousAt eq 0 ∧
        ∀ᶠ e in 𝓝[>] (0 : ℝ), (n : ℕ∞) ≤ ((perturb F a e).hyperbolicNest (eq e)).encard := by
  obtain ⟨M,k,hk,hm⟩ := hd
  obtain ⟨σ,hσ⟩ := one_nest M
  refine ⟨sgn σ * k,mul_ne_zero (sgn_ne σ) hk,?_⟩
  intro a ha
  obtain ⟨D,eq,h₀,hc,hd,he⟩ := hm a
  have hv (i : Fin n) : Varies (M i) (D i) σ := by
    refine ⟨(hd i).1,(hd i).2.1,?_⟩
    intro hn
    obtain ⟨q,hq⟩ := (hd i).2.2 hn
    have hh : 0 < (sgn σ * rate (D i) (M i).x) * (k * q.normal) := by
      convert! q.sign ha using 1
      ring
    have hv := pos_of_mul_pos_left hh hq.le
    cases σ <;> simpa [sgn] using hv
  refine ⟨eq,h₀,hc,?_⟩
  filter_upwards [he,hσ D hv] with e he hr
  obtain ⟨u⟩ := hr.embeds he.some
  have hh := ENat.card_le_card_of_injective u.injective
  rw [ENat.card_eq_coe_fintype_card (α := Fin n), Fintype.card_fin] at hh
  exact hh

/-- Perturbing one nest needs only a constant direction. -/
theorem retain_one (hd : Data F mark K n) :
    ∃ (a : Affine) (eq : ℝ → Plane), eq 0 = mark ∧ ContinuousAt eq 0 ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), (n : ℕ∞) ≤ ((perturb F a e).hyperbolicNest (eq e)).encard := by
  obtain ⟨s,hs,h⟩ := hd.direction_sign
  exact ⟨Affine.const s,h _ (fun _ _ => by simpa using mul_self_pos.mpr hs)⟩

/-- A single field perturbation retains the selected count in both
nests, with distinct continued marks. -/
theorem retain_two {other : Plane} {m : ℕ} {H : Set Plane}
    (hm : mark ≠ other) (h₁ : Data F mark K n) (h₂ : Data F other H m)
    (ck : Convex ℝ K) (ch : Convex ℝ H) (hk : IsCompact K) (hh : IsCompact H)
    (hd : Disjoint K H) :
    ∃ (a : Affine) (eq er : ℝ → Plane), eq 0 = mark ∧ er 0 = other ∧
      ContinuousAt eq 0 ∧ ContinuousAt er 0 ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), eq e ≠ er e ∧
        (n : ℕ∞) ≤ ((perturb F a e).hyperbolicNest (eq e)).encard ∧
        (m : ℕ∞) ≤ ((perturb F a e).hyperbolicNest (er e)).encard := by
  obtain ⟨s,hs,hs'⟩ := h₁.direction_sign
  obtain ⟨t,ht,ht'⟩ := h₂.direction_sign
  obtain ⟨a,ha,hb⟩ := separate ck ch hk hh hd hs ht
  obtain ⟨eq,he,ce,hq⟩ := hs' a ha
  obtain ⟨er,hf,cf,hr⟩ := ht' a hb
  have hn := (ce.sub cf).eventually_ne (show eq 0 - er 0 ≠ 0 by rw [he,hf]; exact sub_ne_zero.mpr hm)
  refine ⟨a,eq,er,he,hf,ce,cf,?_⟩
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,hq,hr] with e hneq hq hr
  exact ⟨sub_ne_zero.mp hneq,hq,hr⟩

end
end FourCycles.Retention
