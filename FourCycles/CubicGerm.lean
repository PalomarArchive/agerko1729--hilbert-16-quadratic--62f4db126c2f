module

public import FourCycles.CubicStar

@[expose] public section

/-!
# Bounded remainder calculations in elapsed time

These estimates concern a right neighborhood of zero. The fit
may change branches infinitely often at zero, so none of the
remainder functions need be differentiable or continuous there.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Filter Set
open scoped Topology

abbrev clock := 𝓝[>] (0:ℝ)
abbrev sq (t : ℝ) := t^2

theorem time : Tendsto (fun t : ℝ => t) clock (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
theorem time2 : Tendsto sq clock (𝓝 0) := by simpa using time.pow 2
theorem pos : ∀ᶠ t in clock, 0 < t := self_mem_nhdsWithin

def Bdd (f : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ t in clock, |f t| ≤ C

namespace Bdd

variable {f g : ℝ → ℝ} {a : ℝ}

theorem of_lim (h : Tendsto f clock (𝓝 a)) : Bdd f :=
  ⟨|a|+1,h.abs.eventually (eventually_le_nhds (lt_add_one _))⟩

theorem const (a : ℝ) : Bdd (fun _ => a) := of_lim tendsto_const_nhds

theorem agree (h : Bdd f) (he : g =ᶠ[clock] f) : Bdd g := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,(hc.and he).mono fun _ hx => hx.2.symm ▸ hx.1⟩

theorem bound (h : Bdd f) (he : ∀ᶠ t in clock, |g t| ≤ f t) : Bdd g := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,(he.and hc).mono fun _ hx => (hx.1.trans (le_abs_self _)).trans hx.2⟩

theorem neg (h : Bdd f) : Bdd (fun t => -f t) := by simpa only [Bdd,abs_neg]
theorem abs (h : Bdd f) : Bdd (fun t => |f t|) := by simpa only [Bdd,abs_abs]

theorem add (h : Bdd f) (k : Bdd g) : Bdd (fun t => f t+g t) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  exact ⟨c+d,(h.and k).mono fun t hx => (abs_add_le _ _).trans (add_le_add hx.1 hx.2)⟩

theorem sub (h : Bdd f) (k : Bdd g) : Bdd (fun t => f t-g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Bdd f) (k : Bdd g) : Bdd (fun t => f t*g t) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨c*d,?_⟩
  filter_upwards [h,k] with t ht kt
  rw [abs_mul]
  exact mul_le_mul ht kt (abs_nonneg _) ((abs_nonneg _).trans ht)

theorem pow (h : Bdd f) (n : ℕ) : Bdd (fun t => f t^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem div (h : Bdd f) (hg : Tendsto g clock (𝓝 a)) (ha : a ≠ 0) : Bdd (fun t => f t/g t) := by
  simpa only [div_eq_mul_inv] using h.mul (of_lim (hg.inv₀ ha))

theorem mul_zero (h : Bdd f) (hg : Tendsto g clock (𝓝 0)) :
    Tendsto (fun t => g t*f t) clock (𝓝 0) := by
  obtain ⟨c,h⟩ := h
  have he : Tendsto (fun t => |g t| * c) clock (𝓝 0) := by simpa using hg.abs.mul_const c
  apply squeeze_zero_norm' _ he
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

end Bdd

/-- Bounded paths differing by O(t²). -/
structure Close (f g : ℝ → ℝ) : Prop where
  left : Bdd f
  right : Bdd g
  gap : Bdd (fun t => (f t-g t)/sq t)

namespace Close

variable {f g u v : ℝ → ℝ} {c : ℝ}

theorem of_gap (hg : Bdd g) (hd : Bdd (fun t => (f t-g t)/sq t)) : Close f g := by
  refine ⟨(hg.add ((Bdd.of_lim time2).mul hd)).agree ?_,hg,hd⟩
  filter_upwards [pos] with t ht
  dsimp [sq]; field_simp; ring

theorem ref (hf : Bdd f) : Close f f := ⟨hf,hf,by simpa using Bdd.const 0⟩
theorem const (c : ℝ) : Close (fun _ => c) (fun _ => c) := ref (Bdd.const c)

theorem square : Close sq (fun _ => 0) := by
  apply of_gap (Bdd.const _)
  apply (Bdd.const 1).agree
  filter_upwards [pos] with t ht
  simp [sq,ht.ne']

theorem eq (h : Close f g) (hf : u =ᶠ[clock] f) (hg : v =ᶠ[clock] g) : Close u v := by
  refine ⟨h.left.agree hf,h.right.agree hg,h.gap.agree ?_⟩
  filter_upwards [hf,hg] with t hf hg
  rw [hf,hg]

theorem limit (h : Close f g) (hg : Tendsto g clock (𝓝 c)) : Tendsto f clock (𝓝 c) := by
  have he := hg.add (h.gap.mul_zero time2)
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [pos] with t ht
  dsimp [sq]; field_simp; ring

theorem lim (h : Close f (fun _ => c)) : Tendsto f clock (𝓝 c) := h.limit tendsto_const_nhds

theorem trans (h : Close f g) (k : Close g u) : Close f u := by
  refine ⟨h.left,k.right,(h.gap.add k.gap).agree ?_⟩
  exact .of_forall (by intro t; ring)

theorem add (h : Close f g) (k : Close u v) : Close (fun t => f t+u t) (fun t => g t+v t) := by
  refine ⟨h.left.add k.left,h.right.add k.right,(h.gap.add k.gap).agree ?_⟩
  exact .of_forall (by intro t; ring)

theorem sub (h : Close f g) (k : Close u v) : Close (fun t => f t-u t) (fun t => g t-v t) := by
  refine ⟨h.left.sub k.left,h.right.sub k.right,(h.gap.sub k.gap).agree ?_⟩
  exact .of_forall (by intro t; ring)

theorem mul (h : Close f g) (k : Close u v) : Close (fun t => f t*u t) (fun t => g t*v t) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,((h.gap.mul k.left).add (h.right.mul k.gap)).agree ?_⟩
  exact .of_forall (by intro t; ring)

theorem pow (h : Close f g) (n : ℕ) : Close (fun t => f t^n) (fun t => g t^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem div (h : Close f g) (k : Close u (fun _ => c)) (hc : c ≠ 0) :
    Close (fun t => f t/u t) (fun t => g t/c) := by
  have hu := k.lim
  have hv := h.right.div tendsto_const_nhds hc
  refine ⟨h.left.div hu hc,hv,((h.gap.sub (hv.mul k.gap)).div hu hc).agree ?_⟩
  filter_upwards [pos,hu.eventually (eventually_ne_nhds hc)] with t ht ht'
  dsimp [sq]; field_simp; ring

end Close
end FourCycles.Cubic.Short
