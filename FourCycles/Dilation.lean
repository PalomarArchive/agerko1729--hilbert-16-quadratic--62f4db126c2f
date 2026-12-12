module

public import FourCycles.Duration
public import FourCycles.WeakSwitch
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-!
# Duration under dilation of heights

This is the alternative condition in Lemma 3.2 and the concavity
argument of Lemma 4.10. A leg is parametrized by height.
Its clock is unchanged when heights and speeds are dilated together.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Excursion

theorem stretch_turn {a b h : ℝ} (hab : a < b) :
    stretch a ((h - a) / (b - a)) b = h := by
  rw [stretch, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  ring

/-- The force must scale with the speed for unit damping. -/
def scaledForce (a k : ℝ) (W : ℝ → ℝ) (x : ℝ) := W (stretch a k x) / k

variable {a b h k ε : ℝ} {W V : ℝ → ℝ}

/-- The force comparison in Lemma 4.10, allowing equality between
the undilated forces, even on a whole interval. -/
theorem concave_scaled_force (hk : 1 < k) (he : stretch a k b = h)
    (hc : ConcaveOn ℝ (Icc a h) W) (hp : 0 < W a)
    (hf : ∀ x ∈ Ioo a b, W x ≤ V x) :
    ∀ x ∈ Ioo a b, scaledForce a k W x < V x := by
  have hk' : 0 < k := by linarith
  intro x hx
  have hmon := stretch_mono (c := a) hk'
  have hz : stretch a k x ∈ Ioo a h := by
    simpa only [mem_Ioo, stretch_self, he] using And.intro (hmon hx.1) (hmon hx.2)
  have hl : 0 < 1 - 1 / k := sub_pos.mpr ((div_lt_one hk').mpr hk)
  have hh := hc.2 (show a ∈ Icc a h from ⟨le_rfl, (hz.1.trans hz.2).le⟩)
    (show stretch a k x ∈ Icc a h from ⟨hz.1.le, hz.2.le⟩)
    hl.le (show 0 ≤ 1 / k by positivity) (by ring)
  have hi : (1 - 1 / k) * a + 1 / k * stretch a k x = x := by
    unfold stretch
    field_simp
    ring
  simp only [smul_eq_mul, hi] at hh
  unfold scaledForce
  calc
    _ = (1 / k) * W (stretch a k x) := by ring
    _ < _ := lt_of_lt_of_le (lt_add_of_pos_left _ (mul_pos hl hp)) (hh.trans (hf x hx))

namespace Flight

/-- The alternative condition of Lemma 3.2 with the specified stretch
from the switch, for two ordinary turns. -/
theorem WeakSwitch.dilation {v : Flight W} {w : Flight V} (s : WeakSwitch v w)
    (hm : v.Match w)
    (hf : ∀ x ∈ Ioo s.c w.h, scaledForce s.c ((v.h - s.c) / (w.h - s.c)) W x < V x) :
    w.duration < v.duration := by
  have hk : 0 < (v.h - s.c) / (w.h - s.c) := div_pos (sub_pos.mpr s.left) (sub_pos.mpr s.right)
  have he := stretch_turn (h := v.h) s.right
  have hp := (v.p.restrict s.pos.le le_rfl).dilated_longer (w.p.restrict s.pos.le le_rfl)
    s.right hk he le_rfl v.p_rest hf
  have hn := (v.n.restrict s.pos.le le_rfl).dilated_longer (w.n.restrict s.pos.le le_rfl)
    s.right hk he (by norm_num) v.n_rest hf
  dsimp only [Leg.restrict] at hp hn
  obtain ⟨h₁, h₂⟩ := s.initial_times hm
  unfold Flight.duration
  linarith only [hp, hn, h₁, h₂]

/-- Lemma 4.10. Write `v` for flight 2 and `w` for flight 1.
Positivity of W on the final segment is needed only at the switch. -/
theorem WeakSwitch.concave_dilation {v : Flight W} {w : Flight V} (s : WeakSwitch v w)
    (hm : v.Match w) (hc : ConcaveOn ℝ (Icc s.c v.h) W) (hp : 0 < W s.c) :
    w.duration < v.duration := by
  have hv := s.higher hm
  have hk : 1 < (v.h - s.c) / (w.h - s.c) :=
    (lt_div_iff₀ (sub_pos.mpr s.right)).mpr (by linarith only [hv])
  exact s.dilation hm (concave_scaled_force hk (stretch_turn s.right) hc hp
    (by simpa only [min_eq_right hv.le] using s.after))

end Flight
end FourCycles.Excursion
