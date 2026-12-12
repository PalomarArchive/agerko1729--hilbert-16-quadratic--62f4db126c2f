module

public import FourCycles.AffineTravel

@[expose] public section

/-!
# Opening nonpositive points along an interior slide

At a horizontal or descending zero the energy response controls
the section rate. While the section force points toward the turn,
even a rising zero moves down. This covers the left boundary of
a family of shots through the focus.
-/

namespace FourCycles.Slide
open Set Filter Response Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section

variable {c : Perko.Chart} {s : Side c} {a x u γ μ K d : ℝ} {w : Clock}

structure TestLine (s : Side c) (μ a : ℝ) : Prop where
  active : Active s a
  start : 0 ≤ s.a 0
  force : s.a 0=0 → 0 < s.b 0
  data : ∃ (f : active.datum.v.Folding) (K d : ℝ),
    let q := (active.sample f rfl).wave
    Interior q.toWave μ K d ∧ excess q μ ∧ regularEnd q μ

theorem AffineClock.drift (h : AffineClock w μ) (v : TestLine s μ a)
    (hz : gap (graph s).path w a=0)
    (hd : deriv (gap (graph s).path w) a ≤ 0 ∨ 0 ≤ s.b 0) :
    deriv (fun u => travel s w u a) 0 < 0 := by
  obtain ⟨f,K,d,hi,he,hs⟩ := v.data
  let q := v.active.sample f rfl
  have hZ := sub_eq_zero.mp hz
  apply travel_neg v.active h
  rcases hd with hd | hd
  · apply v.active.inward f v.start v.force
    intro _
    have hk := h.unit _ v.active.pos_time
    have hv := q.motion.self_of_nhds
    rw [neutral hv hk hz] at hd
    have hu : w.u ((graph s).path.t a) ≤ (graph s).path.u a := sub_nonpos.mp
      (nonpos_of_mul_nonpos_right hd (div_pos (mul_pos hv.pos hk.advance) hk.pos))
    exact h.faster q le_rfl hi hs hZ hu
  dsimp only
  have ha := h.slower v.active.pos_time
  change A _ _ / _ < (1-w.z ((graph s).path.t a)^2)/2 at ha
  have hpos : 0 < (graph s).path.z a := q.readings.1.symm ▸
    (q.wave.zmem _ ⟨v.active.pos_time,le_rfl⟩).1
  let p := v.active.shots.some
  have hh : 0 < speed ((graph s).E a)+speed ((graph s).N a) := by
    rw [(p.speeds v.active.toReturning v.active.unit).1,(p.speeds v.active.toReturning v.active.unit).2]
    exact add_pos (p.signs v.active.toReturning v.active.unit).1
      (neg_pos.mpr (p.signs v.active.toReturning v.active.unit).2)
  rcases v.start.eq_or_lt with heq | hp
  · rw [←heq,zero_mul,zero_mul,zero_add]
    exact div_pos (mul_pos (mul_pos two_pos hpos) (v.force heq.symm)) hh
  apply lt_of_lt_of_le _ (le_add_of_nonneg_right (by positivity))
  exact mul_lt_mul_of_pos_left (ha.trans_eq (by rw [hZ])) hp

theorem AffineClock.bends (h : AffineClock w μ) (v : TestLine s μ a)
    (hz : gap (graph s).path w a=0) (hd : deriv (gap (graph s).path w) a=0) :
    0 < deriv (deriv (gap (graph s).path w)) a := by
  obtain ⟨f,K,d,hi,he,hs⟩ := v.data
  let q := v.active.sample f rfl
  apply strict_of_compare q.motion ((eventually_gt_nhds v.active.pos_time).mono (fun t ht => h.unit t ht))
    (h.matched q le_rfl hi he hs) hz hd

variable {l r b : ℝ}

theorem AffineClock.slide (h : AffineClock w μ) (hab : a ≤ b)
    (hm : ∀ u ∈ Icc a b, ∀ x ∈ Icc l r, Active (move s u) (x-u))
    (hv : ∀ u ∈ Ico a b, ∀ x ∈ Icc l r, TestLine (move s u) μ (x-u))
    (hend : ∀ x ∈ Icc l r, TestLine (move s b) μ (x-b) ∨
      (travel s w b x=0 → 0 < deriv (travel s w b) x))
    (hl : ∀ u ∈ Ico a b, travel s w u l=0 → deriv (travel s w u) l ≤ 0 ∨ 0 ≤ (move s u).b 0)
    (hp : Strip.gap (travel s w) l r a) : Strip.gap (travel s w) l r b := by
  have hs : Strip.Regular (travel s w) a b l r := by
    have hj (u : ℝ) (hu : u ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc l r) := h.smooth (hm u hu x hx)
    refine ⟨fun u hu x hx => (hj u hu x hx).continuousAt,
      fun u hu x hx _ => (vertical_smooth (hj u hu x hx)).continuousAt,?_⟩
    intro u hu x hx he hd
    refine ⟨(vertical_smooth (vertical_smooth (hj u hu x hx))).continuousAt,?_⟩
    have ht : TestLine (move s u) μ (x-u) := by
      rcases hu.2.lt_or_eq with hh | rfl
      · exact hv _ ⟨hu.1,hh⟩ _ hx
      exact (hend _ hx).resolve_right (fun hf => (hf he).ne' hd)
    rw [travel_second]
    rw [travel_first] at hd
    exact h.bends ht he hd
  apply hs.persist (hs.opens ?_) hab hp
  intro u hu x hx he
  by_cases hd : 0 < deriv (travel s w u) x ∧ l < x
  · exact .inl hd
  right; right
  rw [travel_col]
  apply h.drift (hv u hu x hx) he
  rw [←travel_first]
  rcases hx.1.eq_or_lt with rfl | hx'
  · exact hl u hu he
  exact .inl (le_of_not_gt (fun h => hd ⟨h,hx'⟩))

theorem advance_gap {F : Strip.Profile} (hu : u < b)
    (h : ∀ x ∈ Icc l r, ContinuousAt (fun t => F t x) u)
    (hd : ∀ x ∈ Icc l r, F u x=0 → deriv (fun t => F t x) u < 0)
    (hg : Strip.gap F l r u) : ∃ y ∈ Ioo u b, Strip.gap F l r y := by
  obtain ⟨x,y,z,hx,hxy,hyz,hz,h₁,h₂,h₃⟩ := hg
  have hy : y ∈ Icc l r := ⟨hx.trans hxy.le,hyz.le.trans hz⟩
  have hv {t : ℝ} (ht : t ∈ Icc l r) (he : F u t ≤ 0) : ∀ᶠ v in 𝓝[>] u, F v t ≤ 0 := by
    rcases he.lt_or_eq with hn|hn
    · exact (((h _ ht).eventually_lt continuousAt_const hn).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => h.le
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg (hd t ht hn) hn).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs'
    rw [sign_neg (sub_neg.mpr hs')] at hs
    exact (sign_eq_neg_one_iff.mp hs).le
  have hf : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u b ∧ Strip.gap F l r t := by
    filter_upwards [Ioo_mem_nhdsGT hu,hv ⟨hx,hxy.le.trans hy.2⟩ h₁,
      (continuousAt_const.eventually_lt (h _ hy) h₂).filter_mono nhdsWithin_le_nhds,
      hv ⟨hy.1.trans hyz.le,hz⟩ h₃] with t ht h₁' h₂' h₃'
    exact ⟨ht,x,y,z,hx,hxy,hyz,hz,h₁',h₂',h₃'⟩
  exact hf.exists

theorem no_rising_gap {F : Strip.Profile}
    (h : ∀ x ∈ Icc l r, DifferentiableAt ℝ (F u) x)
    (hd : ∀ x ∈ Icc l r, F u x=0 → 0 < deriv (F u) x) : ¬ Strip.gap F l r u := by
  rintro ⟨x,y,z,hx,hxy,hyz,hz,_,h₁,h₂⟩
  have hu := Icc_subset_Icc (hx.trans hxy.le) hz
  exact h₂.not_gt (Excursion.upcross hyz (fun t ht => h _ (hu ht)) (fun t ht => hd _ (hu ht)) h₁.le)

end
end FourCycles.Slide
