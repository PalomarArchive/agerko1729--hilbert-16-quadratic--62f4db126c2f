module

public import FourCycles.ResponseComponent

@[expose] public section

/-! # Strict order before a regular neutral match (Lemma 5.6) -/

namespace FourCycles.Response.Order.Curve
open Set Filter
open scoped Topology
noncomputable section

variable {r l k c : ℝ} (p q : Curve r)

theorem z_terminal (hr : 0 < r) : Tendsto p.z (𝓝[<] r) (𝓝 (p.z r)) :=
  (p.zcont r ⟨hr,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Ioc_self))

private theorem before {f : ℝ → ℝ} (h : Tendsto f (𝓝[<] r) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[<] r, deriv f t < 0) : ∀ᶠ t in 𝓝[<] r, 0 < f t := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hd
  have ha : StrictAntiOn f (Ioo u r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun x hx => (differentiableAt_of_deriv_ne_zero (hs hx).ne).continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    exact fun _ hx => hs hx
  filter_upwards [Ioo_mem_nhdsLT hu] with t ht
  obtain ⟨a,h₁,h₂⟩ := exists_between ht.2
  have hh : 0 ≤ f a := le_of_tendsto h (by
    filter_upwards [Ioo_mem_nhdsLT h₂] with x hx
    exact (ha ⟨ht.1.trans h₁,h₂⟩ ⟨(ht.1.trans h₁).trans hx.1,hx.2⟩ hx.1).le)
  exact hh.trans_lt (ha ht ⟨ht.1.trans h₁,h₂⟩ h₁)

private def g (z s : ℝ) := -(1+3*z^2)*s^2+z*s

theorem sigma_before (hr : 0 < r) (he : q.z r = p.z r) (hc : 0 < c)
    (hp : Tendsto p.σ (𝓝[<] r) (𝓝 k)) (hq : Tendsto q.σ (𝓝[<] r) (𝓝 k))
    (hg : ∀ᶠ t in 𝓝[<] r, p.input t+c ≤ q.input t) :
    ∀ᶠ t in 𝓝[<] r, p.σ t < q.σ t := by
  have hcont : Continuous (fun z : ℝ × ℝ => g z.1 z.2) := by unfold g; fun_prop
  have ht (u : Curve r) (hu : Tendsto u.σ (𝓝[<] r) (𝓝 k)) :
      Tendsto (fun t => g (u.z t) (u.σ t)) (𝓝[<] r) (𝓝 (g (u.z r) k)) :=
    by simpa only [Function.comp_def] using (hcont.tendsto (u.z r,k)).comp ((u.z_terminal hr).prodMk_nhds hu)
  have hh := (ht q hq).sub (ht p hp)
  rw [he,sub_self] at hh
  have hd : ∀ᶠ t in 𝓝[<] r, deriv (q.σ-p.σ) t < 0 := by
    filter_upwards [hh.eventually (eventually_lt_nhds (show 0 < c/4 by positivity)),
      hg,Ioo_mem_nhdsLT hr] with t hv hgi hm
    rw [((q.σd _ hm).sub (p.σd _ hm)).deriv]
    dsimp [g] at hv
    linarith only [hv,hgi]
  have hs := hq.sub hp
  rw [sub_self] at hs
  exact (before hs hd).mono fun t h => sub_pos.mp h

private def B (x y s : ℝ) := -(y+x)/2-2*s*(1-y^2-y*x-x^2)

theorem z_before (hr : 0 < r) (he : q.z r = p.z r) (hc : 0 < c)
    (hp : Tendsto p.σ (𝓝[<] r) (𝓝 k)) (hq : Tendsto q.σ (𝓝[<] r) (𝓝 k))
    (hg : ∀ᶠ t in 𝓝[<] r, p.input t+c ≤ q.input t) :
    ∀ᶠ t in 𝓝[<] r, p.z t < q.z t := by
  let C := 1-B (p.z r) (q.z r) k
  have hlim : Tendsto (fun t => B (p.z t) (q.z t) (p.σ t))
      (𝓝[<] r) (𝓝 (B (p.z r) (q.z r) k)) := by
    have hv : Continuous (fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2) := by unfold B; fun_prop
    exact (hv.tendsto (p.z r,q.z r,k)).comp ((p.z_terminal hr).prodMk_nhds ((q.z_terminal hr).prodMk_nhds hp))
  have hlarge := hlim.eventually (eventually_gt_nhds (show -C < B (p.z r) (q.z r) k by unfold C; linarith))
  obtain ⟨u,hu,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hlarge.and (p.sigma_before q hr he hc hp hq hg))
  obtain ⟨l,hl,hlr⟩ := exists_between (max_lt hu hr)
  have hl' := (le_max_right u 0).trans_lt hl
  let f := fun t => Real.exp (C*t)*(q.z t-p.z t)
  have hf : ContinuousOn f (Icc l r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((q.zcont.sub p.zcont).mono fun _ h => ⟨hl'.trans_le h.1,h.2⟩)
  have hv := Excursion.positive_before hf (by simp [f,he]) (by
    intro t ht hn
    have ht' : t ∈ Ioo 0 r := ⟨hl'.trans ht.1,ht.2⟩
    obtain ⟨hb,ha⟩ := hs ⟨((le_max_left u 0).trans_lt hl).trans ht.1,ht.2⟩
    have hpos := Real.exp_pos (C*t)
    have hq := q.zmem _ (Ioo_subset_Ioc_self ht')
    have hn' : q.z t-p.z t ≤ 0 := nonpos_of_mul_nonpos_right hn hpos
    have hd : HasDerivAt f (Real.exp (C*t)*((C+B (p.z t) (q.z t) (p.σ t))*(q.z t-p.z t)-
        2*q.z t*(1-q.z t^2)*(q.σ t-p.σ t))) t := by
      convert! (((hasDerivAt_id t).const_mul C).exp.mul ((q.zd _ ht').sub (p.zd _ ht'))) using 1
      dsimp [B]; ring
    rw [hd.deriv]
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ C+B (p.z t) (q.z t) (p.σ t) by linarith only [hb]) hn'
    have hi := hq.1
    have hu : 0 < 1-q.z t^2 := by nlinarith only [hq.2,hi]
    have hj := sub_pos.mpr ha
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr (hm.trans_lt (by positivity))))
  filter_upwards [Ioo_mem_nhdsLT hlr] with t ht
  exact sub_pos.mp (pos_of_mul_pos_right (hv t ht) (Real.exp_pos _).le)

end
end FourCycles.Response.Order.Curve
