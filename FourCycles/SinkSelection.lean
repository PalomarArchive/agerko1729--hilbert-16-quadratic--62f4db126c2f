module

public import FourCycles.SectionLimit
public import FourCycles.RayVariation
public import FourCycles.PhysicalRetention

@[expose] public section

/-! # Adverse contact at a negative-trace limiting maximum -/

namespace FourCycles
open Set Filter
open scoped Topology

theorem Extremal.sink_adverse {p : Params} (h : Extremal p) (ha : 0 < p.α) :
    p.admissible ∧ p.adverse := by
  obtain ⟨A⟩ := Confinement.outer_of_closure h.approx
  obtain ⟨S,a,h₀,hac,hd,_,hr⟩ := A.section_data ha
  have hy : 0 < (a 0).2 := by rw [h₀]; exact A.pos.1
  have hs : p.field.attractingFocus (a 0) := by rw [h₀]; exact A.sink ha
  have hm := Variation.ray_moments S.admissible a hac hy hs hd hr
  have ht := hm.splittingData S.admissible S.smooth S.left S.right S.multiple
  rcases Restoration.split ht with bad | restore
  · have h₀ := S.physical.self_of_nhds
    rw [Params.vary_zero] at h₀
    obtain ⟨t⟩ := h₀
    exact ⟨S.admissible,t.adverse bad⟩
  · obtain ⟨ab,⟨ha,hz⟩,⟨t⟩,hn⟩ := (restore.and_eventually
      (S.physical.and (h.no_restoration S.admissible Retention.normal_persistence))).exists
    exact (hn ha (t.four hz)).elim

end FourCycles
