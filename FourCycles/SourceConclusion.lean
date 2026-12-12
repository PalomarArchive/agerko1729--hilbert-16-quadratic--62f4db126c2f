module

public import FourCycles.SourceSink
public import FourCycles.SourceLarge
public import FourCycles.LargeNegative

@[expose] public section

/-!
# Chart conclusions for the strong source cases

At low indices the only alternative to the two-cycle bound
is a strict four-cycle sink. At high indices the only additional
case needed is the below-root node test.
-/
namespace FourCycles

theorem negative_source (h : LargeSinkTest) (p : Params) (hr : p.reduced) (ht : 0 < p.θ)
    (hq : p.q < 0) (ha : p.α < 0) : ¬p.field.upperFour := by
  intro hf
  have hi := Params.low_negative (Params.reduced_range hr) hr.2.1 hq ht
  obtain ⟨q,he,hv,hα,h₄⟩ := hi.to_sink ha hf
  have hneg : Saddle.NegativeSink q := ⟨hv.reg,by linarith [hv.lo],he.trans_lt hq,hα.1,hv.θ.le⟩
  exact negative_sink_of_large h hneg h₄

theorem indefinite_source (h : Definite.Below) (hs : ¬∃ p : Params, p.admissible ∧ p.four)
    (p : Params) (hp : p.indefinite) (_ht : p.θ < p.β) (ha : p.α < 0) : ¬p.field.upperFour := by
  rcases le_or_gt (1/3) p.q with hq|hq
  · exact Params.high_source_no_four h hp ha hq
  intro hf
  obtain ⟨q,he,hv,hα,h₄⟩ := (Params.low_positive hp hq).to_sink ha hf
  exact hs ⟨q,⟨hv.reg.1,⟨he.symm ▸ hp.2.2.1,hv.hi,hv.C.ne',hv.θ⟩,hα⟩,h₄⟩

end FourCycles
