module

public import CensusStatements
import NativeCorrelation

public section

namespace Census

theorem inertCriterion : InertCriterion := by
  intro p inst hp a z ht hu hs hz hn
  rintro ⟨b, hb⟩
  apply TernaryMate.cyclic_no_mate hp a z ht hu hs _ _ ⟨b, (TernaryMate.native_iff a b).mpr hb⟩
  · convert hz using 2
    push_cast
    norm_num [residual, TernaryMate.eval, letter, TernaryMate.letter]
  · convert hn using 2
    push_cast
    norm_num [residual, TernaryMate.eval, letter, TernaryMate.letter]

end Census
