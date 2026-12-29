module

public import Order25GapPairLiteralStatement
import Order25GapPairRigidResult

public section

/- The off-Fourier maximum, the matrices attaining it and their ordinary and extended class
counts. -/
namespace LegendrePairs.Order25.FifthCensus.GapSolution

open GapPair.Projected

theorem offFourierGap : GapData.offFourierGap := by
  obtain ⟨best,hw,hm,s,r,r',q,q',spec,att,ordinaryN,extendedN⟩ := Counts.gap_and_counts
  rw [positive_values] at best
  refine ⟨best,(positive_admissible _).mp hw,(positive_admissible _).mp hm,
    s,r,r',q,q',?_,?_,ordinaryN,extendedN⟩
  · intro w
    have e := spec w
    rw [positive_angle witness w,positive_angle mate w] at e
    exact e
  · intro A h
    exact att A ((positive_admissible A).mpr h)

end LegendrePairs.Order25.FifthCensus.GapSolution
