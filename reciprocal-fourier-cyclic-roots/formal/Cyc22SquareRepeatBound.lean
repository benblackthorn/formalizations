module

public import Cyc22SquareLongBound

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

/-- Two different contained submatrices: (b,r) and (a,v).
Either can yield the sharper bound, with no rank assumption on p. -/
theorem contained_ranks {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {m : ℕ} {p : Cell} (h : p∈admitted m m) :
    high p.2 + low p.1 ≤ (block q p.1 p.2).rank ∧
    high p.1 + shared p.2 ≤ (block q p.1 p.2).rank := by
  obtain ⟨sel,w⟩ := (selected_original m p).mp h
  obtain ⟨_,_,less,repeatLt,equal⟩ := selected_sizes sel
  obtain ⟨l,X,Y,lo,_,_,x,y,_⟩ := original_bits p.1
  obtain ⟨f,M,N,hi,_,_,u,v,z⟩ := original_bits p.2
  have a := (figures p.1).1
  have b := (figures p.2).1
  have c := Finset.card_union_add_card_inter M N
  constructor
  · rw [←y]
    exact matched_submatrix hq lo (by omega) (by omega)
  · rw [←x,←z]
    exact minority_submatrix hq lo hi (by omega) (by omega)

end Singleton

end Regular

end Grading

end Cyc22.Rect
