module

public import Cyc22SquareKeelLabelled
public import Cyc22SquareNineUnitCap

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem price {q : ℂ} (hq : IsPrimitiveRoot q 22) {p : Cell}
    (h : p ∈ positive q 9) :
    (block q p.1 p.2).rank=8 ∧ Orbit.signed q p=1 := by
  have u := Singleton.nine_simple hq p (to_raw h)
  rw [← Orbit.block_subFourier] at u
  obtain ⟨d,t⟩ := Finset.mem_filter.mp h
  have r : (block q p.1 p.2).rank=8 := by omega
  refine ⟨r,?_⟩
  rw [at_square q d,r]; norm_num

end Keel

end Regular

end Grading

end Cyc22.Rect
