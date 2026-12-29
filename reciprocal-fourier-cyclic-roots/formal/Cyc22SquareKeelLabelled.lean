module

public import Cyc22SquareKeelEntry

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

theorem leading_eq {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    leading q = Cover.directed high (losses q 9) := by
  ext p
  constructor
  · intro h
    obtain ⟨pos,he⟩ := Finset.mem_filter.mp h
    obtain ⟨_,b,t,_,_⟩ := (positive_nine q p).mp pos
    obtain ⟨x,y,_⟩ := figures p.2
    exact Finset.mem_filter.mpr ⟨to_raw pos,he,by omega,by omega⟩
  · intro h
    obtain ⟨r,f⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b,_,k⟩ := (raw_filter q p).mp r
    obtain ⟨d,z,_⟩ := strict_keys hq h
    have e : high p.1=8 := f.1
    have w := (figures p.1).1
    exact Finset.mem_filter.mpr
      ⟨(positive_nine q p).mpr ⟨a,b,by omega,by omega,k⟩,e⟩

theorem leading_card {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (leading q).card = 121000 := by
  rw [leading_eq hq]
  exact (Cover.Moment.profile_counts hq statistics (receiver q)).1

end Keel

end Regular

end Grading

end Cyc22.Rect
