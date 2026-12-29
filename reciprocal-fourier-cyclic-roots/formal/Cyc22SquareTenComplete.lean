module

public import Cyc22SquareTenClassify
public import Cyc22SquareTenReturn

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

namespace Decade

variable {q : ℂ} {p : Cell}

theorem physical_plate (hq : IsPrimitiveRoot q 22) :
    plate q = population false ∪ population true := by
  ext p
  rw [Finset.mem_union]
  constructor
  · intro hit
    rcases cut hq hit with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact .inl (Residue.from_pair hq hit a b c)
    · exact .inr (Residue.from_triple hq hit a b c)
  · rintro (i|i)
    · exact (Finset.mem_filter.mp (displayed hq false i)).1
    · exact (Finset.mem_filter.mp (displayed hq true i)).1

theorem directed_exact (hq : IsPrimitiveRoot q 22) : (plate q).card=7260 := by
  rw [physical_plate hq, Finset.card_union_of_disjoint (separate hq),
    pop_card false,pop_card true]; decide

theorem width_ten (hq : IsPrimitiveRoot q 22) :
    Wt q 10 = ((losses q 10).card : ℤ) + 14520 := by
  rw [distinct_roles hq,directed_exact hq]; norm_num

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
