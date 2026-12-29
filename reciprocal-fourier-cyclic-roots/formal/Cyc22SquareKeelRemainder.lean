module

public import Cyc22SquareKeelSeparate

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

theorem original_nine_count {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (positive q 9).card = 121000 + ((tier q 7 6).card +
      ((tier q 7 5).card + (tier q 6 5).card)) := by
  rw [by_direction q,Finset.card_union_of_disjoint (distinct_first q),
    Finset.card_union_of_disjoint (distinct_second q),
    Finset.card_union_of_disjoint (distinct_end q),leading_card hq]

theorem original_nine_weight {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    Wt q 9 = 242000 + 2 * (((tier q 7 6).card:ℤ) +
      ((tier q 7 5).card:ℤ) + ((tier q 6 5).card:ℤ)) := by
  have tally : amount q 9 = ((positive q 9).card : ℤ) := by
    calc
      _ = ∑ p ∈ positive q 9, Orbit.signed q p := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _)
          (fun _ h n => no_loss q h n)
      _ = ∑ _p ∈ positive q 9, (1 : ℤ) :=
        Finset.sum_congr rfl fun _ h => (price hq h).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [both_orders q hq, tally, original_nine_count hq]
  push_cast
  ring

end Keel

end Regular

end Grading

end Cyc22.Rect
