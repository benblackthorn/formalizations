module

public import Cyc22LengthTerms
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

theorem original_sum (q : ℂ) :
    (∑ p : Finset G × Finset G, (-1 : ℤ)^(p.1.card + p.2.card) *
      (22 - (p.1.card:ℤ) - ((subFourier q p.2 (p.1ᶜ)).rank:ℤ))) =
      labelledEuler q := by
  have sets : (Finset.univ : Finset (Finset G)) = (Finset.univ : Finset G).powerset := by
    ext I
    simp
  rw [Fintype.sum_prod_type]
  simp only [sets,labelledEuler]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
