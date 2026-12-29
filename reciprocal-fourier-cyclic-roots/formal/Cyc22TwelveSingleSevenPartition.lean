module

public import Cyc22TwelveSingleSevenField

/-! The two disjoint physical sign blocks cover exactly the punctured field, not an arbitrarily
  recoloured copy. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem punctured (r : RowFrame U) (c : Hole V) :
    Disjoint (block r c 0) (block r c 1) ∧
    block r c 0 ∪ block r c 1 = Finset.univ.erase (0 : K) := by
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    exact Finset.disjoint_left.mp c.apart ((mem_block r c 0 v).mp hv)
      ((mem_block r c 1 v).mp hw)
  · ext v
    rw [Finset.mem_union, mem_block, mem_block, ← Finset.mem_union, c.seen]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro hv rfl
      exact hv (by rw [mul_zero,add_zero])
    · intro hv he
      exact mul_ne_zero (inv_ne_zero r.unit) hv (add_left_cancel (he.trans (add_zero _).symm))

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
