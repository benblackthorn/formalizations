module

public import Cyc22TwelveSingleSevenDecode
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! One ordered physical count from the labelled bijection. No decomposition of any external
  target is used. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem count_stamp : Fintype.card StampCode = 96 := by
  have hoff : Fintype.card Offset = 10 := by
    unfold Offset
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      show Fintype.card K = 11 from ZMod.card 11]
  unfold StampCode Moved
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, ordinary_size,
    Fintype.card_prod, hoff, Fintype.card_prod, Fintype.card_fin]

theorem count_address : Fintype.card Address = 116160 := by
  unfold Address
  rw [Fintype.card_prod, DoubleIndex.row_size, Fintype.card_prod, count_stamp,
    show Fintype.card K = 11 from ZMod.card 11]

theorem count (q : C22ProjectiveRoot) : (branch q 7 0).card = 116160 := by
  let f : Address → ↥(branch q 7 0) := fun a => ⟨decode a,decode_mem q a⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b hab
      exact decode_injective (congrArg Subtype.val hab)
    · intro p
      obtain ⟨a,ha⟩ := decode_onto p.property
      exact ⟨a,Subtype.ext ha⟩
  rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb]
  exact count_address

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
