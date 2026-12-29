module

public import Cyc22BandEight64NoHoleNativeChart

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Residue set translated by a fixed offset. -/
@[expose] def shifted (k : K) (S : Finset K) : Finset K :=
  S.image (fun y => k+y)

theorem shifted_mem (k : K) (S : Finset K) (x : K) : x ∈ shifted k S ↔ x-k ∈ S := by
  rw [shifted,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro h
    exact ⟨x-k,h,by rw [add_comm,sub_add_cancel]⟩

theorem shifted_injective (k : K) : Function.Injective (shifted k) := by
  intro S T he
  ext x
  have h := congrArg (fun D : Finset K => k+x ∈ D) he
  simpa [shifted_mem] using (Iff.of_eq h)

private theorem shift_inj (k : K) : Function.Injective (fun y : K => k+y) :=
  fun _ _ h => add_left_cancel h

theorem shifted_card (k : K) (S : Finset K) : (shifted k S).card = S.card :=
  Finset.card_image_of_injective _ (shift_inj k)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
