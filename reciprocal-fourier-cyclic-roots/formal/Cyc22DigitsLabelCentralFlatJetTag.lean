module

public import Cyc22DigitsLabelCentralFlatJetBlockMove
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Only applied to colors after subtracting their actual mean. -/
@[expose] def keyTag (N : Keys) : Fin 9 :=
  if N.card = 4 then
    if powerKey N 3 = 0 then if (powerKey N 2)^5 = 1 then 1 else 0
    else if (powerKey N 2)^5 = 1 then 2 else 3
  else
    if powerKey N 3 = 0 then if (powerKey N 2)^5 = 1 then 5 else 4
    else if 0 ∈ N then 6 else if (powerKey N 2)^5 = 1 then 7 else 8

theorem tag_seed (i : Fin 9) : keyTag (plainSeed i) = i := by
  fin_cases i <;> decide

theorem size_seed (i : Fin 9) : (plainSeed i).card = 4 ∨ (plainSeed i).card = 5 := by
  fin_cases i <;> decide

theorem mean_seed (i : Fin 9) : (∑ x ∈ plainSeed i, x) = 0 := by
  fin_cases i <;> decide

theorem pivot_seed (i : Fin 9) : powerKey (plainSeed i) 2 ≠ 0 := by
  fin_cases i <;> decide

/-- Allowed slopes selected by the cubic power sum of the plain seed. -/
@[expose] def slopes (i : Fin 9) : Keys :=
  if powerKey (plainSeed i) 3 = 0 then colour true else Finset.univ.erase 0

theorem slope_unit {i : Fin 9} {a : F} (ha : a ∈ slopes i) : a ≠ 0 := by
  unfold slopes at ha
  split at ha
  · exact colour_ne ha
  · exact (Finset.mem_erase.mp ha).1

theorem scale_power (N : Keys) (r : ℕ) {a : F} (ha : a ≠ 0) :
    powerKey (changeKeys 0 a N) r = a^r * powerKey N r := by
  rw [powerKey,unsignedPower,unsignedPower,changeKeys,
      Finset.sum_image (change_inj 0 ha).injOn,Finset.mul_sum]
  simp only [changeKey,zero_add,mul_pow]

theorem tag_scale (N : Keys) {a : F} (ha : a ≠ 0) :
    keyTag (changeKeys 0 a N) = keyTag N := by
  have hh : (changeKeys 0 a N).card = N.card :=
    Finset.card_image_of_injective _ (change_inj 0 ha)
  have hz : (0 : F) ∈ changeKeys 0 a N ↔ (0 : F) ∈ N := by
    simpa only [changeKey,mul_zero,zero_add] using
      (change_mem 0 ha (x := 0) (N := N))
  have hf : (a^2)^5 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one ha
  have he : (powerKey (changeKeys 0 a N) 2)^5 = (powerKey N 2)^5 := by
    rw [scale_power N 2 ha,mul_pow,hf,one_mul]
  have ht : powerKey (changeKeys 0 a N) 3 = 0 ↔ powerKey N 3 = 0 := by
    rw [scale_power N 3 ha,mul_eq_zero,or_iff_right (pow_ne_zero 3 ha)]
  simp only [keyTag,hh,hz,he,ht]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
