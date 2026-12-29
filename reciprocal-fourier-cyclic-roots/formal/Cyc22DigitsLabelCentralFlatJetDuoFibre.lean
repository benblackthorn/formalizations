module

public import Cyc22DigitsLabelCentralFlatJetDuoLevel
import Mathlib.Tactic.IntervalCases

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming rootProduct → rootOf

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Only the positive four-set is normalized. The negative
labels are recovered from a level set, not enumerated. -/
theorem quartet_exists {P : Keys} (hp : P.card = 4) :
    ∃ i : Fin 9, ∃ r a : F, a ≠ 0 ∧ (plainSeed i).card = 4 ∧
      changeKeys r a (plainSeed i) = P := by
  have hc : P ∈ plainBank ∪ paletteBank := by rw [exact_cover,space_mem]; exact .inl hp
  rcases Finset.mem_union.mp hc with he|he
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r,a,ha,h⟩ := class_mem.mp hi
    refine ⟨i,r,a,slope_unit ha,?_,h⟩
    rw [← h,changeKeys,Finset.card_image_of_injective _ (change_inj r (slope_unit ha))] at hp
    exact hp
  obtain ⟨⟨k,d⟩,_,e⟩ := Finset.mem_image.mp he
  change palette k d = P at e
  rw [← e,palette_size] at hp
  omega

/-- Fibre of the root polynomial outside the chosen key set. -/
abbrev quarticLevel (P : Keys) (z : F) : Keys :=
  (Pᶜ).filter (fun x => rootOf P x = z)

theorem quartic_mem {P : Keys} {z x : F} :
    x ∈ quarticLevel P z ↔ x ∉ P ∧ rootOf P x = z := by
  rw [quarticLevel,Finset.mem_filter,Finset.mem_compl]

theorem four_seeds (i : Fin 9) : (plainSeed i).card = 4 →
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-- One scalar level parameter per quartic. The only large
fibre consists of 0 and the two original radius-four sites. -/
theorem large_fibre (i : Fin 9) (hi : (plainSeed i).card = 4) (z : F) :
    3 ≤ (quarticLevel (plainSeed i) z).card →
      i = 0 ∧ z = 4 ∧ quarticLevel (plainSeed i) z = {0,4,7} := by
  have hl := ZMod.val_lt z
  rw [← ZMod.natCast_zmod_val z]
  generalize z.val = n at hl ⊢
  rcases four_seeds i hi with rfl|rfl|rfl|rfl <;> interval_cases n <;> decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
