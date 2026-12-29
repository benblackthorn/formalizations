module

public import Cyc22BandEightOneRepeatB3Restored

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Polynomial
open ZeroRepeat (omittedCols inverseEvaluationRoot)
open RF.CyclicRootRoles.At22.OneRepeatCircular (constantBuckets)
open scoped Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

/-- Exactly the four ordered omitted-row seed lists in the retained
central reflection table. No B3 repeat is included. -/
@[expose] def oneRepeatCentralZVec : Fin 4 → Fin 5 → K :=
  ![![0,1,2,9,10],![0,1,3,8,10],![0,1,4,7,10],![0,1,5,6,10]]

/-- Exactly the six ordered omitted-column seed lists at central repeat h=0. -/
@[expose] def oneRepeatCentralHVec : Fin 6 → Fin 4 → K :=
  ![![2,3,8,9],![2,4,7,9],![2,5,6,9],![3,4,7,8],![3,5,6,8],![4,5,6,7]]

/-- Row omission set listed by a central chart. -/
@[expose] def oneRepeatCentralZ (i : Fin 4) : Finset K :=
  Finset.univ.image (oneRepeatCentralZVec i)

/-- Complementary column set listed by a central chart. -/
@[expose] def oneRepeatCentralH (j : Fin 6) : Finset K :=
  Finset.univ.image (oneRepeatCentralHVec j)

/-- Central short column set at zero and the unit endpoints. -/
@[expose] def oneRepeatCentralN : Finset K := {0,-1,1}

/-- Central long column set containing zero and the unused residues. -/
@[expose] def oneRepeatCentralC (j : Fin 6) : Finset K :=
  insert 0 ((oneRepeatCentralH j ∪ oneRepeatCentralN)ᶜ)

/-- The central seed families use precisely the old normalized labels.
This is a finite equality of displayed records, not a positivity test. -/
theorem oneRepeatCentral_literal_chart_read :
    (Finset.univ : Finset (Fin 4 × Fin 6)).image
      (fun ij => (⟨oneRepeatCentralZ ij.1,0,oneRepeatCentralH ij.2⟩ :
        OneRepeatNormalizedChart)) =
      normalizedOneRepeatAccepted.filter OneRepeatNormalizedChart.commonReflection := by
  decide

private def centralOrderedImage {n : ℕ} (v : Fin n → K)
    (hv : Function.Injective v) : Fin n ≃ ↥((Finset.univ : Finset (Fin n)).image v) := by
  let f : Fin n → ↥((Finset.univ : Finset (Fin n)).image v) :=
    fun i => ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j eq
    exact hv (congrArg Subtype.val eq)
  · intro x
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext e⟩

/-- Ordered enumeration of the central row omissions. -/
def centralZOrder (i : Fin 4) : Fin 5 ≃ ↥(oneRepeatCentralZ i) :=
  centralOrderedImage (oneRepeatCentralZVec i) (by
    intro a b h
    exact (by decide : ∀ (i : Fin 4) (a b : Fin 5),
      oneRepeatCentralZVec i a=oneRepeatCentralZVec i b → a=b) i a b h)

/-- Ordered enumeration of the central column complement. -/
def centralHOrder (j : Fin 6) : Fin 4 ≃ ↥(oneRepeatCentralH j) :=
  centralOrderedImage (oneRepeatCentralHVec j) (by
    intro a b h
    exact (by decide : ∀ (j : Fin 6) (a b : Fin 4),
      oneRepeatCentralHVec j a=oneRepeatCentralHVec j b → a=b) j a b h)

/-- Exact root-independent integer circular certificates, reused on the
same literal lists. No use of a modular zero or search completeness. -/
theorem oneRepeatCentral_buckets (i : Fin 4) (j : Fin 6) :
    constantBuckets (shortlistTerms (oneRepeatCentralZVec i) 0 (oneRepeatCentralHVec j)) := by
  fin_cases i <;> fin_cases j
  · exact normalized_row_1
  · exact normalized_row_2
  · exact normalized_row_3
  · exact normalized_row_4
  · exact normalized_row_5
  · exact normalized_row_6
  · exact normalized_row_7
  · exact normalized_row_8
  · exact normalized_row_9
  · exact normalized_row_10
  · exact normalized_row_11
  · exact normalized_row_12
  · exact normalized_row_13
  · exact normalized_row_14
  · exact normalized_row_15
  · exact normalized_row_16
  · exact normalized_row_17
  · exact normalized_row_18
  · exact normalized_row_21
  · exact normalized_row_22
  · exact normalized_row_23
  · exact normalized_row_24
  · exact normalized_row_25
  · exact normalized_row_26

theorem oneRepeatCentral_at_primitive_root
    (q : C22ProjectiveRoot) (i : Fin 4) (j : Fin 6) :
    aeval (inverseEvaluationRoot q)
      (integralBordered oneRepeatCentralN 0 (-1) 1 (centralZOrder i) (centralHOrder j)).det=0 := by
  apply (circularBorder_det_zero_iff q 0 (-1) 1 (by decide)
    (show oneRepeatCentralN.erase 0={-1,1} by decide) (centralZOrder i) (centralHOrder j)).mpr
  change constantBuckets (shortlistTerms (oneRepeatCentralZVec i) 0 (oneRepeatCentralHVec j))
  exact oneRepeatCentral_buckets i j

/-- Original physical positive in each order for every restored central
signed seed. Both Fits and the original same-q rank drop are supplied by
the generic physical receiver, not inferred from shortlist membership. -/
theorem oneRepeatCentral_restored_positive
    (q : C22ProjectiveRoot) (i : Fin 4) (j : Fin 6) (α β : Fin 2)
    (δ y c d : K) (hy : y≠0) (hd : d≠0) :
    (oneRepeatRestoredRow (oneRepeatCentralZ i) α δ y,
      oneRepeatRestoredColumn (oneRepeatCentralC j) oneRepeatCentralN β c d)
      ∈ positiveSites q 8 8 ∧
    (oneRepeatRestoredColumn (oneRepeatCentralC j) oneRepeatCentralN β c d,
      oneRepeatRestoredRow (oneRepeatCentralZ i) α δ y) ∈ positiveSites q 8 8 := by
  apply oneRepeat_restored_positive_of_seed q α β δ y c d hy hd
    (oneRepeatCentralZ i) (oneRepeatCentralC j) oneRepeatCentralN (oneRepeatCentralH j) 0
    (centralZOrder i) (centralHOrder j)
  · exact (by decide : ∀ k : Fin 4, ((oneRepeatCentralZ k)ᶜ : Finset K).card=6) i
  · exact (by decide : ∀ k : Fin 6, (oneRepeatCentralC k).card=5) j
  · decide
  · exact (by decide : ∀ k : Fin 4,
      (oneRepeatCentralZ k)ᶜ ∩ normalizedEndpoints=∅) i
  · exact (by decide : ∀ k : Fin 6,
      oneRepeatCentralC k ∩ oneRepeatCentralN={0}) j
  · exact (by decide : ∀ k : Fin 6,
      omittedCols (oneRepeatCentralC k) oneRepeatCentralN=oneRepeatCentralH k) j
  · decide
  · intro w
    exact oneRepeatCentral_at_primitive_root w i j

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
