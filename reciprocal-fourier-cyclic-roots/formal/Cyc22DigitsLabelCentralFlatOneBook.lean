module

public import Cyc22DigitsLabelCentralFlatUnrule
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- All ordered pairs of different residues. -/
abbrev doubleHole := (Finset.univ : Keys).offDiag

theorem double_mem {u v : F} : (u,v) ∈ doubleHole ↔ u ≠ v := by
  simp only [doubleHole,Finset.mem_offDiag,Finset.mem_univ,true_and]

theorem double_card : doubleHole.card = 110 := by
  rw [doubleHole,Finset.offDiag_card,Finset.card_univ,ZMod.card]

/-- Two orientation bits, a pair of marked residues and three key sets. -/
abbrev OneInput := Bool × Bool × (F × F) × Keys × Keys × Keys

/-- The six factors are the actual two majority parities,
ordered double and hole, unordered minority set Y, normalized
negative singletons C and unordered *physical* omissions T. -/
def oneBook : Finset OneInput :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (doubleHole ×ˢ (keyPairs ×ˢ (chartBank ×ˢ keyPairs))))

/-- One-hole masks reconstructed from their orientation and residue data. -/
@[expose] def decodeOne (a : OneInput) : Masks :=
  (pairedRow a.1 a.2.2.2.2.2 a.2.2.2.1,
    markedColumn a.2.1 a.2.2.1.1 a.2.2.1.2 (restoreSet a.2.2.1.2 a.2.2.1.1 a.2.2.2.2.1))

theorem one_mem {b c : Bool} {u v : F} {Y C T : Keys} :
    (b,c,(u,v),Y,C,T) ∈ oneBook ↔
      u ≠ v ∧ Y.card = 2 ∧ C ∈ chartBank ∧ T.card = 2 := by
  simp only [oneBook,Finset.mem_product,Finset.mem_univ,true_and,double_mem,pairs_mem]

theorem oneBook_sum (f : OneInput → ℤ) :
    (∑ a ∈ oneBook, f a) =
      ∑ b : Bool, ∑ c : Bool, ∑ d ∈ doubleHole, ∑ Y ∈ keyPairs, ∑ C ∈ chartBank,
        ∑ T ∈ keyPairs, f (b,c,d,Y,C,T) := by
  simp only [oneBook,Finset.sum_product]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
