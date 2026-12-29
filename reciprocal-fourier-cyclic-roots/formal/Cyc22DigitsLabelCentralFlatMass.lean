module

public import Cyc22DigitsLabelCentralFlatDense
public import Cyc22ActualCanonicalBalancedCircuitFamily
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- The domain counts ordered original masks, once apiece. -/
@[expose] def jointSquares (q : C22ProjectiveRoot) : Finset Masks := by
  classical
  exact (squareMasks 11).filter (Joint q)

theorem joint_mem {q : C22ProjectiveRoot} {p : Masks} :
    p ∈ jointSquares q ↔ Joint q p := by
  classical
  rw [jointSquares,Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨h.1.1,h⟩⟩

/-- No circuit or exceptional-rectangle theorem in the canonical
package is used. Only the definition of its actual target set
enters this adapter, via the membership equivalence. -/
theorem canonical_mem {q : C22ProjectiveRoot}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q) (p : Masks) :
    p ∈ jointSquares q ↔ sites p ∈ c22ActualCanonicalDenseBalancedLabels q :=
  joint_mem.trans ((joint_iff hc hd p).trans
    (mem_c22ActualCanonicalDenseBalancedLabels q (sites p)).symm)

theorem canonical_card {q : C22ProjectiveRoot}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q) :
    (c22ActualCanonicalDenseBalancedLabels q).card = (jointSquares q).card := by
  symm
  exact Finset.card_equiv c22LabelResidualMaskEquiv.symm (canonical_mem hc hd)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
