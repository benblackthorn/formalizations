module

public import Mathlib.Algebra.Homology.QuasiIso
public import RFT41OrdinarySequence
public import RFT41OrdinarySquares

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem connection_of_comparison (h : _root_.QuasiIso (comparison s t)) :
    Nonempty (Connection s t) := by
  let := h
  exact connection_of_short s t (ShortComplex.cokernelSequence (fromCommon s t))
    (glued_short s t) (fun q => LinearEquiv.refl ℚ (groupQ (s ∩ t : Set A) q))
    (splitQ (chains s) (chains t))
    (fun q => (isoOfQuasiIsoAt (comparison s t) q).toLinearEquiv)
    (split_common s t) (comparison_merge s t)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
