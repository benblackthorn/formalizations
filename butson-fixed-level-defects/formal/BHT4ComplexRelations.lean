module

public import BHT4JointTransport
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHP3GaussComplex
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

/- The proof transfers the relations to the complex numbers using the same
   chosen_embedding as the Gauss specialization. -/
namespace BHP3CRT.Cubic.Quintic

open BHP3CRT.Rotations

theorem complex_relations (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ r s : Label → ℂ, tripleAt ζ r ∧ tripleAt (ζ^2) s ∧
      RelationLaw r s ∧ RelationLaw (ten r) (ten s) ∧
      ∀ a b c d e f : ℤ,
        mono (ten r) a b c * mono (ten s) d e f = 1 ↔
          (a = b ∧ b = c) ∧ (d = e ∧ e = f) := by
  obtain ⟨η,_,hz⟩ := BHP3Rect.Integral.chosen_embedding ζ hζ
  have h := field_relations η
  rw [hz] at h
  exact h

end BHP3CRT.Cubic.Quintic
