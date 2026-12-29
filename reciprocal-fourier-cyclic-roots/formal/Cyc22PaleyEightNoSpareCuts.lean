module

public import Cyc22PaleyEightNoSpareGate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Explicit physical shapes for the two automatically surviving
branches. Use the layer disjunctions without quotienting by a sign. -/
theorem direct_profiles (p : (U,V) ∈ positiveSites q 8 9)
    (s : majority U = 5 ∨ (majority U = 4 ∧ doubles U = 1)) :
    (U,V) ∈ positiveSites q 8 9 \ deleted ∧
      ((majority U = 5 ∧ doubles U = 0 ∧ majority V = 7 ∧ doubles V = 2) ∨
       (majority U = 4 ∧ doubles U = 1 ∧ majority V = 6 ∧ doubles V ≤ 3)) := by
  have a := step_bound p
  unfold Steps at a
  refine ⟨(automatic p s).1,?_⟩
  rcases s with e | e
  · have h := seven_columns_key p (by omega)
    exact Or.inl ⟨e,h.1,by omega,h.2⟩
  exact Or.inr ⟨e.1,e.2,by omega,by omega⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
