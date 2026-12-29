module

public import Cyc22PaleyEightNoSpareCriterion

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

variable {U V : Shore} {q : C22ProjectiveRoot}

/-- An exhaustive list of necessary alternatives. In particular,
the (4,7) and (5,7) strata are kept separate, not silently merged.
The inequalities are for the given pair, with no parent assumed. -/
abbrev Steps (U V : Shore) :=
  (majority U = 7 ∧ (majority V = 5 ∨ majority V = 6) ∧ doubles V = 0 ∧ doubles U ≤ 1) ∨
  (majority U = 6 ∧ majority V = 5 ∧ doubles V ≤ 1 ∧ doubles U ≤ 2) ∨
  (majority U = 5 ∧ majority V = 7 ∧ doubles V ≤ 2 ∧ doubles U = 0) ∨
  (majority U = 4 ∧ majority V = 6 ∧ doubles V ≤ 3 ∧ doubles U ≤ 1) ∨
  (majority U = 4 ∧ majority V = 7 ∧ doubles V ≤ 2 ∧ doubles U = 0)

theorem step_bound (p : (U,V) ∈ positiveSites q 8 9) : Steps U V := by
  obtain ⟨hu,hv⟩ := sizes p
  obtain ⟨ua,ub,uc⟩ := split_numbers U
  obtain ⟨va,vb,vc⟩ := split_numbers V
  obtain ⟨h₀,h₁,h₂⟩ := edge_bounds p
  unfold Steps
  omega

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
