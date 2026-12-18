module

public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Residue words at length twenty-nine

Both rows use the same primitive root when the two words are compared.
-/

public section

namespace ConductorDescent

/-- A word of residues modulo five on the cyclic group of order 29. -/
abbrev ResidueWord := CyclicTime 29 → ZMod 5

/-- Write the entries as powers of `ξ` with exponents from 0 through 24 and
reduce those exponents modulo five to obtain `u`. -/
@[expose]
def IsResidueWord (ξ : ℂ) (W : CyclicTime 29 → ℂ) (u : ResidueWord) : Prop :=
  ∃ e : CyclicTime 29 → Fin 25, ∀ j, W j = ξ ^ (e j).val ∧ u j = ((e j).val : ZMod 5)

/-- The residues that occur in the word. -/
@[expose]
def occupiedResidues (u : ResidueWord) : Finset (ZMod 5) :=
  Finset.univ.image u

/-- The width counts the distinct occupied residues. -/
@[expose]
def wordWidth (u : ResidueWord) : ℕ := (occupiedResidues u).card

/-- The mask of residue `d` consists of all sites carrying `d`. -/
@[expose]
def residueMask (u : ResidueWord) (d : ZMod 5) : Finset (CyclicTime 29) :=
  Finset.univ.filter fun j => u j = d

/-- No larger power of five adds normalized pairs at length 29. -/
@[expose]
def StableFrom (b : ℕ) : Prop :=
  ∀ a : ℕ, b ≤ a →
    normalizedPairs (5 ^ a) (CyclicTime 29) = normalizedPairs (5 ^ b) (CyclicTime 29)

end ConductorDescent
