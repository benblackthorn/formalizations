module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.Primary
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Row coordinates and projection at order eight

The two ternary classes are ordered by size. The projection to the
third-primary part applies to all alphabet orders divisible by fifteen.
-/

public section

namespace ConductorDescent

/-- The two classes of normalized ternary pairs on `C₈`, in increasing order of size. -/
@[expose]
def TernaryClassesAtEight (X Y : Set (CyclicPair 8)) : Prop :=
  cyclicClasses 3 8 = {X, Y} ∧ X.encard = 128 ∧ Y.encard = 256

/-- Apply the primary projection at three to every entry of both rows. -/
@[expose]
noncomputable def projectAtEight (k : ℕ) (P : CyclicPair 8) : CyclicPair 8 :=
  (primaryProjection k 3 ∘ P.1, primaryProjection k 3 ∘ P.2)

/-- Read exponents of `ξ` at sites zero through seven, in that order. -/
@[expose]
noncomputable def eightRow (ξ : ℂ) (e : Fin 8 → ℕ) : CyclicTime 8 → ℂ :=
  fun j => ξ ^ e j.toAdd

end ConductorDescent
