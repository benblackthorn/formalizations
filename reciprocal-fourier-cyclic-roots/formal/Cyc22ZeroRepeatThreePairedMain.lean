module

public import Cyc22ZeroRepeatExpPhysicalShort

import Mathlib.Data.Fin.VecNotation

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial

/-- The old three H positions precede the two selected N labels.
Appending in this order retains the signs of the original long alternant. -/
@[expose] def pairedLongLabels (H : Fin 3 → F) (i j : F) : Fin 5 → F :=
  ![H 0, H 1, H 2, i, j]

/-- Four times the physical long determinant and short factor for one pair. -/
@[expose] noncomputable def physicalPairMainAfter (z : Fin 5 → F) (H : Fin 3 → F)
    (y₁ y₂ i j : F) : F[X] :=
  C (4 : F) * (physicalLongAfter z (pairedLongLabels H i j)).det *
    physicalShortAfter y₁ y₂ i j

/-- Four times the exponential determinant and short factor for one pair. -/
@[expose] noncomputable def expPairMainAfter (z : Fin 5 → F) (H : Fin 3 → F)
    (y₁ y₂ i j : F) : F[X] :=
  C (4 : F) * (exp8 z (pairedLongLabels H i j)).det * physicalShortAfter y₁ y₂ i j

/-- The three original pairs of N, in positions 01, 02, 12.
The diagonal choices from the two short columns contribute zero by repeated
long columns; the two orders for each pair are combined in its short bracket.
This definition itself is not a claim that a physical determinant equals it. -/
@[expose] noncomputable def physicalPairedMainAfter (z : Fin 5 → F) (H N : Fin 3 → F)
    (y₁ y₂ : F) : F[X] :=
  physicalPairMainAfter z H y₁ y₂ (N 0) (N 1) +
  physicalPairMainAfter z H y₁ y₂ (N 0) (N 2) +
  physicalPairMainAfter z H y₁ y₂ (N 1) (N 2)

/-- Sum of the three pair contributions after the exponential substitution. -/
@[expose] noncomputable def expPairedMainAfter (z : Fin 5 → F) (H N : Fin 3 → F)
    (y₁ y₂ : F) : F[X] :=
  expPairMainAfter z H y₁ y₂ (N 0) (N 1) +
  expPairMainAfter z H y₁ y₂ (N 0) (N 2) +
  expPairMainAfter z H y₁ y₂ (N 1) (N 2)

/-- Each of the three old ordered pairs admits the long approximation.
The squared phase and the labels are untouched. -/
theorem physicalPairedMain_difference (z : Fin 5 → F) (H N : Fin 3 → F)
    (y₁ y₂ : F) :
    X^16 ∣ physicalPairedMainAfter z H N y₁ y₂ - expPairedMainAfter z H N y₁ y₂ := by
  have pair (i j : F) :
      X^16 ∣ physicalPairMainAfter z H y₁ y₂ i j - expPairMainAfter z H y₁ y₂ i j :=
    physicalPaired_long_difference z (pairedLongLabels H i j) y₁ y₂ i j
  have combined := dvd_add (dvd_add (pair (N 0) (N 1)) (pair (N 0) (N 2)))
    (pair (N 1) (N 2))
  unfold physicalPairedMainAfter expPairedMainAfter
  convert combined using 1; ring

end RF.CyclicRootRoles.At22.ZeroRepeat
