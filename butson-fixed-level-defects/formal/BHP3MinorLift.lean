module

public import BHP3MinorR3


public section

/- Both maps start at one coefficient ring. Reduction can have a kernel.
The second map must be faithful. For example, one may take K = ℂ. -/
namespace BHP3Minor.Lift

/-- Three-dimensional matrices over the ring used for the commutator calculation. -/
abbrev Raw (R : Type*) := Matrix (Fin 3) (Fin 3) R

variable {R S K : Type*} [CommRing R] [CommRing S] [CommRing K] [IsDomain K]

/-- Selected first-row entry of the difference `BA − AB`. -/
@[expose] def entry (A B : Raw R) (j : Fin 3) : R := (B*A) 0 j - (A*B) 0 j

/-- Two-column minor testing the commutators of `B` with `A` and its square. -/
@[expose] def delta (A B : Raw R) : R :=
  entry A B 1 * entry (A*A) B 2 - entry A B 2 * entry (A*A) B 1

-- Both columns use the same reduction, in the indicated order.

/- x 0 and x 1 are the original columns in any target module. The caller
must identify the two row functionals and both scaling factors. For unscaled
commutator columns and blocks 2B₁,2B₂, the respective factors are 4 and 8.
These four equations expose the required restriction or basis identification. -/

end BHP3Minor.Lift
