module

public import BHT4QuinticBase
public import BHT4GaloisRotations
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.DedekindDomain.Basic

/- No coefficient-field identification
   with an installed package or a selected complex embedding is implicit. -/
namespace BHP3CRT.Cubic.Quintic

open BHP3CRT.Rotations

-- IsIntegrallyClosed ℤ unfolds to IsIntegralClosure ℤ ℤ (FractionRing ℤ).
-- ℤ is Euclidean, hence a PID, hence a Dedekind domain.
public theorem integers_closed : IsIntegrallyClosed ℤ := by
  let : IsDedekindDomain ℤ := inferInstance
  let : IsDedekindRing ℤ := inferInstance
  infer_instance

/-- Only the common finite Galois extension and the labelled elementary
    coefficient identities are supplied by the caller. -/
public theorem rotations {L : Type} [Field L] [Algebra Q5 L]
    [IsGalois Q5 L] [FiniteDimensional Q5 L] {r s : Label → L}
    (T : tripleAt z r) (U : tripleAt (z^2) s) :
    realizes Q5 r s Move.turn Move.stay ∧ realizes Q5 r s Move.stay Move.turn := by
  exact paired_rotations integers_closed rotation equation rotates four T U

end BHP3CRT.Cubic.Quintic
