module

public import Cyc22SquareKeelTriple

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Determinant of the paired secant values at the last two positions. -/
@[expose] def area (F G : Key → Key) (a b c d : Key) :=
  secant F a b c * secant G a b d - secant F a b d * secant G a b c

/-- Pairwise distinctness of four residue positions. -/
structure Four (a b c d : Key) : Prop where
  ab : a≠b
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d
  cd : c≠d

theorem reduce_pair {a b c d : Key} {F v : Key → Key} (ne : Four a b c d)
    (e : quiet {a,b,c,d} v (secant F a b)) :
    v c*secant F a b c + v d*secant F a b d=0 := by
  have l : secant F a b a=0 := by unfold secant; ring
  have r : secant F a b b=0 := by unfold secant; ring
  unfold quiet at e
  rwa [Finset.sum_insert (by simp [ne.ab,ne.ac,ne.ad]),
    Finset.sum_insert (by simp [ne.bc,ne.bd]),Finset.sum_insert (by simp [ne.cd]),
    Finset.sum_singleton,l,r,mul_zero,mul_zero,zero_add,zero_add] at e

end Keel

end Regular

end Grading

end Cyc22.Rect
