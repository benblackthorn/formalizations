module

public import Cyc22PaleyFivePhysical

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {R : Type*} [AddCommGroup R]

/-- Second mixed difference at the chosen base and two increments. -/
@[expose] def fourCell (f : F → R) (s i j : F) : R :=
  (f (s+i+j) - f (s+i)) - (f (s+j) - f s)

/-- Difference of mixed increments after exchanging the two scale factors. -/
@[expose] def fourMinor (f : F → R) (s i j a b : F) : R :=
  fourCell f s (i*a) (j*b) - fourCell f s (i*b) (j*a)

/-- One translated plus pair 0,x and one minus pair u,v.
The signs include the three cofactor signs. -/
@[expose] def fourPatch (f : F → R) (l x u v a b : F) : R :=
  (fourMinor f (l*x) u v a b - fourMinor f 0 u v a b) +
  (fourMinor f (l*u) x v a b + fourMinor f 0 x v a b) -
  (fourMinor f (l*v) x u a b + fourMinor f 0 x u a b)

theorem four_minor_phase (q : C22ProjectiveRoot) (s i j a b : F) :
    fourMinor (capWave q) s i j a b = capWave q s *
      (reverseStep q i a * reverseStep q j b - reverseStep q i b * reverseStep q j a) := by
  simp only [fourMinor,fourCell,capWave_add,reverseStep]
  ring

theorem four_minor_degree (s i j a b : F) :
    (fourMinor phasePower s i j a b).natDegree ≤ 10 := by
  have hd (x : F) : (phasePower x).natDegree ≤ 10 := by
    rw [phasePower,Polynomial.natDegree_X_pow]
    have h : x.val < 11 := ZMod.val_lt _
    omega
  have hg (x y : F) : (phasePower x - phasePower y).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hd x) (hd y))
  have hc (x y : F) : (fourCell phasePower s x y).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hg _ _) (hg _ _))
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hc _ _) (hc _ _))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
