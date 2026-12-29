module

public import Cyc22PaleyReverseFour

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Third finite difference at a specified exponent, including all
coincidences, and its alternation in the three frequency directions. -/
@[expose] def cubePatch {R : Type*} [AddCommGroup R] (f : F → R) (s x y z : F) : R :=
  ((f (s+(x+y+z)) - f (s+(x+y))) - (f (s+(x+z)) - f (s+x))) -
  ((f (s+(y+z)) - f (s+y)) - (f (s+z) - f (s+0)))

/-- Alternating sum of third differences over the six permutations. -/
@[expose] def altPatch {R : Type*} [AddCommGroup R] (f : F → R)
    (s x y z a b c : F) : R :=
  (cubePatch f s (x*a) (y*b) (z*c) - cubePatch f s (x*a) (y*c) (z*b)) +
  (cubePatch f s (x*b) (y*c) (z*a) - cubePatch f s (x*b) (y*a) (z*c)) +
  (cubePatch f s (x*c) (y*a) (z*b) - cubePatch f s (x*c) (y*b) (z*a))

theorem cube_phase (q : C22ProjectiveRoot) (s x y z a b c : F) :
    cubePatch (capWave q) s (x*a) (y*b) (z*c) =
      reverseStep q x a * reverseStep q y b * reverseStep q z c * capWave q s := by
  simp only [cubePatch,reverseStep,capWave_add,capWave_zero]
  ring

/-- Determinant of a three-by-three matrix in scalar coordinates. -/
@[expose] def altDet (u v w d e f l m n : ℂ) : ℂ :=
  (u*e*n - u*f*m) + (v*f*l - v*d*n) + (w*d*m - w*e*l)

theorem alt_phase (q : C22ProjectiveRoot) (s x y z a b c : F) :
    altPatch (capWave q) s x y z a b c =
      altDet (reverseStep q x a) (reverseStep q x b) (reverseStep q x c)
        (reverseStep q y a) (reverseStep q y b) (reverseStep q y c)
        (reverseStep q z a) (reverseStep q z b) (reverseStep q z c) * capWave q s := by
  simp only [altPatch,cube_phase,altDet,sub_mul,add_mul]

theorem alt_expand (α β γ u v w d e f l m n : ℂ) :
    α * altDet u v w d e f l m n =
      (α*u+β*v+γ*w) * (e*n-f*m) + (α*d+β*e+γ*f) * (w*m-v*n) +
      (α*l+β*m+γ*n) * (v*f-w*e) := by
  unfold altDet
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
