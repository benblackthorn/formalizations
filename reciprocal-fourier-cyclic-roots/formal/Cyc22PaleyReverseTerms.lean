module

public import Cyc22PaleyReverseInterpolate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Alternating power difference at three offsets from the base. -/
@[expose] def reverseTail (h k r a b c : F) (n : ℕ) (i : F) : F :=
  altPatch (fun x => x^n) 0 (k-h) (r-h) (i-h) a b c

/-- Cubic kernel with the three marked roots times the indicated power. -/
@[expose] def reverseBlock (h k r : F) (j : ℕ) (i : F) : F :=
  gapKernel h k r i * i^j

variable (h k r a b c v : F)

theorem reverse_leading (i : F) :
    altPatch (fun x => x^6) 0 (k-h) (r-h) (i-h) a b c =
      reverseFactor h k r a b c * gapKernel h k r i := by
  rw [alt_six]
  unfold reverseFactor gapKernel
  ring

theorem reverse_six :
    (fun i => altPatch (fun x => x^6) (v*i) (k-h) (r-h) (i-h) a b c) =
    (fun i => reverseFactor h k r a b c * reverseBlock h k r 0 i) := by
  funext i
  rw [alt_shift_six,reverse_leading,reverseBlock,pow_zero,mul_one]

theorem reverse_seven :
    (fun i => altPatch (fun x => x^7) (v*i) (k-h) (r-h) (i-h) a b c) =
    (fun i => v * (7 * reverseFactor h k r a b c * reverseBlock h k r 1 i) +
      reverseTail h k r a b c 7 i) := by
  funext i
  rw [alt_shift_seven,reverse_leading]
  unfold reverseBlock reverseTail
  ring

theorem reverse_eight :
    (fun i => altPatch (fun x => x^8) (v*i) (k-h) (r-h) (i-h) a b c) =
    (fun i => v^2 * (28 * reverseFactor h k r a b c * reverseBlock h k r 2 i) +
      v * (8 * i * reverseTail h k r a b c 7 i) + reverseTail h k r a b c 8 i) := by
  funext i
  rw [alt_shift_eight,reverse_leading]
  unfold reverseBlock reverseTail
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
