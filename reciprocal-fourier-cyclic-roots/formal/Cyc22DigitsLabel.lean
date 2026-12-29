module

import Cyc22FactorialPrimeMinor
public import RFC2pDigitsPhysical
public import RFC2pDigitsVisible
public import Cyc22ActualCentralResidualCorank
public import Cyc22PrimeInterpolation

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

theorem root11 (q : C22ProjectiveRoot) : IsPrimitiveRoot (q.val ^ 12) 11 :=
  q.property.pow_div_gcd 12 (by decide)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
  renaming c22OrbitPositiveRoot → orientation

variable (q : C22ProjectiveRoot) {U : Finset (Fin 22)} (V : Finset (Fin 22))

/-- Physical digit matrix for the split at eleven with precision parameter five. -/
@[expose] def table (S : Split (p := 11) U) :=
  Digits.physical (root11 q) S 5 V

theorem visible (S : Split (p := 11) U) {d : ℕ} (hd : 0 < d) (hlt : d < 11) :
    d ≤ (c22OrderedFourierMinor q U V).rank ↔ Digits.Visible (table q V S) d := by
  have h := Digits.physical_iff (root11 q) S
    (show (11 : ℕ) = 2*5+1 from rfl) hd hlt V
  have he : labelled (p := 11) (-(q.val ^ 12)) U V = c22OrderedFourierMinor q U V := by
    rw [orientation]
    apply Matrix.ext
    intro i j
    exact (c22OrderedFourierMinor_entry q U V i j).symm
  rw [he] at h
  exact h

end C22Digits

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
