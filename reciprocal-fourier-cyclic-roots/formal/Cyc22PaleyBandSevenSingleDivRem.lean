module

public import Cyc22PaleyBandSevenSingleCoform

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Division of the coform by X³−pX²+qX−r. -/
abbrev sq (A p q : F) := p^2-q-A
/-- Linear coefficient expression in the cofactor calculation. -/
abbrev lineP (A B p q r : F) := p*sq A p q-q*p+r-B
/-- Constant coefficient expression in the cofactor calculation. -/
abbrev cn (A B C p q r : F) := d A C+p*lineP A B p q r-q*sq A p q+p*r

/-- Quadratic remainder test for divisibility of the complementary polynomial. -/
@[expose] def diff2 (A B C p q r : F) :=
  -p*cn A B C p q r + q*lineP A B p q r - r*sq A p q - e A B

/-- Linear remainder test for divisibility of the complementary polynomial. -/
@[expose] def diff1 (A B C p q r : F) :=
  q*cn A B C p q r - r*lineP A B p q r - f A B C

/-- Constant remainder test for divisibility of the complementary polynomial. -/
@[expose] def diff0 (A B C p q r : F) :=
  -r*cn A B C p q r - g A B C

/-- Simultaneous vanishing of the three cofactor discrepancies. -/
abbrev DividesCoform (A B C p q r : F) : Prop :=
  diff2 A B C p q r = 0 ∧ diff1 A B C p q r = 0 ∧ diff0 A B C p q r = 0

theorem rem_identity (A B C p q r x : F) :
    diff2 A B C p q r*x^2 + diff1 A B C p q r*x + diff0 A B C p q r =
    (x^3-p*x^2+q*x-r) * (x^4+p*x^3+sq A p q*x^2+lineP A B p q r*x+cn A B C p q r)
      - coform A B C x := by
  simp only [diff2,diff1,diff0,coform,cn,lineP,sq]
  ring

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
