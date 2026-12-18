module

public import ConductorDescent.Applications.TripleRecord

/-!
# Order of the marked records

Check the strict order of the complete words and the strict
order of primary keys whenever the sign changes.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

theorem order_check : gt (fun j => fullColumn j >>> 1) fullColumn 140 =
    DigitCheck.mask (rows - 1) := by decide +kernel

theorem sign_check :
    ((field 64 >>> 1) ^^^ field 64) &&& DigitCheck.mask (rows - 1) &&&
      flip (gt (fun j => best j >>> 1) best 80) = 0 := by decide +kernel

end ConductorDescent.Triples
