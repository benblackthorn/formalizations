module

public import Cyc22EraseSplitTags
public import Cyc22PrimeField
public import RFT31NineOrbitDefinitions
public import Mathlib.Data.ZMod.Basic

public section

/-! The normalized A, 9 by 10, v=2 masks. No proof or rank premise. -/

open scoped BigOperators

namespace Cyc22.Shared93

/-- Residue field indexing the layers of the shared nine-row calculation. -/
abbrev Key := @Legendre.Kary.Signed.C22PrimeNewton.F
/-- Residue ring of the twenty-two sites in the shared nine-row calculation. -/
abbrev Site := @RF.CyclicRootRoles.At22.G

export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split (digit)

/-- Site with the supplied parity and residue in the shared nine-row argument. -/
@[expose] def label (b : Bool) (x : Key) : Site := ((11 * digit b + 12 * x.val : ℕ) : Site)

/-- Optional exchange of the shared layer label. -/
@[expose] def bitAt := @Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.toggle

/- Keep the original reading name as a resolver alias of the existing coefficient.
It creates no declaration and does not duplicate its defining value. -/
section
open Cyc22.LengthInterface renaming coeff → Cyc22.LengthInterface.entry
export Cyc22.LengthInterface (entry)
end

end Cyc22.Shared93
