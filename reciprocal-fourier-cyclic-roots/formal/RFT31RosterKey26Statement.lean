module

public import RFT31OriginalLiteralRosterData
public import RFT31NineReaderDefinitions

public section

namespace RFT31.OriginalTernaryPremises.LiteralRoster

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- A zero-based ninth-reader ternary key to the exact original TSV position. -/
abbrev keyOrdinal (k : Fin 32) : Fin 155 := Fin.castAdd 94 (Fin.natAdd 29 k)

/-- Both literal shores at every unpermuted physical time. The second equality
binds the normalization and the exact exponent seen by the ninth-root reader. -/
@[expose] def RawReader (k : Fin 32) : Prop :=
  let r := roster (keyOrdinal k)
  let q := key (Fin.castAdd 17 k)
  ∃ hn : r.n = 26, ∀ (b : Bool) (j : Time),
    let d := (r.code b (Fin.cast hn.symm ⟨j.val, j.val_lt⟩)).val
    (orderThree k b j).val = d ∧ (q b j - q b 0).val = 3 * d

end RFT31.OriginalTernaryPremises.LiteralRoster
