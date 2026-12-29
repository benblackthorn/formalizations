module

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

/-- Chosen starting index for each of the twelve blocks. -/
abbrev leader (k : Fin 12) : Fin 29 :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 6
  | 6 => 9
  | 7 => 10
  | 8 => 17
  | 9 => 18
  | 10 => 21
  | 11 => 22
  | _ => 0

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

/-- A compressed **label set**, not a claim that all these labels
represent inequivalent functions. -/
abbrev Blocks := Fin 12 ⊕ Fin 6

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
