module

public import ConductorDescent.NineMotion.Middle.Suggest

/-!
# Storing a proposed block in short pieces

Decimal conversion of one very long field can dominate the
export time. Break each column into pieces of 16384 bits and
reassemble them before checking.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Search

/-- A row count, five columns in pieces and a list of exceptional points. -/
abbrev Fragments :=
  Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat)

/-- Split each packed column into 16384-bit pieces starting at the low end. -/
@[expose] def splitPacket (p : Packet) : Fragments :=
  let parts := fun x : Nat => Id.run do
    let mut a := []
    for i in [:x.log2/16384+1] do
      a := (((x >>> (16384*i)) &&& (2^16384-1)) :: a)
    return a.reverse
  (p.1,parts p.2.1,parts p.2.2.1,parts p.2.2.2.1,parts p.2.2.2.2.1,
    parts p.2.2.2.2.2.1,p.2.2.2.2.2.2)

/-- Restore the five packed columns while preserving the count and exceptions. -/
@[expose] def assemble (p : Fragments) : Packet :=
  let read := fun xs : List Nat => xs.foldr (fun a b => a ||| (b <<< 16384)) 0
  (p.1,read p.2.1,read p.2.2.1,read p.2.2.2.1,read p.2.2.2.2.1,
    read p.2.2.2.2.2.1,p.2.2.2.2.2.2)

end ConductorDescent.NineMotion.Middle.Search
