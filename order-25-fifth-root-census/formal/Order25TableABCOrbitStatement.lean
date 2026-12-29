module

public import Order25FifthProfileStatement
public import Order25LabelsSixStatement

/-! State the orbit sizes of the indexed phase classes. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open LegendrePairs.Order25.FifthCensus.ProfileData (Phases orbit plain)
open LegendrePairs.Order25.FifthCensus.SixTables (member)

/-- The stabilizer orbit of the original member's offset page. -/
abbrev PrintedMemberPageOrbit (n : Fin 6) :=
  {q : Phases plain // q ∈ orbit plain (fun s k => member n (s,0) (k,0))}

/-- The orbit-size column on the six original representatives. -/
@[expose] def printedOrbitSizeClaim : Prop :=
  ∀ n : Fin 6, Nat.card (PrintedMemberPageOrbit n) =
    (if n = 0 then 1 else if n = 1 ∨ n = 2 then 2 else if n = 5 then 80 else 20)

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
end
