module

public import RFT31NineReaderDefinitions
public import RFT31NinthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

open BoundaryFibre CyclicFibre NinthFibre

/-- Raw class T(30+i) at a genuine third root, then dephased. -/
noncomputable abbrev colorRow (i : Fin 32) (b : Bool) (ζ : ℂ) (j : Time) : ℂ :=
  ζ ^ (orderThree i b j).val / ζ ^ (orderThree i b 0).val

/-- Torsion and finite partner conditions for a ternary strand at the selected roots. -/
@[expose] def fixedThird (i : Fin 32) (b : Bool) (ζ ω : ℂ) : Prop :=
  let x := colorRow i b ζ
  let y := colorRow i (!b) ζ
  let w := profile (forward ω) (backward ω) y
  x 0 = 1 ∧ (∀ j, IsOfFinOrder (x j)) ∧ y ∈ torsionMates x ∧ full ω w ∧
    (∀ z, z ∈ mates x ↔ unitRow z ∧ z ∈ actual ω w) ∧
    (mates x).Finite ∧ (torsionMates x).Finite

/-- The 31 eligible ternary classes at length 26 and the actual reader
classes among the listed ninth-root keys. K9 is T39 and is not included. -/
@[expose] def listedThird : Prop :=
  ∀ i : Fin 32, i.val ≠ 9 → validAtRoots (ternary i) ∧
    fixedClass (key (Fin.castAdd 17 i)) ∧
    ∀ (b : Bool) (ζ ω : ℂ), IsPrimitiveRoot ζ 3 → IsPrimitiveRoot ω 26 →
      fixedThird i b ζ ω

/-- The finite-scheme route at the original keys, not the separate
graph-only argument needed by the exceptional torsion statement. -/
@[expose] def coveredNine : Prop :=
  ∀ i : Index, i.val ≠ 9 → validAtRoots (key i) ∧ fixedClass (key i)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26
