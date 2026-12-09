module

public import CensusDefinitions
public import TerminalWords

public section

namespace Census

/-- A single character sum with specified alphabet and time roots. -/
@[expose] def characterSum (w : Word 47) (e t : ZMod 111109) : ZMod 111109 :=
  ∑ j : ZMod 47, e ^ (w j).val * t ^ j.val

/-- Pooled powers are computed with the two inverse substitutions in the prime field. -/
@[expose] def terminalPower (w : Word 47) : ZMod 111109 :=
  characterSum w 68127 102946 *
    characterSum w (68127 : ZMod 111109)⁻¹ (102946 : ZMod 111109)⁻¹

/-- A single Fourier character rejects every nonzero relative clock of the listed pairs. -/
@[expose] def TerminalCharacter : Prop :=
  Nat.Prime 111109 ∧ Terminal.catalogue.length = 794 ∧ Terminal.catalogue.Nodup ∧
    ∀ q ∈ Terminal.catalogue, ∀ u : ZMod 47, u ≠ 0 →
      let a := digits (n := 47) q.1
      let b : Word 47 := fun j => digits (n := 47) q.2 (u * j)
      terminalPower a + terminalPower b ≠ 96 ∧ ¬Pair a b

end Census
