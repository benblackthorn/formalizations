module

public import Order25FifthProfileStatement

/-! Define projective words and translations preserving the set of row classes. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.TableProjective

open GapData (F)

/-- One exponent at each of the 25 coordinates of a row or column. -/
abbrev Word := Axis → F

/-- Subtract the value at the origin to obtain a word zero there. -/
@[expose] def anchor (v : Word) : Word :=
  fun j => v j - v (0,0)

/-- Two words are equivalent exactly when they differ by a constant. -/
@[expose] def constantSetoid : Setoid Word where
  r v w := anchor v = anchor w
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Exponent words modulo addition of constant functions. -/
abbrev ProjectiveWord := Quotient constantSetoid

/-- Pass from a word to its class modulo constants. -/
@[expose] def wordClass (v : Word) : ProjectiveWord :=
  Quotient.mk constantSetoid v

/-- Recover the unique representative that vanishes at the origin. -/
@[expose] def readWord (q : ProjectiveWord) : Word :=
  Quotient.lift anchor (fun _ _ h => h) q

/-- Translation by the class takes the code of the original indexed words
onto itself. Both directions are explicit, with no choice of permutation. -/
@[expose] def Moves (word : Axis → Word) (q : ProjectiveWord) : Prop :=
  (∀ i, ∃ l, wordClass (word l) =
    wordClass (fun j => word i j + readWord q j)) ∧
  (∀ l, ∃ i, wordClass (word l) =
    wordClass (fun j => word i j + readWord q j))

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.TableProjective
