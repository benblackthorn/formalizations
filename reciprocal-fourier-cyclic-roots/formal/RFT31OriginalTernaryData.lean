module

public import RFT31FaceVocabulary
public import Mathlib.Data.ZMod.Basic

public section

namespace RFT31.OriginalTernaryPremises

/-- One literal data row. False is shore A and true is shore B. -/
structure Row where
  /-- Length of each of the two ternary words. -/
  n : ℕ
  nonzero : n ≠ 0
  upto : n ≤ 44
  /-- Ternary letters indexed by strand and position. -/
  code : Bool → Fin n → Fin 3

/-- The finite list positions, not a quotient or a census. -/
abbrev Roster := Fin 155 → Row

/-- Read the original time index without any dephasing or rotation. -/
@[expose] def word (r : Row) (side : Bool) (j : ZMod r.n) : Fin 3 :=
  letI : NeZero r.n := ⟨r.nonzero⟩
  r.code side ⟨j.val, j.val_lt⟩

/-- The original literal row interpreted with a cubic root. -/
@[expose] def decoded (r : Row) (ξ : ℂ) (side : Bool) (j : ZMod r.n) : ℂ :=
  ξ ^ (word r side j).val

/-- A bounded literal length carries only its canonical fixed data. -/
abbrev boundedLiteral (k : Fin 44) (code : Bool → Fin k.val.succ → Fin 3) : Row :=
  ⟨k.val.succ, Nat.succ_ne_zero _, Nat.succ_le_of_lt k.isLt, code⟩

end RFT31.OriginalTernaryPremises
