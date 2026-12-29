module

public import Order25RowIncidence

/-! Define moves and their readings on labelled exponent tables. -/

public section

namespace LegendrePairs.QuinticTranslation.LabelGuard

/-- The prime field for fifth-root exponent tables. -/
abbrev Five := _root_.Order25.RowIncidence.F
/-- A row or column consists of a pair of field labels. -/
abbrev Site := Five × Five
/-- A fifth-root exponent for each pair of row and column sites. -/
abbrev Table := Site → Site → Five

/-- Two independent site permutations with separate additive row and column phases. -/
structure Move where
  /-- The permutation selecting the source row for each output row. -/
  rows : Equiv.Perm Site
  /-- The permutation selecting the source column for each output column. -/
  cols : Equiv.Perm Site
  /-- The exponent added throughout each output row. -/
  f : Site → Five
  /-- The exponent added throughout each output column. -/
  g : Site → Five

/-- Reindex A by the specified permutations and add both phase functions to obtain B. -/
@[expose]
def Reads (m : Move) (A B : Table) : Prop :=
  ∀ i k, B i k = A (m.rows i) (m.cols k) + m.f i + m.g k

end LegendrePairs.QuinticTranslation.LabelGuard
