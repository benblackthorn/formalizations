module

public import Order25LabelsDigitReader

public section

/- Transposition of a raw exponent table and the exchange of indices 3 and 4. -/
namespace LegendrePairs.QuinticTranslation.DigitSix.Support

/-- Transpose a table before converting its digits to field elements. -/
@[expose]
def opposite (A : Raw) : Raw := fun i j => A j i

/-- Transpose interchanges the two single-cubic representatives and fixes the other four. -/
@[expose]
def mirror (n : Fin 6) : Fin 6 :=
  if n=3 then 4 else if n=4 then 3 else n

end LegendrePairs.QuinticTranslation.DigitSix.Support
