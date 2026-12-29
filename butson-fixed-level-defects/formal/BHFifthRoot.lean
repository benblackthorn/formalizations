module

public import BHDisplayNumerals
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

open scoped Butson.DisplayNumerals

namespace BHPrintedPair.P12

/-- The positive-argument fifth root used in the literal block family. -/
@[expose] noncomputable def root : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))

end BHPrintedPair.P12

namespace BHP3Rect.Numbered

/-- The same fifth root for the ordered square seed. -/
@[expose] noncomputable def fifthRoot : ℂ :=
  BHPrintedPair.P12.root

end BHP3Rect.Numbered
