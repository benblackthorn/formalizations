module

public import Order25LinesStatement
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Define the positive additive character of the field of five elements. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

/-- The field of exponents of the fifth roots. -/
abbrev F := LegendrePairs.Order25.Lines.F

/-- The additive character sending one to exp(2πi/5). -/
@[expose]
def phase (d : F) : ℂ := (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))) ^ d.val

end LegendrePairs.Order25.FifthCensus.GapData
end
