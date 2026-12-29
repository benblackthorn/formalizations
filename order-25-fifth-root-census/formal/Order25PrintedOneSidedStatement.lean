module

public import Order25ProjectiveKernelStatement
public import Mathlib.Logic.Equiv.Basic

/-! Specify the two kernel orders in the one-sided translation example. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData.OneSided

open GapData (F)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord)

/-- The exact displayed example: swap 0 and 1 in the direction at key 0 only. -/
@[expose] def printedOneSidedDirections : Directions :=
  fun k => if k = 0 then Equiv.swap (0 : F) 1 else Equiv.refl F

/-- The original exponent array at identically zero offset. -/
@[expose] def printedOneSidedWord : Axis → Axis → F :=
  entry printedOneSidedDirections 0

/-- Sizes of the projective translation kernels, first for rows and then for columns. -/
@[expose] def kernelOrders (X : Axis → Axis → F) : ℕ × ℕ :=
  (Nat.card {q : ProjectiveWord // Moves X q},
    Nat.card {q : ProjectiveWord // Moves (fun i j => X j i) q})

/-- The single swap in fibre zero gives kernel orders (5,1), reversed by transpose. -/
@[expose] def printedOneSidedTranslationClaim : Prop :=
  butson (panel printedOneSidedDirections 0) ∧
  kernelOrders printedOneSidedWord = (5,1) ∧
  kernelOrders (fun i j => printedOneSidedWord j i) = (1,5)

end LegendrePairs.Order25.FifthCensus.ProfileData.OneSided
end
