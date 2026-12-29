module

public import RFT31T39ReaderCombined

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open NinthRoster NinthRoster.CyclicFibre T39Word

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

theorem sourceOne (d : Bool) (u : ℂ) : source d u 0 = 1 := by
  rw [source,show digit d 0 = 0 by cases d <;> decide,pow_zero]

theorem sourceNorm (hu : IsPrimitiveRoot u 3) (d : Bool) : unitRow (source d u) := by
  intro j
  rw [source,norm_pow,hu.norm'_eq_one (by decide),one_pow]

theorem sourcePair (hu : IsPrimitiveRoot u 3) (d : Bool) :
    source (!d) u ∈ mates (source d u) :=
  ⟨sourceOne _ _,sourceNorm hu d,sourceNorm hu (!d),joined hu d⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
