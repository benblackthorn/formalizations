module

public import BHC5BalanceTensor
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm

public section

noncomputable section
open Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.EightGap

variable {I J : Type} [Fintype I] [DecidableEq I]

/-- Eighth-root seed conditions including a primitive quotient for exact level. -/
structure Core (H : Matrix I I ℂ) : Prop where
  /-- All seed entries have eighth power one. -/
  eighth : ∀ i j, H i j ^ 8 = 1
  /-- The seed has scaled identity row Gram. -/
  rows : Physical.Gram (fun i j => H i j)
  /-- The seed has scaled identity column Gram. -/
  cols : Physical.Gram (fun i j => H j i)
  /-- One four-entry quotient is a primitive eighth root. -/
  cross : ∃ z : ℂ, IsPrimitiveRoot z 8 ∧
    ∃ a i b j, H i j * H a b = z * (H i b * H a j)

namespace Core

variable {H : Matrix I I ℂ}

theorem balanced (s : Core H) : Physical.Balanced H := by
  refine ⟨?_, s.rows, s.cols⟩
  intro i j
  have one := Complex.norm_eq_one_of_pow_eq_one (s.eighth i j) (by decide : (8 : ℕ) ≠ 0)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, one, one_pow, Complex.ofReal_one]

end Core
end Butson.EightGap
end
