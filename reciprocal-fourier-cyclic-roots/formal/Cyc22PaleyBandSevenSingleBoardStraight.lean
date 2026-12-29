module

public import Cyc22PaleyBandSevenSingleBoardCells
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Board

/-- List of binary selection patterns for the straight frame. -/
@[expose] def bookStraight : Finset Bits :=
  {⟨0,0,1,1,0,1,0⟩,
   ⟨0,0,1,0,1,0,1⟩,
   ⟨1,0,0,1,0,0,1⟩,
   ⟨0,1,0,1,0,0,1⟩}

theorem cover_straight {m : Bits} (h : Paid .straight m) : m ∈ bookStraight := by
  simp only [Paid,Binary,UnitBit,addUp,dot,constants,slopes,mul_neg,mul_one,mul_zero] at h
  simp only [bookStraight,Finset.mem_insert,Finset.mem_singleton]
  by_cases h₁ : m.f = 1
  · left; apply coordinates.mpr; dsimp only; omega
  by_cases h₂ : m.e = 1
  · right; left; apply coordinates.mpr; dsimp only; omega
  by_cases h₃ : m.a = 1
  · right; right; left; apply coordinates.mpr; dsimp only; omega
  right; right; right; apply coordinates.mpr; dsimp only; omega

theorem straight_sound {m : Bits} (h : m ∈ bookStraight) : Paid .straight m := by
  simp only [bookStraight,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    norm_num [Paid,Binary,UnitBit,addUp,dot,constants,slopes]

/-- Only the listed positive abstract vectors are counted. Equality
of repeated-value positions is not used to merge two coordinates. -/
theorem straight_number : bookStraight.card = 4 := by decide

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
