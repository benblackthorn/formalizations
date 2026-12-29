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

/-- List of binary selection patterns for the gap frame. -/
@[expose] def bookGap : Finset Bits :=
  {⟨1,0,0,1,0,0,0⟩,
   ⟨1,0,0,0,1,0,0⟩,
   ⟨1,0,0,0,0,1,1⟩,
   ⟨0,1,0,1,0,0,0⟩,
   ⟨0,1,0,0,1,0,0⟩,
   ⟨0,1,0,0,0,1,1⟩,
   ⟨0,0,1,1,0,0,0⟩,
   ⟨0,0,1,0,1,0,0⟩,
   ⟨0,0,1,0,0,1,1⟩}

theorem cover_gap {m : Bits} (h : Paid .gap m) : m ∈ bookGap := by
  simp only [Paid,Binary,UnitBit,addUp,dot,constants,slopes,mul_neg,mul_one,mul_zero] at h
  simp only [bookGap,Finset.mem_insert,Finset.mem_singleton]
  have h₁ : m.a = 1 ∨ m.b = 1 ∨ m.c = 1 := by omega
  have h₂ : m.d = 1 ∨ m.e = 1 ∨ m.f = 1 := by omega
  rcases h₁ with ha|hb|hc <;> rcases h₂ with hd|he|hf
  · left
    apply coordinates.mpr; dsimp only; omega
  · right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; right; right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; right; right; right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; right; right; right; right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; right; right; right; right; right; left
    apply coordinates.mpr; dsimp only; omega
  · right; right; right; right; right; right; right; right
    apply coordinates.mpr; dsimp only; omega

theorem gap_sound {m : Bits} (h : m ∈ bookGap) : Paid .gap m := by
  simp only [bookGap,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Paid,Binary,UnitBit,addUp,dot,constants,slopes]

/-- Only the listed positive abstract vectors are counted. Equality
of repeated-value positions is not used to merge two coordinates. -/
theorem gap_number : bookGap.card = 9 := by decide

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
