module

public import Cyc22PaleySixFieldCommon
public import Cyc22PaleySevenFourPhysical
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/-- Uncollected integer words. With rotor q (l*d) the shifts 2,4,8
represent the first, second and fourth cosine pairs for ω^(2*l*d). -/
@[expose] def bright (s : F) : List F :=
  [s*5,s*(-5),s*3,s*(-3),4+s*3,-4+s*3,4+s*(-3),-4+s*(-3)]

/-- List of negative contributions to the first score. -/
@[expose] def dark (s : F) : List F :=
  [2+s*5,-2+s*5,2+s*(-5),-2+s*(-5),2+s*3,-2+s*3,2+s*(-3),-2+s*(-3)]

/-- List of shifted exponents contributing to the second score. -/
@[expose] def smallWord (s : F) : List F :=
  [0,s*1,4+s*1,-4+s*1,8+s*1,-8+s*1,s*(-1),4+s*(-1),-4+s*(-1),8+s*(-1),-8+s*(-1)]

/-- Number of appearances of a field residue in the given list. -/
@[expose] def tally (i : F) : List F → ℕ
  | [] => 0
  | x::u => (if x=i then 1 else 0) + tally i u

theorem read_slots (f : F → ℂ) (u : List F) :
    readAt f u = ∑ i : F, (tally i u : ℂ)*f i := by
  induction u with
  | nil => simp [readAt,tally]
  | cons x u ih =>
    simp only [readAt,ih,tally,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · exact fun hn => (hn (Finset.mem_univ x)).elim

/-- Bright and short multiplicities exceed dark multiplicity by one at every residue. -/
abbrev LargeCheck (s : F) : Prop :=
  ∀ i : F, tally i (bright s) + tally i (smallWord s) = tally i (dark s) + 1

/-- Dark and short multiplicities exceed bright multiplicity by one at every residue. -/
abbrev SmallCheck (s : F) : Prop :=
  ∀ i : F, tally i (bright s) + 1 = tally i (dark s) + tally i (smallWord s)

theorem large_check {s : F} (hs : s ∈ sixKeys) : LargeCheck s := by
  simp only [sixKeys,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem small_check {s : F} (hs : s ∈ normD) : SmallCheck s := by
  simp only [normD,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl <;> decide

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
