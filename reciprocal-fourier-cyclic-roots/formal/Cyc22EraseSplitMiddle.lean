module

public import Cyc22EraseSplitFirst

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- The three possible intermediate first moments. The pure
   (3,3) and (4,4) blocks must vanish on all four holes, not just
   at one selected pair of holes. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {P N Y : Finset F} {a b c : F}

theorem lower_four (pair : Halves P N) (sz : Y.card=4)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (all : Blank P Y a b c) :
    mass P 1=0 ∧ mass P 2=0 ∧ mass P 3=0 ∧ mass P 4=0 := by
  have one : mass P 1 = 0 := by
    by_contra nz
    exact no_first pair sz ab ac bc all nz
  have two : mass P 2 = 0 := by
    have h := (third sz ab ac bc all).symm
    rw [one,zero_mul] at h
    exact (mul_eq_zero.mp h).elim id id
  have three : mass P 3 = 0 := by
    by_contra nz
    refine leading_block sz ab ac bc (k := 3) (by decide) ?_
    intro y hy z hz
    have h := all 6 (by decide) (by decide) y hy z hz
    rw [det6] at h
    have rel : 20*mass P 3*mass P 3*block 3 3 a b c y z=0 := by
      simpa only [one,two,mul_zero,zero_mul,zero_add,add_zero] using h
    exact (mul_eq_zero.mp rel).resolve_left
      (mul_ne_zero (mul_ne_zero (show (20:F) ≠ 0 by decide) nz) nz)
  have four_zero : mass P 4 = 0 := by
    by_contra nz
    refine leading_block sz ab ac bc (k := 4) (by decide) ?_
    intro y hy z hz
    have h := all 8 (by decide) (by decide) y hy z hz
    rw [det8] at h
    have rel : 70*mass P 4*mass P 4*block 4 4 a b c y z=0 := by
      simpa only [one,two,three,mul_zero,zero_mul,zero_add,add_zero] using h
    exact (mul_eq_zero.mp rel).resolve_left
      (mul_ne_zero (mul_ne_zero (show (70:F) ≠ 0 by decide) nz) nz)
  exact ⟨one,two,three,four_zero⟩

theorem no_rows {q : ℂ} (hq : IsPrimitiveRoot q 22) (pair : Halves P N)
    (sz : Y.card=4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (away : ∀ y ∈ Y, a ≠ y ∧ b ≠ y ∧ c ≠ y)
    (X U Z : ℂ) (nx : X ≠ 0) (nu : U ≠ 0) (nz : Z ≠ 0)
    (sum : X + U + Z = 0)
    (row : ∀ y ∈ Y, X*tones q P (a-y)+U*tones q P (b-y)+Z*tones q P (c-y)=0) :
    False := by
  have test := blank_rows hq P Y a b c X U Z nx sum row
  obtain ⟨h1,h2,h3,h4⟩ := lower_four pair sz ab ac bc test
  exact no_fifth hq pair sz ab ac bc away X U Z nx nu nz sum row h1 h2 h3 h4

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
