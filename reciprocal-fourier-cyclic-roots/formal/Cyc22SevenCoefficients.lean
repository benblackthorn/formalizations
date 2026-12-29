module

public import Cyc22SevenListed

/-!
# The exact quadratic and cubic indicator coefficients over F₁₁
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The raw square weights at 0,±2,±3,±4,±5 are 0,4,9,5,3 respectively. -/
theorem square_value {E : Finset F} (hE : E ⊆ live) :
    (∑ r ∈ E, (r^2-1)) = ((digits E).squares : F) - ((digits E).size : F) := by
  have h : (∑ _ ∈ E, (1 : F)) = (E.card : F) := by simp
  rw [Finset.sum_sub_distrib, h, digits_size hE]
  congr 1
  rw [weighted_sum hE (fun i => i^2), nine_sum]
  simp only [Digits.squares, digits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show (0 : F)^2 = 0 by decide, show (2 : F)^2 = 4 by decide,
    show (-2 : F)^2 = 4 by decide, show (3 : F)^2 = 9 by decide,
    show (-3 : F)^2 = 9 by decide, show (4 : F)^2 = 5 by decide,
    show (-4 : F)^2 = 5 by decide, show (5 : F)^2 = 3 by decide,
    show (-5 : F)^2 = 3 by decide]
  ring

/-- The signed coefficients are +6,+2,+5,−1 on +2,+3,+4,+5; negate on the other arm. -/
theorem cubic_value {E : Finset F} (hE : E ⊆ live) :
    (∑ r ∈ E, (r^3-r)) = ((digits E).up : F) - ((digits E).down : F) := by
  rw [weighted_sum hE (fun i => i^3-i), nine_sum]
  simp only [Digits.up, Digits.down, digits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show (0 : F)^3 - 0 = 0 by decide,
    show (2 : F)^3 - 2 = 6 by decide, show (-2 : F)^3 - -2 = -6 by decide,
    show (3 : F)^3 - 3 = 2 by decide, show (-3 : F)^3 - -3 = -2 by decide,
    show (4 : F)^3 - 4 = 5 by decide, show (-4 : F)^3 - -4 = -5 by decide,
    show (5 : F)^3 - 5 = -1 by decide, show (-5 : F)^3 - -5 = 1 by decide]
  ring

private theorem cast_iff (a b : Nat) :
    (a : F) = (b : F) ↔ a % 11 = b % 11 := by
  constructor
  · intro h
    have hv := congrArg (fun x : F => x.val) h
    simpa only [ZMod.val_natCast] using hv
  · intro h
    have hv : (a : F).val = (b : F).val := by
      simpa only [ZMod.val_natCast] using h
    have e := congrArg (fun n : Nat => (n : F)) hv
    simpa only [ZMod.natCast_zmod_val] using e

/-- No approximation or inverse implication from rank modulo eleven is used.
Only the two scalar equalities are transported by this equivalence. -/
theorem pass_iff {E : Finset F} (hE : E ⊆ live) :
    (digits E).pass ↔
      (E.card = 3 ∨ E.card = 4) ∧ (∑ r ∈ E, (r^2-1)) = 0 ∧ (∑ r ∈ E, (r^3-r)) = 0 := by
  rw [Digits.pass, square_value hE, cubic_value hE, sub_eq_zero, sub_eq_zero,
    cast_iff, cast_iff, digits_size hE]
  constructor
  · rintro ⟨h, q, c⟩
    refine ⟨h, ?_, c⟩
    rcases h with h | h <;> simpa only [h, Nat.mod_eq_of_lt (by decide : 3 < 11),
      Nat.mod_eq_of_lt (by decide : 4 < 11)] using q
  · rintro ⟨h, q, c⟩
    refine ⟨h, ?_, c⟩
    rcases h with h | h <;> simpa only [h, Nat.mod_eq_of_lt (by decide : 3 < 11),
      Nat.mod_eq_of_lt (by decide : 4 < 11)] using q

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
