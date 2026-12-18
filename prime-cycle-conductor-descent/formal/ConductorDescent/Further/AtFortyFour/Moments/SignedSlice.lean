module

public import ConductorDescent.Further.AtFortyFour.Moments.SignedDual

/-!
# Recovering the signed moments on each digit

The three binomial coefficients at degrees three through five give
the first moments. Above order nine the next three combine with
these to give the square moments.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- The coefficient of three in the base-three expansion of the exponent. -/
@[expose]
def nextDigit (e : ℕ) : ZMod 3 := ((e/3 : ℕ) : ZMod 3)

theorem next_mod (e : ℕ) : nextDigit (e%9) = nextDigit e := by
  rw [nextDigit, nextDigit, ZMod.natCast_eq_natCast_iff]
  show (e%9)/3%3 = (e/3)%3
  omega

theorem first_mod (e : ℕ) : ((e%9 : ℕ) : ZMod 3) = e :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd _ (by decide))

namespace Signed

/-- Weights on the three binomial coefficients that isolate first digit `b`. -/
def sliceCoeff (b : ZMod 3) (j : ℕ) : ZMod 3 :=
  if b = 0 then (if j = 1 then -1 else 1)
  else if b = 1 then (if j = 0 then 0 else 1)
  else if j = 2 then 1 else 0

/-- Weight of degree `i` when extracting the selected power of the next digit in first-digit
class `b`. -/
def multiplier (b : ZMod 3) (d i : ℕ) : ZMod 3 :=
  if i < 3 then 0 else if i < 6 then sliceCoeff b (i-3)
  else if d = 2 then 2 * sliceCoeff b (i-6) else 0

private theorem select (x : ℕ) (b : ZMod 3) (d : ℕ) (hd : d = 1 ∨ d = 2) :
    (if (x : ZMod 3) = b then nextDigit x ^ d else 0) =
      ∑ i ∈ range (3*d+3), multiplier b d i * pascal i x := by
  have all : ∀ e : Fin 9, ∀ a : ZMod 3, ∀ j : Fin 3, j.val ≠ 0 →
      (if (e.val : ZMod 3) = a then nextDigit e.val ^ j.val else 0) =
        ∑ i ∈ range (3*j.val+3), multiplier a j.val i * pascal i e.val := by decide +kernel
  have eq := all ⟨x%9, Nat.mod_lt _ (by decide)⟩ b ⟨d,by omega⟩ (by dsimp; omega)
  dsimp only at eq
  rw [first_mod, next_mod] at eq
  refine eq.trans (sum_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  exact congrArg (_ * ·) (mod_pascal (n := 2) x (show i < 9 by omega)).symm

variable {G : Type*} [Fintype G] [CommGroup G] {n : ℕ}

/-- The signed first moment at every conductor and the signed second moment above nine. -/
abbrev AllowedPower (n d : ℕ) := d = 1 ∨ (d = 2 ∧ n ≠ 0)

theorem signed_slice (s : Weight G) (H : Higher 3 n G) (b : ZMod 3)
    (d : ℕ) (hd : AllowedPower n d) :
    ∑ x, reduce (s.site x) *
      (if ((H.high x).val : ZMod 3) = b then nextDigit (H.high x).val ^ d else 0) = 0 := by
  simp_rw [select _ b d (hd.imp_right And.left), mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have lt : i < limit n := by
    have := mem_range.mp hi
    unfold limit
    unfold AllowedPower at hd
    split <;> omega
  have h := (vanishing s H i lt).2
  rw [coeff_eq] at h
  simp_rw [mul_left_comm (reduce _) (multiplier b d i), ← mul_sum]
  exact mul_eq_zero_of_right _ h

end Signed

end ConductorDescent.FortyFour
