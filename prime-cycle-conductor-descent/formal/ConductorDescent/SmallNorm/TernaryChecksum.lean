module

public import ConductorDescent.SmallNorm.TernaryTwist

/-!
# Computing the cubic expression

The fixed offsets are subtracted after evaluation, adding one
copy of the modulus to keep the two subtractions nonnegative.
The result is the least nonnegative representative of the
rotation invariant.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Ten.Fibre Finset

instance modulus_ne : NeZero modulus := ⟨by decide⟩

/-- Subtract a fixed offset before passing to residues. -/
@[expose]
def offset (x c : ℕ) := x + modulus - c

/-- Evaluate, centre and take the least nonnegative representative. -/
@[expose]
def checksum (x : ℕ) :=
  (offset x (3 * ones) ^ 2 * offset (twist x) (twist (3 * ones))) % modulus

theorem threes : 3 * ones = number 16384 (fun _ : Fin 10 => 3) := by
  rw [ones_eq, number_mul]

theorem offset_cast (x c : ℕ) (h : c ≤ modulus) :
    (offset x c : Residue) = (x : Residue) - c := by
  rw [offset, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem centred (P : Profile) (k : ℕ) :
    (atPower (digit ∘ P) k : Residue) - atPower (fun _ => 3) k = evaluate P k := by
  rw [atPower_cast, atPower_cast, ← sum_sub_distrib, evaluate]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  rfl

theorem checksum_eq (P : Profile) :
    checksum (number 16384 (digit ∘ P)) = (invariant P).val := by
  have low : ∀ i, (digit ∘ P) i < 7 := fun i => ZMod.val_lt (P i + 3)
  have a : 3 * ones ≤ modulus := by decide
  have b : twist (3 * ones) ≤ modulus := by decide +kernel
  rw [checksum, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, offset_cast _ _ a,
    offset_cast _ _ b, threes, twist_number low, twist_number (fun _ => by decide),
    ← atPower_one, ← atPower_one, centred, centred, invariant]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
