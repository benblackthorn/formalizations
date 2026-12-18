module

public import ConductorDescent.Applications.CircleValues

/-!
# Reading individual coefficients after multiplication

Each product of three-bit counts is at most forty-nine.
Even all twenty-five such products fit in eleven places,
so the twenty-five twelve-bit fields represent an integer
strictly below the wraparound modulus.
-/

public section

namespace ConductorDescent.Pentagon.Circle

open Grid Binary


variable {f g : Digit 5 → ℕ}

theorem short (hf : ∀ x, f x < 8) (hg : ∀ x, g x < 8) (d : Digit 5) :
    overlap f g d < 2^11 := by
  have hh : overlap f g d ≤ ∑ _ : Digit 5, (49 : ℕ) :=
    Finset.sum_le_sum fun x _ =>
      Nat.mul_le_mul (Nat.le_of_lt_succ (hf x)) (Nat.le_of_lt_succ (hg (x-d)))
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hh
  exact hh.trans_lt (by decide)

private theorem small (hf : ∀ x, f x < 2^11) : encode f < modulus := by
  have hh : pack 12 (fun j => f j) 24 < 2^(24*12) :=
    pack_lt (by decide) (fun j _ => (hf j).trans (by decide))
  have he := Nat.add_lt_add_of_lt_of_le hh
    (Nat.mul_le_mul_left (2^(24*12)) (Nat.le_of_lt_succ (hf (24 : ℕ))))
  rw [encode, show 25 = 24+1 by decide, pack]
  exact he.trans_le (by decide +kernel)

theorem normalized (hf : ∀ x, f x < 8) (hg : ∀ x, g x < 8) :
    (encode f * encode (fun j => g (-j))) % modulus = encode (overlap f g) := by
  have he := congrArg ZMod.val (product f g)
  rw [ZMod.val_cast_of_lt (small (short hf hg)), ← Nat.cast_mul, ZMod.val_natCast] at he
  exact he.symm

theorem coefficient (hf : ∀ x, f x < 8) (hg : ∀ x, g x < 8) (d : Digit 5) :
    piece ((encode f * encode (fun j => g (-j))) % modulus) (d.val*12) 12 =
      overlap f g d := by
  rw [normalized hf hg, encode, piece_pack (by decide)
    (fun j _ => (short hf hg j).trans (by decide)) (ZMod.val_lt d), ZMod.natCast_zmod_val]

end ConductorDescent.Pentagon.Circle
