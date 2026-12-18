module

public import ConductorDescent.Applications.ArcFrame

/-!
# Circular products in an integer residue ring

Place the twenty-five counts in base 4,096. Reduction modulo
the twenty-fifth power of the base minus one implements
wraparound of the exponents.
-/

public section

namespace ConductorDescent.Pentagon.Circle

open Grid Binary


/-- Store one complete digit column. -/
@[expose]
def encode (f : Digit 5 → ℕ) := pack 12 (fun j => f j) 25

/-- Product coefficient indexed by the digit difference. -/
@[expose]
def overlap (f g : Digit 5 → ℕ) (d : Digit 5) := ∑ x, f x * g (x-d)

/-- Reduction for wraparound in the twenty-five fields. -/
@[expose]
def modulus := (2^12)^25-1

private abbrev R := ZMod modulus

private theorem cycle : ((2 : R)^12)^25 = 1 := by
  rw [← pow_mul]
  calc
    (2 : R)^(12*25) = ↑(modulus+1) := by
      rw [show modulus+1 = (2^12)^25 by decide +kernel, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, pow_mul]
    _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

private theorem combine (x y : Digit 5) :
    ((2 : R)^12)^(x+y).val = ((2 : R)^12)^x.val * ((2 : R)^12)^y.val := by
  rw [ZMod.val_add, ← pow_add]
  have he (n : ℕ) : ((2 : R)^12)^(n%25) = ((2 : R)^12)^n := by
    calc
      _ = ((2 : R)^12)^(n%25 + 25*(n/25)) := by
        rw [pow_add, pow_mul ((2 : R)^12) 25, cycle, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  exact he _

private theorem expanded (f : Digit 5 → ℕ) :
    (encode f : R) = ∑ j, (f j : R)*((2 : R)^12)^j.val := by
  have h (n : ℕ) : (pack 12 (fun j => f j) n : R) =
      ∑ j ∈ Finset.range n, (f j : R) * ((2 : R)^12)^j := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        ih, Nat.mul_comm n 12, pow_mul, mul_comm _ (f (n : Digit 5) : R)]
  rw [encode, h, cyclic_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

theorem product (f g : Digit 5 → ℕ) :
    (encode (overlap f g) : ZMod modulus) =
      encode f * (encode (fun x => g (-x)) : ZMod modulus) := by
  rw [expanded, expanded, expanded]
  simp only [overlap, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (f x : R) * g (x-(x+y)) * ((2 : R)^12)^(x+y).val = _
  rw [combine, show x-(x+y) = -y by simp]
  ring

end ConductorDescent.Pentagon.Circle
