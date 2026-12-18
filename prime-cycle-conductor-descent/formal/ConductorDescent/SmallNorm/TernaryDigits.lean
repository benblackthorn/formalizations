module

public import ConductorDescent.SmallNorm.TernaryDigest
public import ConductorDescent.SmallNorm.FibreDigits

/-!
# Ten fields of fourteen bits

At each lag there are eleven summands of at most six and an
offset of at most four. For this range of integers the quotient
upon division by seven is the quotient of 147 times the integer
upon division by 1024. The products fit in fourteen bits.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Ten.Fibre Finset

/-- The first five powers of two select one lag from each inverse pair. -/
@[expose]
def front (i : Fin 5) : Fin 10 := i.castAdd 5

/-- The last five lag indices, inverse to the corresponding first five. -/
@[expose]
def back (i : Fin 5) : Fin 10 := Fin.natAdd 5 i

theorem back_eq : ∀ i, back i = front i + 5 := by decide

theorem split_ten (f : Fin 10 → ℕ) :
    number 16384 f =
      number 16384 (f ∘ front) + (number 16384 (f ∘ back) <<< 70) := by
  rw [number, Fin.sum_univ_add (a := 5) (b := 5), Nat.shiftLeft_eq, number, number, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, back, Fin.val_natAdd, pow_add]
  rw [show (2 : ℕ) ^ 70 = 16384 ^ 5 by decide]
  ring

/-- One in every field. -/
@[expose]
def ones : ℕ := (2 ^ 140 - 1) / 16383

theorem ones_eq : ones = number 16384 (fun _ : Fin 10 => 1) := by decide +kernel

/-- Parallel reduction of ten nonnegative entries. -/
@[expose]
def reduce (x : ℕ) := x - 7 * (((147 * x) >>> 10) &&& (15 * ones))

private theorem mask (x : ℕ) (i : Fin 10) :
    (((x >>> 10) &&& (15 * ones)) / 16384 ^ i.val) % 16384 =
      (x / 16384 ^ i.val % 16384) / 1024 := by
  have scale : (15 * ones / 16384 ^ i.val) % 16384 = 15 := by
    rw [ones_eq, number_mul, read_number (fun _ => by decide)]
  rw [show 16384 ^ i.val = (2 : ℕ) ^ (14 * i.val) by rw [pow_mul]; rfl,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
  change (_ &&& _) % (2 ^ 14) = _
  rw [Nat.and_mod_two_pow]
  simp only [Nat.shiftRight_eq_div_pow, pow_mul, show (2 : ℕ) ^ 14 = 16384 from rfl, scale]
  rw [show 15 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 16384),
    Nat.div_div_eq_div_mul, mul_comm (2 ^ 10), ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_mul_right_div_self _ 1024 16).symm

theorem reduce_eq {v : Fin 10 → ℕ} (low : ∀ i, v i ≤ 70) :
    reduce (number 16384 v) = number 16384 (fun i => v i % 7) := by
  let x := 147 * number 16384 v
  have div : (x >>> 10) &&& (15 * ones) = number 16384 (fun i => v i / 7) := by
    have bound : ((x >>> 10) &&& (15 * ones)) < 16384 ^ 10 :=
      Nat.and_le_right.trans_lt (by decide)
    rw [← Nat.mod_eq_of_lt bound, ← number_read]
    apply congrArg (number 16384)
    funext i
    rw [mask]
    unfold x
    rw [number_mul, read_number (fun j => by have := low j; omega)]
    have := low i
    omega
  rw [reduce, div, number_mul, number_sub 16384 (fun i => Nat.mul_div_le _ _)]
  simp only [← Nat.mod_eq_sub_div_mul, mul_comm 7]

/-- Each entry is offset by three, besides the contribution of the mark. -/
@[expose]
def encode (x b : ℕ) := reduce (x + (b + 3) * ones)

theorem encode_eq {v : Fin 10 → ℕ} {b : ℕ} (low : ∀ i, v i ≤ 66) (hb : b ≤ 1) :
    encode (number 16384 v) b = number 16384 (fun i => digit ((v i : ZMod 7) + b)) := by
  rw [encode, ones_eq, number_mul, number_add, reduce_eq (fun i => by have := low i; omega)]
  apply congrArg (number 16384)
  funext i
  rw [digit, ← Nat.cast_add, show (3 : ZMod 7) = ((3 : ℕ) : ZMod 7) from rfl, ← Nat.cast_add,
    ZMod.val_natCast]
  simp [Nat.add_assoc]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
