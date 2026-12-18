module

public import ConductorDescent.SmallNorm.TernaryDigits

/-!
# Evaluating a packed profile at the inverse square

The ten exponents of the inverse square come in equal pairs.
Add the two halves and send their five digits to positions
zero, eight, six, four and two in that order.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Ten.Fibre Finset

variable {f : Fin 10 → ℕ}

/-- Add the low and high five-digit halves of a packed profile. -/
@[expose]
def folded (x : ℕ) := x % (2 ^ 70) + (x >>> 70)

/-- Digit at a zero-based position in base 2¹⁴. -/
@[expose]
def component (x j : ℕ) := (x >>> (14 * j)) % 16384

/-- Place five coefficients at radix exponents 0, 8, 6, 4 and 2 in that order. -/
@[expose]
def expanded (f : Fin 5 → ℕ) :=
  let term := fun i => 16384 ^ (8 * (front i).val % 10) * f i
  term 0 + term 1 + term 2 + term 3 + term 4

/-- Fold opposite halves and evaluate at the eighth power of the radix. -/
@[expose]
def twist (x : ℕ) := expanded (fun i => component (folded x) i.val)

private theorem expanded_eq (f : Fin 5 → ℕ) :
    expanded f = ∑ i : Fin 5, 16384 ^ (8 * (front i).val % 10) * f i := by
  rw [Fin.sum_univ_five]
  rfl

theorem folded_number (small : ∀ i, f i < 7) :
    folded (number 16384 f) =
      number 16384 (fun i => f (front i) + f (back i)) := by
  have low : number 16384 (f ∘ front) < 2 ^ 70 :=
    number_lt (b := 16384) fun i => (small _).trans (by decide)
  rw [folded, split_ten, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt low, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt low,
    zero_add, number_add]
  rfl

theorem component_folded (small : ∀ i, f i < 7) (j : ℕ) (hj : j < 5) :
    component (folded (number 16384 f)) j =
      f (front ⟨j, hj⟩) + f (back ⟨j, hj⟩) := by
  rw [component, folded_number small, Nat.shiftRight_eq_div_pow, pow_mul]
  exact read_number (b := 16384) (f := fun i => f (front i) + f (back i))
    (fun i => by have := small (front i); have := small (back i); omega) ⟨j, hj⟩

/-- Coefficients evaluated with exponents reduced modulo ten. -/
@[expose]
def atPower (f : Fin 10 → ℕ) (k : ℕ) :=
  ∑ i : Fin 10, 16384 ^ ((k * i.val) % 10) * f i

theorem atPower_one (f : Fin 10 → ℕ) : atPower f 1 = number 16384 f := by
  simp only [atPower, number, one_mul, Nat.mod_eq_of_lt (Fin.isLt _)]


theorem twist_number (small : ∀ i, f i < 7) :
    twist (number 16384 f) = atPower f 8 := by
  rw [twist, expanded_eq, atPower, Fin.sum_univ_add (a := 5) (b := 5), ← sum_add_distrib]
  have eq : ∀ i : Fin 5, (8 * (back i).val) % 10 = (8 * (front i).val) % 10 := by decide
  refine sum_congr rfl fun i _ => ?_
  rw [component_folded small i.val i.isLt, mul_add]
  exact congrArg (16384 ^ (8 * (front i).val % 10) * f (front i) + ·)
    (congrArg (fun n => 16384 ^ n * f (back i)) (eq i).symm)

theorem atPower_cast (f : Fin 10 → ℕ) (k : ℕ) :
    (atPower f k : Residue) = ∑ i, (radix ^ k) ^ i.val * (f i : Residue) := by
  rw [atPower, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, Nat.cast_pow, show ((16384 : ℕ) : Residue) = radix from rfl, ← pow_mul,
    ← pow_eq_pow_mod (k * i.val) radix_ten]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
