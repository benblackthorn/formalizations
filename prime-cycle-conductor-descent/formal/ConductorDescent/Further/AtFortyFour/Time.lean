module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Multiplication on the time group

A product gives all lags at once. Over the field of three or five elements,
ten iterations of Frobenius fix each coefficient and each element of an
abelian time group of order 44. A square can therefore vanish only at zero.
-/

public section

namespace ConductorDescent.FortyFour

open MonoidAlgebra

variable {G R : Type*} [Fintype G] [CommGroup G] [CommSemiring R]

/-- Place the value at each time site on its basis element in the group algebra. -/
@[expose]
noncomputable def direct (v : G → R) : MonoidAlgebra R G :=
  ∑ x, single x (v x)

/-- Place each value at the inverse site so multiplication by a direct row counts right lags. -/
@[expose]
noncomputable def back (v : G → R) : MonoidAlgebra R G :=
  ∑ x, single x⁻¹ (v x)

omit [CommGroup G] in
theorem read_direct (v : G → R) (t : G) : (direct v).coeff t = v t := by
  classical
  simp [direct, coeff_sum, Finsupp.single_apply]

theorem read_product (u v : G → R) (t : G) :
    (back u * direct v).coeff t = ∑ x, u x * v (x * t) := by
  rw [back, Finset.sum_mul, coeff_sum, sum_apply]
  simp only [coeff_single_mul_apply, inv_inv, read_direct]

omit [CommGroup G] in
theorem every_element (f : MonoidAlgebra R G) : direct f.coeff = f := by
  apply MonoidAlgebra.ext
  ext x
  exact read_direct f.coeff x

theorem read_convolution (f g : MonoidAlgebra R G) (t : G) :
    (f * g).coeff t = ∑ x, f.coeff x * g.coeff (x⁻¹ * t) := by
  conv_lhs => rw [← every_element f, direct, Finset.sum_mul, coeff_sum, sum_apply]
  simp only [coeff_single_mul_apply]

variable {p : ℕ}

private theorem coefficient_power (hp : p.Prime) (x : ZMod p) (n : ℕ) :
    x ^ (p ^ n) = x := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => rw [pow_zero, pow_one]
  | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

theorem square_zero (hp : p.Prime) (small : p = 3 ∨ p = 5) (size : Fintype.card G = 44)
    (f : MonoidAlgebra (ZMod p) G) (h : f ^ 2 = 0) : f = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (MonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have exp (x : G) : x ^ (p ^ 10) = x := by
    have cyc : x ^ 44 = 1 := size ▸ pow_card_eq_one
    have rem : p ^ 10 % 44 = 1 := by rcases small with rfl | rfl <;> decide
    rw [pow_eq_pow_mod _ cyc, rem, pow_one]
  have large : 2 ≤ p ^ 10 := by rcases small with rfl | rfl <;> decide
  have hf := pow_eq_zero_of_le large h
  rw [← iterateFrobenius_def, ← every_element f, direct, map_sum] at hf
  simp only [iterateFrobenius_def, single_pow, exp, coefficient_power hp] at hf
  exact (every_element f).symm.trans hf

end ConductorDescent.FortyFour
