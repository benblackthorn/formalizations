module

public import ConductorDescent.Further.AtFortyFour.Higher
public import ConductorDescent.Further.AtFortyFour.Fibres.Pascal

/-!
# Binomial tests for the sign characters

For the ninth roots the terms of degree six, eight and ten need
lower-degree corrections modulo nine. These corrections disappear
when both factors have vanishing lower coefficients modulo three.
-/

public section

namespace ConductorDescent.FortyFour

namespace Signed

/-- Reduce a residue modulo nine to its first ternary digit. -/
@[expose]
def reduce : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) _

/-- The binomial coefficient of degree `r` in `(1 + X)^x`, taken modulo nine. -/
@[expose]
def choose (r x : ℕ) : ZMod 9 := x.choose r

/-- The sign tests use indices below six at order nine and below nine at higher ternary orders. -/
@[expose]
def limit (n : ℕ) := if n = 0 then 6 else 9

/-- Weight of the degree-`i` correction to the degree-`2*r` test. Corrections occur only at
order nine. -/
@[expose]
def correction (n r i : ℕ) : ZMod 9 :=
  if n ≠ 0 then 0 else
    match r, i with
    | 3, 0 | 4, 2 | 5, 4 | 5, 0 => -1
    | 5, 1 => 1
    | _, _ => 0

/-- Three times the binomial coefficient of degree `2*r` plus the lower-degree corrections
modulo nine. -/
@[expose]
def formula (n r x : ℕ) : ZMod 9 :=
  3 * choose (2*r) x + ∑ i ∈ Finset.range r, correction n r i * choose i x

/-- Evaluate the corrected binomial test after reducing the exponent modulo the alphabet order. -/
@[expose]
def test (n r x : ℕ) : ZMod 9 := formula n r (x % 3^(n+2))

theorem three_mul (x : ZMod 9) : 3 * x = 0 ↔ reduce x = 0 := by
  revert x
  decide

theorem kill_product (x y : ZMod 9) (hx : reduce x = 0) (hy : reduce y = 0) : x*y = 0 := by
  revert x y
  decide

private theorem ninth (r x : ℕ) (hr : r < 6) (hx : x < 18) :
    test 0 r x = formula 0 r x := by
  have h : ∀ a : Fin 6, ∀ b : Fin 18, test 0 a b = formula 0 a b := by decide +kernel
  exact h ⟨r,hr⟩ ⟨x,hx⟩

private theorem accepts (r x : ℕ) (hr : r < 6) (hx : x < 3) :
    ∑ i : Fin 3, test 0 r (x + 3*i.val) = 0 := by
  have h : ∀ a : Fin 6, ∀ b : Fin 3, ∑ i : Fin 3,
      test 0 a (b.val + 3*i.val) = 0 := by decide +kernel
  exact h ⟨r,hr⟩ ⟨x,hx⟩

theorem test_formula {n r x : ℕ} (hr : r < limit n) (hx : x < 2*3^(n+2)) :
    test n r x = formula n r x := by
  by_cases e : n = 0
  · subst n
    exact ninth _ _ hr hx
  have h : 2*r < 3^(n+2) := by
    have lo := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ n+2 by omega)
    simp only [limit, ite_eq_right e] at hr
    omega
  simp only [test, formula, correction, e, ne_eq, not_false_eq_true, ite_true, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← sub_eq_zero, ← mul_sub, three_mul, map_sub, sub_eq_zero, choose, choose,
    map_natCast, map_natCast]
  exact (mod_pascal x h).symm

theorem order_test {n r : ℕ} (hr : r < limit n) {ζ : ℂ}
    (h : IsPrimitiveRoot ζ (3^(n+2))) {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (hz : ∑ i, ζ ^ v i = 0) : ∑ i, test n r (v i) = 0 := by
  by_cases e : n = 0
  · subst n
    refine transfer_prime_power Nat.prime_three h (test 0 r) ?_ ?_ v hz
    · intro i
      simp [test]
    exact fun x hx => accepts r x hr hx
  have small : 2*r < 2*3^(n+1) := by
    have lo := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ n+1 by omega)
    simp only [limit, ite_eq_right e] at hr
    omega
  simp only [test, formula, correction, e, ne_eq, not_false_eq_true, ite_true, zero_mul,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum, three_mul, map_sum, choose, map_natCast]
  exact all_moments h small (fun i => v i % 3^(n+2))
    (by simpa only [← pow_eq_pow_mod _ h.pow_eq_one] using hz)

end Signed

end ConductorDescent.FortyFour
