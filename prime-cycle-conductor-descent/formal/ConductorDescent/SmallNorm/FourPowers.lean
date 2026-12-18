module

public import ConductorDescent.SmallNorm.EqualPowers
import Mathlib.Tactic.LinearCombination

/-!
# Equal sums of two and four letters

The second and fourth powers preserve equal sums over an odd
alphabet. If two terms can be replaced by four then the first,
third and fourth elementary symmetric functions of those four
satisfy e₁ e₃ = e₄. On the unit circle this forces modulus one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k : ℕ} {X Y : Multiset ℂ}

private theorem power_two (ho : Odd k) (l : AllLetters k X) (r : AllLetters k Y)
    (same : X.sum = Y.sum) : (X.map (· ^ 2)).sum = (Y.map (· ^ 2)).sum :=
  equal_powers ho.pos l r same (Nat.coprime_two_left.mpr ho)

theorem vanishing_length (ho : Odd k) (l : AllLetters k X) (zero : X.sum = 0) :
    X.card = 0 ∨ 3 ≤ X.card := by
  by_contra! h
  rcases (show X.card = 1 ∨ X.card = 2 by omega) with one | two
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp one
    exact letter_ne_zero ho.pos.ne' (l x (by simp)) (by simpa using zero)
  have sq := power_two ho l (Y := 0) (by simp [AllLetters]) (by simpa using zero)
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp two
  have nz := mul_ne_zero (letter_ne_zero ho.pos.ne' (l x (by simp)))
    (letter_ne_zero ho.pos.ne' (l y (by simp)))
  simp at zero sq
  exact nz (by linear_combination (x + y) / 2 * zero - sq / 2)

private theorem triple (x y z : ℂ) (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (zero : x * y + y * z + z * x = 0) : x⁻¹ + (y⁻¹ + z⁻¹) = 0 := by
  field_simp
  linear_combination zero

/-- An odd-order root cannot be a sum of two or three odd-order roots. -/
theorem singleton_length (ho : Odd k) (l : AllLetters k X) (r : AllLetters k Y)
    (same : X.sum = Y.sum) (one : X.card = 1) : Y.card = 1 ∨ 4 ≤ Y.card := by
  have sq := power_two ho l r same
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp one
  have nz := letter_ne_zero ho.pos.ne' (l a (by simp))
  have ne : Y.sum ≠ 0 := by rwa [← same, Multiset.sum_singleton]
  have pos := Multiset.card_pos.mpr (show Y ≠ 0 from fun h => ne (by rw [h]; simp))
  by_contra! bad
  rcases (show Y.card = 2 ∨ Y.card = 3 by omega) with two | three
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp two
    have n := mul_ne_zero (letter_ne_zero ho.pos.ne' (r x (by simp)))
      (letter_ne_zero ho.pos.ne' (r y (by simp)))
    simp at same sq
    exact n (by linear_combination -(a + x + y) / 2 * same + sq / 2)
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp three
  have hx := r x (by simp)
  have hy := r y (by simp)
  have hz := r z (by simp)
  simp at same sq ne
  apply ne
  apply star_injective
  rw [star_zero, star_add, star_add, star_eq_inv ho.pos.ne' hx, star_eq_inv ho.pos.ne' hy,
    star_eq_inv ho.pos.ne' hz]
  apply triple _ _ _ (letter_ne_zero ho.pos.ne' hx) (letter_ne_zero ho.pos.ne' hy)
    (letter_ne_zero ho.pos.ne' hz)
  linear_combination -(a + x + y + z) / 2 * same + sq / 2

private def excess (X : Multiset ℂ) : ℂ :=
  (X.sum ^ 2 - (X.map (· ^ 2)).sum) ^ 2 -
    2 * ((X.map (· ^ 2)).sum ^ 2 - (X.map (· ^ 4)).sum)

private theorem excess_zero (ho : Odd k) (l : AllLetters k X) (r : AllLetters k Y)
    (same : X.sum = Y.sum) (two : X.card = 2) : excess Y = 0 := by
  have sq := power_two ho l r same
  have fourth := equal_powers ho.pos l r same
    ((Nat.coprime_two_left.mpr ho).pow_left 2)
  change (X.map (· ^ 4)).sum = (Y.map (· ^ 4)).sum at fourth
  rw [excess, ← same, ← sq, ← fourth]
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp two
  simp
  ring

private theorem excess_four (x y z w : ℂ) :
    excess {x, y, z, w} =
      8 * ((x + (y + (z + w))) * (x*y*z + x*y*w + x*z*w + y*z*w) - x*y*z*w) := by
  simp [excess]
  ring

private theorem four (x y z w : ℂ) (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (nw : w ≠ 0)
    (eq : excess {x, y, z, w} = 0) :
    (x + (y + (z + w))) * (x⁻¹ + (y⁻¹ + (z⁻¹ + w⁻¹))) = 1 := by
  rw [excess_four] at eq
  field_simp
  linear_combination eq / 8

/-- A sum of two letters that can also be expressed with four has modulus one. -/
theorem double_four (ho : Odd k) (l : AllLetters k X) (r : AllLetters k Y)
    (same : X.sum = Y.sum) (two : X.card = 2) (len : Y.card = 4) :
    X.sum * star X.sum = 1 := by
  have eq := excess_zero ho l r same two
  rw [same]
  obtain ⟨x, y, z, w, rfl⟩ := Multiset.card_eq_four.mp len
  have unit : (x + (y + (z + w))) * star (x + (y + (z + w))) = 1 := by
    have hx := r x (by simp)
    have hy := r y (by simp)
    have hz := r z (by simp)
    have hw := r w (by simp)
    rw [star_add, star_add, star_add, star_eq_inv ho.pos.ne' hx, star_eq_inv ho.pos.ne' hy,
      star_eq_inv ho.pos.ne' hz, star_eq_inv ho.pos.ne' hw]
    exact four _ _ _ _ (letter_ne_zero ho.pos.ne' hx) (letter_ne_zero ho.pos.ne' hy)
      (letter_ne_zero ho.pos.ne' hz) (letter_ne_zero ho.pos.ne' hw) eq
  simpa using unit

/-- A common sum with two terms and with three or four terms
has modulus at most one. -/
theorem double_bound (ho : Odd k) (l : AllLetters k X) (r : AllLetters k Y)
    (same : X.sum = Y.sum) (two : X.card = 2) (more : 3 ≤ Y.card) (cap : Y.card ≤ 4) :
    ‖X.sum‖ ≤ 1 := by
  rw [same]
  rcases (show Y.card = 3 ∨ Y.card = 4 by omega) with len | len
  · have eq := excess_zero ho l r same two
    obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp len
    have e : excess {x, y, z, 0} = 0 := by simpa [excess] using eq
    have nz := mul_ne_zero (mul_ne_zero (letter_ne_zero ho.pos.ne' (r x (by simp)))
      (letter_ne_zero ho.pos.ne' (r y (by simp)))) (letter_ne_zero ho.pos.ne' (r z (by simp)))
    rw [excess_four] at e
    have van : x + (y + z) = 0 := by
      apply (mul_eq_zero.mp (show (x + (y + z)) * (x*y*z) = 0 by
        linear_combination e / 8)).resolve_right nz
    simp [van]
  rw [← same]
  have norm := congrArg norm (double_four ho l r same two len)
  rw [norm_mul, norm_star, norm_one] at norm
  nlinarith

end ConductorDescent.SmallNorm
