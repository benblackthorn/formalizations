module

public import ConductorDescent.Interval.FifteenLabels
public import ConductorDescent.Interval.MixedRows
import ConductorDescent.Interval.Eight
import ConductorDescent.Boundary.Roots

/-!
# Coordinates of a fifteenth root

An exponent splits uniquely into a ternary coordinate and a fifth-root
coordinate. Both coordinates subtract at a lag. The primary projection
at three keeps exactly the first coordinate.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Boundary

variable {ξ : ℂ}

/-- Use ξ to the fifth power and ξ to the sixth power as generators. -/
@[expose]
noncomputable def letter (ξ : ℂ) (a : Fin 3) (b : Fin 5) : ℂ :=
  ξ ^ (5 * a.val + 6 * b.val)

/-- Read a pair of coordinate words on a cyclic group of order eight. -/
@[expose]
noncomputable def decode (ξ : ℂ) (W : Ternary.Word) (U : Labels) : Mixed.Row :=
  fun x => letter ξ (W x.toAdd) (U x.toAdd)

theorem letter_root (h : IsPrimitiveRoot ξ 15) (a : Fin 3) (b : Fin 5) :
    letter ξ a b ∈ roots 15 := letter_pow h.pow_eq_one

theorem first_coordinate (h : IsPrimitiveRoot ξ 15) (a : Fin 3) (b : Fin 5) :
    letter ξ a b ^ 10 = (ξ ^ 5) ^ a.val := by
  have test : ∀ (i : Fin 3) (j : Fin 5),
      (5 * i.val + 6 * j.val) * 10 ≡ 5 * i.val [MOD 15] := by decide
  rw [letter, ← pow_mul, ← pow_mul]
  exact pow_eq_pow_of_modEq (test a b) h.pow_eq_one

theorem second_coordinate (h : IsPrimitiveRoot ξ 15) (a : Fin 3) (b : Fin 5) :
    letter ξ a b ^ 6 = (ξ ^ 6) ^ b.val := by
  have test : ∀ (i : Fin 3) (j : Fin 5),
      (5 * i.val + 6 * j.val) * 6 ≡ 6 * j.val [MOD 15] := by decide
  rw [letter, ← pow_mul, ← pow_mul]
  exact pow_eq_pow_of_modEq (test a b) h.pow_eq_one

private theorem coordinates (h : IsPrimitiveRoot ξ 15) {z : ℂ} (hz : z ∈ roots 15) :
    ∃ a b, z = letter ξ a b := by
  have test : ∀ e : Fin 15, ∃ a : Fin 3, ∃ b : Fin 5,
      e.val ≡ 5 * a.val + 6 * b.val [MOD 15] := by decide +kernel
  obtain ⟨e, he, rfl⟩ := h.eq_pow_of_pow_eq_one hz
  obtain ⟨a, b, eq⟩ := test ⟨e, he⟩
  exact ⟨a, b, pow_eq_pow_of_modEq eq h.pow_eq_one⟩

theorem decode_row (h : IsPrimitiveRoot ξ 15) {A : Mixed.Row} (row : IsRow 15 A) :
    ∃ W U, A = decode ξ W U := by
  choose W U eq using fun x : Fin 8 => coordinates h (row (Multiplicative.ofAdd x))
  exact ⟨W, U, funext fun x => eq x.toAdd⟩

theorem decode_project (h : IsPrimitiveRoot ξ 15) (W : Ternary.Word) (U : Labels) :
    primaryProjection 15 3 ∘ decode ξ W U = Ternary.row (ξ ^ 5) W := by
  funext x
  rw [Function.comp_apply, decode, Eight.project_fifteen (by decide) (dvd_refl 15)
    (letter_root h _ _)]
  exact first_coordinate h _ _

/-- The given ternary word, when already known, fixes the first coordinate
of every site. -/
theorem decode_above (h : IsPrimitiveRoot ξ 15) {A : Mixed.Row} {W : Ternary.Word}
    (row : IsRow 15 A) (proj : primaryProjection 15 3 ∘ A = Ternary.row (ξ ^ 5) W) :
    ∃ U, A = decode ξ W U := by
  obtain ⟨V, U, rfl⟩ := decode_row h row
  rw [decode_project h] at proj
  have ht : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
  have eq : V = W := funext fun x =>
    Fin.ext (ht.pow_inj (Fin.isLt _) (Fin.isLt _) (congrFun proj (Multiplicative.ofAdd x)))
  exact ⟨U, by rw [eq]⟩

theorem decode_plain (ξ : ℂ) (W : Ternary.Word) :
    decode ξ W 0 = Ternary.row (ξ ^ 5) W := by
  funext x
  change ξ ^ (5 * (W x.toAdd).val + 6 * 0) = (ξ ^ 5) ^ (W x.toAdd).val
  rw [mul_zero, add_zero, pow_mul]

theorem decode_mixed (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4) :
    decode ξ Ternary.repeated (mixed b j) = Mixed.base ξ b j := by
  have test : ∀ x : Fin 8,
      5 * (Ternary.repeated x).val + 6 * (mixed b j x).val ≡
        (Mixed.code b j x).val [MOD 15] := by
    revert b j
    decide +kernel
  exact funext fun x => pow_eq_pow_of_modEq (test x.toAdd) h.pow_eq_one

/-- Taking a ratio subtracts both coordinates. -/
theorem letter_product (h : IsPrimitiveRoot ξ 15) (a c : Fin 3) (b d : Fin 5) :
    letter ξ a b * star (letter ξ c d) = letter ξ (a - c) (b - d) := by
  have test : ∀ (a c : Fin 3) (b d : Fin 5), 5 * a.val + 6 * b.val ≡
      5 * (a - c).val + 6 * (b - d).val + (5 * c.val + 6 * d.val) [MOD 15] := by
    decide +kernel
  have right := letter_root h c d
  rw [star_eq_inv (by decide : 15 ≠ 0) right, ← div_eq_mul_inv,
    div_eq_iff (letter_ne_zero (by decide : 15 ≠ 0) right)]
  unfold letter
  rw [← pow_add]
  exact pow_eq_pow_of_modEq (test a c b d) h.pow_eq_one

theorem decode_completed (ξ : ℂ) (W : Ternary.Word) (U : Labels) (x : Option (CyclicTime 8)) :
    completedRow (decode ξ W U) x = letter ξ (Eight.completed W x) (Eight.completed U x) := by
  cases x
  · exact (pow_zero ξ).symm
  · rfl

theorem decode_corrected (h : IsPrimitiveRoot ξ 15) (W V : Ternary.Word) (U Z : Labels)
    (t : CyclicTime 8) (x : Option (CyclicTime 8) ⊕ Option (CyclicTime 8)) :
    correctedList (decode ξ W U) (decode ξ V Z) t x =
      letter ξ (Eight.corrected W V t x) (Eight.corrected U Z t x) := by
  rcases x with (_ | x) | (_ | x)
  · exact (pow_zero ξ).symm
  · exact letter_product h _ _ _ _
  · exact (pow_zero ξ).symm
  · exact letter_product h _ _ _ _

end ConductorDescent.Interval.Fifteen
