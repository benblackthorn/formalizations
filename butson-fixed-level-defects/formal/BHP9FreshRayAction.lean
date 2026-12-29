module

public import BHP9FreshPairGate
public import BHP9FreshGridData

import Mathlib.Algebra.Group.Hom.Defs

public section

/- Exact centred fourth powers; no guessed phase, signature or inverse lift.
   The remaining test is on the original ordered, signed action entries. -/
namespace BHP9.Fresh.Scan.Gate
open Butson.TensorScale.Literal
open BHP9.Packing
open scoped Matrix

/-- Each entry equals the origin entry multiplied by the twisted crossed phase. -/
def CellsAtOrigin (A : Unit12 → Mat) : Prop :=
  ∀ (u : Unit12) (p q : Cell),
    A u p q = A u (0,0) (0,0) * tone ((u : ZMod 12) * Orbit.code p q)

theorem basic_diag (u : Unit12) : basic u (0,0) (0,0) * (6 : ℂ) = 1 := by
  have h := (ordered_iff (basic u) u).mpr rfl (0,0) (0,0)
  have zero : Orbit.code (0,0) (0,0) = 0 := by decide
  rw [mul_comm, h, zero, mul_zero]
  simpa using tone_nat 0

theorem basic_cells : CellsAtOrigin basic := by
  intro u p q
  rw [code_letter]
  change basic u p q = basic u (0,0) (0,0) * (6 * basic u p q)
  rw [← mul_assoc, basic_diag, one_mul]

theorem image_factor (h : CellsAtOrigin image) (u : Unit12) :
    image u = (image u (0,0) (0,0) * 6) • basic u := by
  apply Matrix.ext
  intro p q
  rw [h u p q, code_letter]
  change image u (0,0) (0,0) * (6 * basic u p q) =
    (image u (0,0) (0,0) * 6) * basic u p q
  rw [mul_assoc]

private theorem word_factor (h : CellsAtOrigin image) (xs : List Unit12) :
    ∃ c : ℂ, action H primitive powers balanced (word H primitive powers balanced xs) =
      c • original xs := by
  induction xs with
  | nil =>
    refine ⟨1, ?_⟩
    change action H primitive powers balanced 1 = (1 : ℂ) • (1 : Mat)
    rw [map_one, one_smul]
  | cons u xs ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(image u (0,0) (0,0) * 6) * c, ?_⟩
    change action H primitive powers balanced
      (liftLetter H primitive powers balanced u * word H primitive powers balanced xs) =
      ((image u (0,0) (0,0) * 6) * c) • (basic u * original xs)
    rw [map_mul, hc]
    change image u * (c • original xs) = _
    calc
      image u * (c • original xs) =
          ((image u (0,0) (0,0) * 6) • basic u) * (c • original xs) :=
        congrArg (fun X : Mat => X * (c • original xs)) (image_factor h u)
      _ = _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem push_cancel {X P Q : Mat} {c : ℂ}
    (left : LeftUnit X) (scaled : P = c • X) (right : P * Q = 1) (Y : Mat) :
    P * Y * Q = push X Y := by
  have rev : X * (c • Q) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← scaled, right]
  have adj : c • Q = Xᴴ := inverse_read left rev
  calc
    P * Y * Q = (X * Y) * (c • Q) := by
      rw [scaled, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    _ = push X Y := by rw [adj]; rfl

theorem fixed_ray (h : CellsAtOrigin image) (j : Grid.N) :
    rays H primitive powers balanced Grid.word Grid.station j =
      push (original (Grid.word j)) (active (basic (station (Grid.station j)))) := by
  let A := action H primitive powers balanced
  let u := station (Grid.station j)
  let g := (liftLetter H primitive powers balanced u)^4
  let x := word H primitive powers balanced (Grid.word j)
  have ag : A g = basic u ^ 4 := by
    change action H primitive powers balanced (liftLetter H primitive powers balanced u ^ 4) =
      basic u ^ 4
    rw [map_pow, lift_basic]
  have rg : A (g⁻¹) = (A g)ᴴ := by
    apply inverse_read
    · rw [ag]
      exact left_four (letter_left u)
    · rw [← map_mul]
      simp
  obtain ⟨c, hc⟩ := word_factor h (Grid.word j)
  have ax : A x = c • original (Grid.word j) := hc
  have right : A x * A (x⁻¹) = 1 := by rw [← map_mul]; simp
  change A x * (A g - A (g⁻¹)) * A (x⁻¹) = _
  rw [rg, ag]
  exact push_cancel (original_left (Grid.word j)) ax right (active (basic u))

end BHP9.Fresh.Scan.Gate
