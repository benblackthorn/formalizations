module

public import ConductorDescent.Applications.SharedRows

/-!
# Intersecting the surviving assignments

Align the final copy of each group with the preceding ones
using left shifts. Requiring all aligned bits leaves exactly the
addresses that can pass each test separately.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open Triples (read)
open Progression (Coeffs)
open Unequal (Test)

/-- Intersect successive shifts of the assignment column. -/
@[expose]
def intersect (q a x : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => intersect q a x n &&& (x <<< (n * q))

/-- Intersect the r+1 tests at the last copy of each group. -/
@[expose]
def remaining (q r d keep x : ℕ) :=
  intersect q (copies (q * (r + 1)) (keep <<< (r * q)) d) x (r + 1)

variable {p q r n d : ℕ} {A X Z : ℕ → ℕ} {u v : Coeffs}

private theorem aligned {x a i : ℕ} (ha : a.testBit i = true)
    (h : ∀ j < n, j * q ≤ i ∧ x.testBit (i - j * q) = true) :
    (intersect q a x n).testBit i = true := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have hb := h n (by omega)
    rw [intersect, Nat.testBit_and, Nat.testBit_shiftLeft, ih (fun j hj => h j (by omega)),
      decide_eq_true hb.1, hb.2, Bool.true_and, Bool.true_and]

theorem common {x keep j : ℕ} (hp : p < q) (hb : keep.testBit p = true)
    (hj : j < 2 ^ d)
    (hh : ∀ i < r + 1, x.testBit (j * (q * (r + 1)) + (i * q + p)) = true) :
    remaining q r d keep x ≠ 0 := by
  let e := j * (q * (r + 1))
  suffices (remaining q r d keep x).testBit (e + (r * q + p)) = true by
    intro h
    rw [h, Nat.zero_testBit] at this
    contradiction
  apply aligned
  · rw [copy_bit (field_bound hp (Nat.lt_succ_self r)) hj, Nat.testBit_shiftLeft,
      decide_eq_true (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Bool.true_and, hb]
  intro k hk
  have hu : k * q ≤ r * q := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, ?_⟩
  have he : e + (r * q + p) - k * q = e + ((r - k) * q + p) := by
    rw [Nat.sub_mul]
    omega
  rw [he]
  exact hh _ (by omega)

theorem not_empty (hp : p < q) (h : Test (read A p) (read X p) (read Z p) u v n)
    {keep : ℕ} (hb : keep.testBit p = true) (r d : ℕ) (f : ℕ → ℕ) (L : ℕ → Lanes) :
    remaining q r d keep (decisions q (r + 1) d A X Z f L) ≠ 0 := by
  obtain ⟨j, hj, he⟩ := survives hp h (r + 1) d f L
  exact common hp hb hj he

end ConductorDescent.SharedSigns
