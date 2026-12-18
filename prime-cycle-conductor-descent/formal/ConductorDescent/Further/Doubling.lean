module

public import ConductorDescent.Statements.ComparisonMatrices
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# A family of comparison matrices

Two chains of doublings leave two variables. Their final comparisons give
rows (m, 1-m) and (t, m), where m = 2^d. For the sharp bound take t = m-1.
Taking t = 1 also gives the example with exponent nineteen at four slots.
-/

public section

namespace ConductorDescent.Further.Doubling

/-- Two final comparisons and one for each step in each doubling chain. -/
abbrev Index (d : ℕ) := Bool ⊕ Bool × Fin d

/-- Coordinate zero is the mark. The chain starts at coordinate one. -/
@[expose]
def slot (d j : ℕ) : Fin (d + 2) := ⟨min (j + 1) (d + 1), by omega⟩

/-- With the short second comparison we use x, otherwise the last
coordinate minus x. -/
@[expose]
def system (d : ℕ) (short : Bool) : Index d → Incidence (d + 2) × Incidence (d + 2)
  | .inl false => ((false, slot d d, 0), (true, slot d d, slot d 0))
  | .inl true =>
      (if short then (false, slot d 0, 0) else (false, slot d d, slot d 0),
       (true, 0, slot d d))
  | .inr (b, j) => ((b, slot d (j.val + 1), slot d j.val), (b, slot d j.val, 0))

/-- An enumeration of the comparisons is immaterial to the equations. -/
@[expose]
def matrix {d n : ℕ} (short : Bool) (e : Fin n ≃ Index d) : Comparisons (d + 2) n :=
  system d short ∘ e

/-- The second coefficient after eliminating the chains. -/
@[expose]
def coefficient (d : ℕ) (short : Bool) := if short then 1 else 2 ^ d - 1

/-- Determinant of the remaining two equations. -/
@[expose]
def determinant (d : ℕ) (short : Bool) : ℕ :=
  (2 ^ d) ^ 2 + (2 ^ d - 1) * coefficient d short

/-- Evaluation before elimination, in terms of the values along each chain. -/
@[expose]
def output {d : ℕ} (short : Bool) (u : Bool → ℕ → ℤ) : Index d → ℤ
  | .inl false => u false d - (u true d - u true 0)
  | .inl true => (if short then u false 0 else u false d - u false 0) + u true d
  | .inr (b, j) => u b (j.val + 1) - 2 * u b j.val

variable {d n : ℕ} {e : Fin n ≃ Index d} {short : Bool}

/-- Reading the equations as two chains is reversible. -/
theorem image_iff (y : Fin n → ℤ) :
    InComparisonImage (matrix short e) y ↔
    ∃ u, ∀ i, output short u i = y (e.symm i) := by
  constructor
  · rintro ⟨x, zero, eq⟩
    refine ⟨fun b j => x b (slot d j), fun i => ?_⟩
    specialize eq (e.symm i)
    simp only [matrix, Function.comp_apply, e.apply_symm_apply] at eq
    rcases i with (b | ⟨b, j⟩)
    · cases b <;> cases short <;> simp [output, system, incidenceValue, zero] at eq ⊢ <;> omega
    · simp [output, system, incidenceValue, zero] at eq ⊢
      omega
  rintro ⟨u, eq⟩
  let x (b : Bool) (i : Fin (d + 2)) := if i.val = 0 then 0 else u b (i.val - 1)
  have zero (b) : x b 0 = 0 := rfl
  have read (b j) (hj : j ≤ d) : x b (slot d j) = u b j := by
    simp [x, slot, min_eq_left (Nat.succ_le_succ hj)]
  refine ⟨x, zero, fun i => ?_⟩
  specialize eq (e i)
  rw [e.symm_apply_apply] at eq
  simp only [matrix, Function.comp_apply]
  generalize e i = k at eq ⊢
  rcases k with (b | ⟨b, j⟩)
  · cases b <;> cases short <;>
      simp [system, incidenceValue, zero, read _ _ le_rfl,
        read _ _ (Nat.zero_le _), output] at eq ⊢ <;>
      omega
  · simp [system, incidenceValue, zero, read _ _ j.isLt, read _ _ j.isLt.le, output] at eq ⊢
    omega

/-- Cast the determinant to integers without truncated subtractions. -/
theorem determinant_int (d : ℕ) (short : Bool) :
    (determinant d short : ℤ) =
      ((2 : ℤ) ^ d) ^ 2 + (2 ^ d - 1) * (if short then 1 else 2 ^ d - 1) := by
  have h : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  cases short <;> simp [determinant, coefficient, Nat.cast_sub h]

end ConductorDescent.Further.Doubling
