module

public import ConductorDescent.Interval.SevenSites.Word
import Mathlib.Tactic.FinCases

/-!
# Writing seven digits in base five
-/

public section

namespace ConductorDescent.Interval.SevenSites

/-- Read the seven lowest base-five digits of n in increasing site order. -/
@[expose] def read (n : ℕ) : Word := fun i => ⟨n / 5 ^ i.val % 5, Nat.mod_lt _ (by decide)⟩

/-- Eight raised to the base-five digit at place value d. -/
@[expose] def place (n d : ℕ) : ℕ := 8 ^ (n / d % 5)

/-- Check the completed signed sum using the positive sites 1, 2 and 4. -/
@[expose] def fits (n : ℕ) : Bool :=
  1 + place n 5 + place n 25 + place n 625 ==
    place n 1 + place n 125 + place n 3125 + place n 15625

theorem fits_of_stock {n : ℕ} (h : stock base (read n) = 0) : fits n := by
  have e (i : Site) : (8 : ℤ) ^ (read n i).val = place n (5 ^ i.val) := by
    simp only [read, place, Nat.cast_pow, Nat.cast_ofNat]
  simp only [stock, seven, e] at h
  change 1 + (-1 * (place n 1 : ℤ) + 1 * (place n 5 : ℤ) + 1 * (place n 25 : ℤ) +
    -1 * (place n 125 : ℤ) + 1 * (place n 625 : ℤ) + -1 * (place n 3125 : ℤ) +
    -1 * (place n 15625 : ℤ)) = 0 at h
  simp only [one_mul, neg_one_mul] at h
  rw [fits, beq_iff_eq]
  omega

theorem indexed (u : Word) : ∃ n < 78125, read n = u := by
  have h0 : (u 0).val < 5 := (u 0).isLt
  have h1 : (u 1).val < 5 := (u 1).isLt
  have h2 : (u 2).val < 5 := (u 2).isLt
  have h3 : (u 3).val < 5 := (u 3).isLt
  have h4 : (u 4).val < 5 := (u 4).isLt
  have h5 : (u 5).val < 5 := (u 5).isLt
  have h6 : (u 6).val < 5 := (u 6).isLt
  refine ⟨(u 0).val + 5*(u 1).val + 25*(u 2).val + 125*(u 3).val +
    625*(u 4).val + 3125*(u 5).val + 15625*(u 6).val, by omega, ?_⟩
  funext i
  apply Fin.ext
  simp only [read]
  fin_cases i <;> norm_num <;> omega

end ConductorDescent.Interval.SevenSites
