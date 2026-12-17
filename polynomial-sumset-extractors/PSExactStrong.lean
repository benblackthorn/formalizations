module

public import PolynomialSums
import PSRare

/-! Exact strong programs and splitting of the unmasked sum table. -/

public section
namespace PolynomialSums

/-- A small exact strong program forces a split, so the rectangle bound with
zero mask gives the same failure exponent for exact computation. -/
theorem exact_strong_of_rectangle (rect : ∀ d : ℕ, 2 ≤ d → RectangleTail d)
    (prog : StrongProgramLower) : ExactStrongTail := by
  intro d hd
  obtain ⟨C, hC, tail⟩ := rect d hd
  refine ⟨C, hC, ?_⟩
  intro n k q hk hkn hn hq
  have hsplit := tail n k q hk (by omega) hn hq 0
  simp only [Pi.zero_apply, add_zero] at hsplit
  refine rare_of_imp hsplit ?_ le_rfl
  rintro f ⟨s, P, strong, computes, small⟩
  by_contra noSplit
  exact (prog n k (eval f) hk hkn noSplit s P strong computes).not_ge small

end PolynomialSums
