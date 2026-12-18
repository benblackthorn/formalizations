module

public import ConductorDescent.Interval.Patterns
import ConductorDescent.Interval.Laurent
import ConductorDescent.Interval.ParityCuts
import ConductorDescent.Interval.Weights
import ConductorDescent.Interval.Test

/-!
# One coefficient suffices for the two-level pattern

Right translation at the inverse lag interchanges the endpoints of each
product. The two corrections occur at height difference zero, so the same
involution works with the corrected lists.
-/

public section

namespace ConductorDescent.Interval

open Finset

universe u

variable {G : Type u} [Group G] {p : ℕ} {P : OrderedRows G}
  {U : SiteHeights G} {a b : Fin 3 → ℤ}

private theorem inverse_term (A : G → ℂ) (u : G → ℤ) (x t : G) :
    (if u x - u (x*t) = -1 then A x * star (A (x*t)) else 0) =
      star (if u (x*t) - u (x*t*t⁻¹) = 1 then A (x*t) * star (A (x*t*t⁻¹)) else 0) := by
  rw [mul_inv_cancel_right]
  have eq : u x - u (x*t) = -1 ↔ u (x*t) - u x = 1 := by omega
  simp only [eq]
  split <;> simp [mul_comm]

variable [Fintype G]

private theorem inverse_sum (P : OrderedRows G) (U : SiteHeights G) (t : G) :
    (∑ i with heightDifference U t i = -1, correctedList P.1 P.2 t i) =
      star (∑ i with heightDifference U t⁻¹ i = 1, correctedList P.1 P.2 t⁻¹ i) := by
  let shift := Equiv.optionCongr (Equiv.mulRight t)
  rw [sum_filter, sum_filter, star_sum]
  refine Fintype.sum_equiv (shift.sumCongr shift) _ _ ?_
  rintro ((_ | x) | (_ | x))
  · simp [heightDifference, shift]
  · exact inverse_term P.1 U.1 x t
  · simp [heightDifference, shift]
  · exact inverse_term P.2 U.2 x t

omit [Fintype G] in
private theorem bound (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (pat : HeightPattern a b) (t : G) (i : Option G ⊕ Option G) :
    heightDifference U t i ∈ Set.Icc (-1) 1 := by
  rcases i with (_ | x) | (_ | x)
  · exact (by decide : (0 : ℤ) ∈ Set.Icc (-1) 1)
  · exact site_span l pat.1 x (x*t)
  · exact (by decide : (0 : ℤ) ∈ Set.Icc (-1) 1)
  · exact site_span r pat.2 x (x*t)

/-- For two-level rows the single count test gives every nonconstant
coefficient. This implication holds for any alphabet order above one. -/
theorem preserves_of_one (lo : 1 < p)
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b) (pat : HeightPattern a b)
    (test : ∀ t : G, t ≠ 1 → ∀ w ∈ roots p, ∀ v ∈ roots p,
      heightCount P U t 1 w = heightCount P U t 1 v) : PreservesPooledLags P U := by
  have clear (t : G) (ht : t ≠ 1) :
      ∑ i with heightDifference U t i = 1, correctedList P.1 P.2 t i = 0 := by
    apply uniform_sum lo _ (corrected_row (P := P) (letters_of_cycles l) (letters_of_cycles r) t)
    simpa only [filter_filter, heightCount] using test t ht
  apply preserves_nonzero.mpr
  intro t ht d hd
  by_cases pos : d = 1
  · exact pos.symm ▸ clear t ht
  by_cases neg : d = -1
  · rw [neg, inverse_sum, clear _ (inv_ne_one.mpr ht), star_zero]
  refine sum_eq_zero fun i hi => False.elim ?_
  obtain ⟨low, high⟩ := bound l r pat t i
  have := (mem_filter.mp hi).2
  omega

end ConductorDescent.Interval
