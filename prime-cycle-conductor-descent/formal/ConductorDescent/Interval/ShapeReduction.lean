module

public import ConductorDescent.Interval.ShapeSix

/-!
# Failure of the integral lift forces three paired coordinates

First choose one nonzero place. If it and any second nonzero place
covered all magnitudes, the two-coordinate determinant would lift.
The third magnitude accounts for all remaining slots, and every
coordinate must then be annihilated by one prime at most 31.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p : ℕ} {f : Place → Label k}

private theorem outside (lo : 11 ≤ k.minFac) (lift : ∀ i, ∃ t, p • t = f i)
    (bad : ¬ Spanned p f) {i j : Place} (a : f i ≠ 0) (b : f j ≠ 0) :
    ∃ l, f l ≠ 0 ∧ ¬ Same (f i) (f l) ∧ ¬ Same (f j) (f l) := by
  by_contra! cover
  let x := ![f i, f j]
  apply bad
  have h : Cover x f := by
    intro t
    by_cases nz : f t = 0
    · exact Or.inl nz
    by_cases u : Same (f i) (f t)
    · exact Or.inr ⟨0, u.symm⟩
    exact Or.inr ⟨1, (cover t nz u).symm⟩
  apply h.two lo
  · intro t
    rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
    · exact a
    exact b
  intro t
  rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
  · exact lift i
  exact lift j

theorem reduction (lo : 11 ≤ k.minFac) (lift : ∀ i, ∃ t, p • t = f i)
    (many : ∀ i, f i ≠ 0 → 2 ≤ (places f (f i)).card)
    (active : ∃ i, f i ≠ 0) (bad : ¬ Spanned p f) :
    Paired f ∧ ∃ q, Nat.Prime q ∧ k.minFac ≤ q ∧ q ≤ 31 ∧ ∀ i, q • f i = 0 := by
  obtain ⟨i, a⟩ := active
  obtain ⟨j, b, ab, _⟩ := outside lo lift bad a a
  obtain ⟨l, c, ac, bc⟩ := outside lo lift bad a b
  obtain ⟨h, cover⟩ := six ab ac bc a b c (many i a) (many j b) (many l c)
  have all := cover.prime lo (fun t => by
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl
    · exact a
    · exact b
    exact c) (p := p) (fun t => by
      rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl
      · exact lift i
      · exact lift j
      exact lift l) bad
  obtain ⟨q, qp, least, hi, killed⟩ := all
  refine ⟨h, q, qp, least, hi, fun t => ?_⟩
  rcases cover t with zero | ⟨u, eq | eq⟩
  · rw [zero, smul_zero]
  · rw [eq, killed]
  rw [eq, smul_neg, killed, neg_zero]

end ConductorDescent.Interval.Shape
