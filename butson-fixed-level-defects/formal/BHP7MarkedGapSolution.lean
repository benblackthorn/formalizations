module

public import BHP7MarkedGapStatement
import BHP7QuadraticComparison

public section

namespace BHP7Quadratic.MarkedGap.Solution

private theorem arithmetic (m : ℕ) :
    (6*m)^2 = 12 * ((10*m^2 - 7*m + 1) - (7*m^2 - 7*m + 1)) := by
  have cancel (a b c : ℕ) : (a+b+c-c+1) - (b+c-c+1) = a := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_sub_cancel]
  cases m with
  | zero => decide
  | succ n =>
    change (6*(n+1))^2 = 12 * ((10*(n+1)^2 - 7*(n+1) + 1) -
      (7*(n+1)^2 - 7*(n+1) + 1))
    have large : 10*(n+1)^2 = 3*(n+1)^2 + 7*n*(n+1) + 7*(n+1) := by ring
    have small : 7*(n+1)^2 = 7*n*(n+1) + 7*(n+1) := by ring
    rw [large, small, cancel]
    ring

theorem transfer {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {a : Axis m}
    (h : BHP7Quadratic.conclusion K a) : conclusionAt K a := by
  dsimp only [BHP7Quadratic.conclusion, conclusionAt] at h ⊢
  obtain ⟨least, size, re, rat, _⟩ := h
  refine ⟨least, size, re, rat, ?_⟩
  rw [size, re, rat]
  exact arithmetic m

theorem answer : claim := by
  have both := BHP7Quadratic.comparison
  constructor
  · intro m hm K hk
    exact transfer (both.1 m hm K hk)
  · intro r
    obtain ⟨K, hk, h⟩ := both.2 r
    exact ⟨K, hk, transfer h⟩

end BHP7Quadratic.MarkedGap.Solution
