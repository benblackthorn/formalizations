module

public import ConductorDescent.SmallNorm.ThirdPower
import ConductorDescent.Interval.SevenCompletion

/-!
# Fifth-power agreement counts for the fifteenth roots

A triangle contributes one base occurrence, a pentagon five or
none. One pentagon alone outside the base cannot occur, by the
product. At length twenty-two this leaves two possible counts,
and likewise at length twenty-four once the base contains at
least five terms.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary ConductorDescent.Interval

variable {X : Multiset ℂ}

private theorem split_counts (split : Cycles 15 X) :
    ∃ t p e : ℕ, X.card = 3 * t + 5 * p ∧ powerCount 5 1 X = t + 5 * e ∧
      e ≤ p ∧ (e = p → X.prod ^ 5 = 1) ∧ (e + 1 = p → X.prod ^ 5 ≠ 1) := by
  apply ThirdPower.identity.counts
  apply restrict_three_five split
  intro q qp qd
  rcases qp.dvd_mul.mp (show q ∣ 3 * 5 from qd) with three | five
  · exact .inl ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp three)
  exact .inr ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp five)

theorem counts (letters : AllLetters 15 X) (zero : X.sum = 0) (prod : X.prod = 1)
    (size : X.card = 24) (many : 5 ≤ powerCount 5 1 X) :
    powerCount 5 1 X = 8 ∨ powerCount 5 1 X = 18 := by
  obtain ⟨t, p, e, mass, score, low, _, miss⟩ := split_counts
    (Triangles.fifteen_split letters zero)
  have few : e + 1 ≠ p := fun h => miss h (by rw [prod, one_pow])
  omega

end ConductorDescent.SmallNorm.Time.Eleven
