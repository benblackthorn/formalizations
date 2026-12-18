module

public import ConductorDescent.Applications.DigitCounts
public import ConductorDescent.Further.AtFortyFour.Fibres.Moments
import ConductorDescent.Applications.RootPowers
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A putative row of strictly larger conductor

The lower row has exponents divisible by p in the larger alphabet.
A nonzero digit in the other row witnesses the strict inequality.
-/

public section

namespace ConductorDescent.FortyFour

variable {G : Type*} [Fintype G] [Group G] {p n q : ℕ} {ζ : ℂ}

/-- The two exponent lists use the same primitive root. -/
structure Higher (p n : ℕ) (G : Type*) [Fintype G] [Group G] where
  prime : p.Prime
  small : p = 3 ∨ p = 5
  size : Fintype.card G = 44
  /-- The common primitive root of order `p ^ (n+2)` used for both exponent lists. -/
  root : ℂ
  primitive : IsPrimitiveRoot root (p ^ (n+2))
  /-- Exponents of the smaller row, each divisible by `p`. -/
  low : G → Fin (p ^ (n+2))
  /-- Exponents of the larger row, with at least one nonzero first digit. -/
  high : G → Fin (p ^ (n+2))
  pair : (powerRow root low, powerRow root high) ∈ normalizedPairs (p ^ (n+2)) G
  lower : ∀ x, p ∣ (low x).val
  moving : ∃ x, ¬p ∣ (high x).val

theorem Higher.bound (H : Higher p n G) : 3 ≤ p := by
  rcases H.small with rfl | rfl <;> decide

private theorem divisible_iff (hp : p.Prime)
    (h : IsPrimitiveRoot ζ (p ^ (n+2))) (a : ℕ) :
    (ζ ^ a) ^ (p ^ (n+1)) = 1 ↔ p ∣ a := by
  rw [← pow_mul, h.pow_eq_one_iff_dvd, pow_succ p (n+1), mul_comm a]
  exact Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)

theorem higher_of_rows (hp : p.Prime) (small : p = 3 ∨ p = 5)
    (size : Fintype.card G = 44) {A B : G → ℂ}
    (pair : (A, B) ∈ normalizedPairs (p ^ (n+2)) G)
    (low : IsRow (p ^ (n+1)) A) (high : ¬IsRow (p ^ (n+1)) B) :
    Nonempty (Higher p n G) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := Complex.isPrimitiveRoot_exp (p ^ (n+2)) (pow_ne_zero _ hp.ne_zero)
  obtain ⟨e, he⟩ := row_exponents h pair.1.1
  obtain ⟨f, hf⟩ := row_exponents h pair.1.2.1
  refine ⟨⟨hp, small, size, _, h, e, f, ?_, ?_, ?_⟩⟩
  · rwa [show powerRow _ e = A from (funext he).symm, show powerRow _ f = B from (funext hf).symm]
  · intro x
    rw [← divisible_iff hp h, ← he]
    exact low x
  · by_contra! bad
    apply high
    intro x
    rw [show B x = _ from hf x]
    exact (divisible_iff hp h _).mpr (bad x)

end ConductorDescent.FortyFour
