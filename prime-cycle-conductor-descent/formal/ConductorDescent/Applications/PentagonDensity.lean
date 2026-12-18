module

public import ConductorDescent.Applications.PentagonCounts
import ConductorDescent.Applications.IsolatedLabel

/-!
# No single occurrence up to inversion

The position moment forces an inverse occurrence when a digit
over a nonidentity label has multiplicity one across the two
physical rows. Express this directly in the exponents.
-/

public section

namespace ConductorDescent.Pentagon

variable {q : ℕ}

/-- For a nonzero label, each colour occurs zero or at least two times up to sign. -/
@[expose]
def Dense (u v : Word q) : Prop :=
  ∀ d, 5*d ≠ 0 → number u d + number v d + (number u (-d) + number v (-d)) ≠ 1

variable [NeZero q] {ζ : ℂ} {u v : Word q} {A B : CyclicTime 24 → ℂ}

private theorem single (hζ : IsPrimitiveRoot ζ (5*q)) (hu : Reads ζ u A)
    {d : Digit q} (hd : 5*d ≠ 0) : occurrences A (read ζ d) = number u d := by
  have hn : d ≠ 0 := fun h => hd (by rw [h, mul_zero])
  have he : read ζ d ≠ 1 := fun h => hn (read_injective hζ (h.trans (read_zero ζ).symm))
  rw [← completed_occurrences _ he, occurrences_of_read hζ hu,
    show mark d = 0 from ite_eq_right hn, add_zero]

private theorem more (hζ : IsPrimitiveRoot ζ (5*q)) (hu : Reads ζ u A) (hv : Reads ζ v B)
    (hp : SplitPair 5 A B) {d : Digit q} (hd : 5*d ≠ 0)
    (he : number u d + number v d = 1) : 0 < number u (-d) + number v (-d) := by
  have hz : read ζ d ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))
  have hn : read ζ d ^ 5 ≠ 1 := by
    rw [← read_fifth hζ]
    exact fun h => hd (read_injective hζ (h.trans (read_zero ζ).symm))
  have hc : pairCount A B (read ζ d) = 1 := by
    rw [pairCount, single hζ hu hd, single hζ hv hd, he]
  have hh := (hp.inverse_label hz hn hc).1
  have hi : read ζ (-d) = (read ζ d)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← read_add hζ, neg_add_cancel, read_zero])
  have hd' : 5*(-d) ≠ 0 := by rwa [mul_neg, neg_ne_zero]
  rwa [← hi, pairCount, single hζ hu hd', single hζ hv hd'] at hh

theorem dense_of_split (hζ : IsPrimitiveRoot ζ (5*q)) (hu : Reads ζ u A) (hv : Reads ζ v B)
    (hp : SplitPair 5 A B) : Dense u v := by
  intro d hd
  have hh := more hζ hu hv hp hd
  have hi := more hζ hu hv hp (d := -d) (by rw [mul_neg]; exact neg_ne_zero.mpr hd)
  rw [neg_neg] at hi
  exact (show ∀ a b : ℕ, (a = 1 → 0 < b) → (b = 1 → 0 < a) → a+b ≠ 1 by omega) _ _ hh hi

end ConductorDescent.Pentagon
