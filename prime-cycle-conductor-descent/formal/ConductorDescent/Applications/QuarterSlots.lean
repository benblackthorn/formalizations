module

public import ConductorDescent.Applications.QuarterComparison

/-!
# Expanding a weighted correlation by slots

The digit attached to a slot can repeat. Summing over
ordered pairs of slots with their individual signs gives
the required multiplicities automatically.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

/-- A signed multiset, given by labels and coefficients of its slots. -/
@[expose]
def signed (l : ℕ → Digit 5) (s : ℕ → ℤ) (n : ℕ) (d : Digit 5) : ℤ :=
  ∑ i ∈ Finset.range n, if l i = d then s i else 0

private theorem by_digit (w : ℕ → ℕ) (a b : Digit 5 → ℤ) :
    scalar w a b = ∑ x, ∑ y, tone w (x-y) * (a x : Value) * (b y : Value) := by
  unfold scalar measure Parity.corr
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  simp

private theorem by_slot (f : Digit 5 → Value) (l : ℕ → Digit 5) (s : ℕ → ℤ) (n : ℕ) :
    (∑ d, f d * (signed l s n d : Value)) = ∑ i ∈ Finset.range n, f (l i) * (s i : Value) := by
  simp only [signed, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem scalar_slots (w : ℕ → ℕ) (l r : ℕ → Digit 5) (s t : ℕ → ℤ) (n m : ℕ) :
    scalar w (signed l s n) (signed r t m) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        tone w (l i - r j) * (s i : Value) * (t j : Value) := by
  rw [by_digit]
  simp_rw [by_slot (fun y => tone w (_-y) * (_ : Value)) r t m]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_right_comm _ (_ : Value) (t j : Value)]
  exact by_slot (fun x => tone w (x-r j) * (t j : Value)) l s n

end ConductorDescent.Pentagon.Quarter
