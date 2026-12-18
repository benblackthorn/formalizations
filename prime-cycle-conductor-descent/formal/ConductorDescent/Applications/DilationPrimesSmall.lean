module

public import ConductorDescent.Applications.DilationTests

/-!
# Signed dilations at primes from 59 to 89
-/

public section

namespace ConductorDescent.Dilation

theorem primes_59 {q : ℕ}
    (h : q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89) :
    check q 0 (q / 2 + 1) = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ConductorDescent.Dilation
