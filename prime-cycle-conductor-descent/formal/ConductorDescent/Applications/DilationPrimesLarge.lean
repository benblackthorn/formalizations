module

public import ConductorDescent.Applications.DilationTests

/-!
# Signed dilations at primes from 97 to 127
-/

public section

namespace ConductorDescent.Dilation

theorem primes_97 {q : ℕ}
    (h : q = 97 ∨ q = 101 ∨ q = 103 ∨ q = 107 ∨ q = 109 ∨ q = 113 ∨ q = 127) :
    check q 0 (q / 2 + 1) = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ConductorDescent.Dilation
