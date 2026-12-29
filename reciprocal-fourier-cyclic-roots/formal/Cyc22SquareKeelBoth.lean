module

public import Cyc22SquareKeelChord

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem quiet_after {N M : Finset Key} {v : Key → Key} {r : ℕ}
    (k : ∀ i : ℕ, i+M.card<r → moments N (damp M v) i=0)
    (i : ℕ) (b : i+M.card<r) : quiet N v (fun z => vane M z*z^i) := by
  simpa only [quiet,moments,Cyc22.Shared93.Dual.moment,damp,mul_assoc] using k i b

theorem quiet_vane {N M : Finset Key} {v : Key → Key} {r : ℕ}
    (k : ∀ i : ℕ, i+M.card<r → moments N (damp M v) i=0)
    (b : M.card<r) : quiet N v (vane M) := by
  simpa only [pow_zero,mul_one] using quiet_after k 0 (by omega)

theorem last_two {a b : Key} {N : Finset Key} {v : Key → Key} {s : ℕ}
    (ord : 2≤s) (k : ∀ i : ℕ, i<s → moments N v i=0)
    (e : ({a,b} : Finset Key) ⊆ N)
    (off : ∀ z∈N, z≠a → z≠b → v z=0) : ∀ z∈N,v z=0 := by
  have z : ∀ t∈({a,b} : Finset Key), v t=0 := by
    apply moment_vanish
    intro i hi
    have bd : ({a,b} : Finset Key).card≤2 := by
      by_cases h : a=b <;> simp [h]
    rw [← k i (by omega)]
    apply Finset.sum_subset e
    intro t ht nt
    simp only [Finset.mem_insert,Finset.mem_singleton] at nt
    rw [off t ht (fun h => nt (.inl h)) (fun h => nt (.inr h)),zero_mul]
  intro t ht
  by_cases a' : t=a
  · exact z t (by simp [a'])
  by_cases b' : t=b
  · exact z t (by simp [b'])
  exact off t ht a' b'

end Keel

end Regular

end Grading

end Cyc22.Rect
