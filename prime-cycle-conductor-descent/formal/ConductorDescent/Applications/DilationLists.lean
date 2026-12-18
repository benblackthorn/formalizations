module

public import ConductorDescent.Applications.DilationSums
import ConductorDescent.Applications.DifferenceBits
import ConductorDescent.Applications.DilationPrimesLarge
import ConductorDescent.Applications.DilationPrimesSmall
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic

/-!
# Applying the sorted tests

Put the fixed generator first and arrange the other three residues
in nondecreasing order. The allowance for repeated entries also
covers supports with fewer than four elements.
-/

public section

namespace ConductorDescent.Dilation

open DifferenceTests

private theorem checked_primes {q : ℕ} (hp : q.Prime) (hl : 53 < q) (hu : q ≤ 128) :
    check q 0 (q / 2 + 1) = true := by
  have hs : ∀ i : Fin 129, i.val.Prime → 53 < i.val →
      (i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨
        i.val = 83 ∨ i.val = 89) ∨
      (i.val = 97 ∨ i.val = 101 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 109 ∨ i.val = 113 ∨
        i.val = 127) := by decide +kernel
  exact (hs ⟨q, by omega⟩ hp hl).elim primes_59 primes_97

theorem four_sorted {q a b c : ℕ} (hp : q.Prime) (hl : 53 < q) (hu : q ≤ 128)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 2 * c ≤ q) :
    Lifts q {1, a, b, c} := by
  have ht := checked_primes hp hl hu
  unfold check at ht
  have hc' := below_at ht (show c < q / 2 + 1 by omega)
  rw [Bool.or_eq_true, decide_eq_true_eq] at hc'
  have hb' := below_at (hc'.resolve_left (by omega)) (show b < c + 1 by omega)
  have ha' := below_at hb' (show a < b + 1 by omega)
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ha'
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  rcases ha' with (h | h) | h
  · omega
  · exact from_short hp.pos h
  exact from_search (by omega) (by omega) h

end ConductorDescent.Dilation
