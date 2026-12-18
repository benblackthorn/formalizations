module

public import ConductorDescent.Applications.SharedGather
public import ConductorDescent.Applications.SharedIntersection
public import ConductorDescent.Applications.SignOffer

/-!
# A finite sequence of sign tests

The output of a test is an exclusion on a set of columns. Every
deferred column must occur in the next test, and the empty list of
tests certifies only the empty set.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open SparseRows (readColumn)
open Triples (read)
open Progression (Coeffs)
open Unequal (Test)

/-- Check all positions, allowing a smaller set to be treated separately. -/
@[expose]
def accept : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → List SignSearch.Block → Bool
  | q, _, _, _, [] => q == 0
  | q, A, X, Z, (r, d, is, F, L) :: tail =>
    let keep := DigitCheck.mask q ^^^ delayed is
    let x := decisions q (r + 1) d A X Z (fun i => F.getD i 0) (readColumn L)
    remaining q r d keep x == 0 &&
      accept is.length (subset is A) (subset is X) (subset is Z) tail

variable {p q n : ℕ} {A X Z : ℕ → ℕ} {u v : Coeffs}

theorem excludes (hp : p < q) (h : Test (read A p) (read X p) (read Z p) u v n)
    {c : List SignSearch.Block} (hc : accept q A X Z c = true) : False := by
  induction c generalizing p q A X Z with
  | nil =>
    rw [accept, beq_iff_eq] at hc
    omega
  | cons z tail ih =>
    obtain ⟨r, d, is, F, L⟩ := z
    rw [accept, Bool.and_eq_true, beq_iff_eq] at hc
    by_cases hh : p ∈ is
    · obtain ⟨o, ho, he⟩ := subset_read hh
      apply ih ho _ hc.2
      rwa [he, he, he]
    have hb : (DigitCheck.mask q ^^^ delayed is).testBit p = true := by
      rw [Nat.testBit_xor, mask_bit hp, Bool.true_xor, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, delayed_bit]
      exact hh
    exact not_empty hp h hb _ _ _ _ hc.1

end ConductorDescent.SharedSigns
