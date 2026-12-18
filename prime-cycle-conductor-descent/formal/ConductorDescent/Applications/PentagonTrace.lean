module

public import ConductorDescent.Applications.PentagonRetain

/-!
# Recording the rows carried forward

Each reported row gives a proposed position in the bank.
The retained marker at that position is set only after reading
the row back from the columns. Unused positions or reports
can only reduce the marker.
-/

public section

namespace ConductorDescent.Pentagon.Scan

open OddCatalog Nineteen.SignedKeys


/-- Positions at which the proposed row agrees with the bank. -/
@[expose]
def trace (r : ℕ → ℕ) (k : ℕ) : List ℕ → List ℕ → ℕ
  | x :: xs, i :: is =>
    (if value r k i == x then 2 ^ i else 0) ||| trace r k xs is
  | _, _ => 0

theorem reported {r : ℕ → ℕ} {k i : ℕ} {xs is : List ℕ}
    (h : (trace r k xs is).testBit i = true) : value r k i ∈ xs := by
  induction xs generalizing is with
  | nil => cases is <;> simp [trace] at h
  | cons x xs ih =>
    cases is with
    | nil => simp [trace] at h
    | cons j is =>
      rw [trace, Nat.testBit_or, Bool.or_eq_true] at h
      apply List.mem_cons.mpr
      rcases h with he | ht
      · left
        split at he
        · next hv =>
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
          exact he ▸ beq_iff_eq.mp hv
        simp at he
      exact Or.inr (ih ht)

variable {r f g out : ℕ → ℕ} {k n w b d i j size : ℕ} {xs is : List ℕ}

theorem in_report (h : Sorted r f g k n w (trace out size xs is) b d)
    (hi : i < w) (hj : j < w) (ha : value f n i = value g n j) (hb : value g n i = value f n j)
    (hd : d.testBit i = true ∨ d.testBit j = true) : value out size i ∈ xs :=
  reported (h.kept hi hj ha hb hd).1

end ConductorDescent.Pentagon.Scan
