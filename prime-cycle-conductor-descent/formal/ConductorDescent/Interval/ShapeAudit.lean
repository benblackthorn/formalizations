module

public import ConductorDescent.Interval.ShapeSound
public import ConductorDescent.Interval.ShapeCenter

/-!
# An exhaustive arithmetic check on the reduced labels

The check first looks for a common window. Otherwise it checks for
collapsed magnitudes, or a forbidden bin in either orientation.
For a chain it suffices to use each possible middle slot once.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

/-- Two entries coincide up to sign modulo the prime. -/
@[expose]
def alike (q : ℕ) (a b : ℤ) : Bool :=
  (a % q == b % q) || (a % q == (-b) % q)

/-- One of the three magnitudes has disappeared or repeated. -/
@[expose]
def collapse (q i j : ℕ) : Bool :=
  ((i : ℤ) % q == 0) || ((j : ℤ) % q == 0) || alike q 1 i || alike q 1 j || alike q i j

/-- Look for one of the ruled-out nonzero difference bins. -/
@[expose]
def forbidden (q : ℕ) (a b : Fin 3 → ℤ) : Bool :=
  single q a b 0 1 || single q a b 0 2 || single q a b 1 2 ||
    (decide (q ≤ 17) && (chain q a b 0 2 1 || chain q a b 2 0 1 || chain q a b 2 1 0)) ||
    ((q == 11) && double q a b 2 1 2 0)

/-- Test an ordered pair of residues for an arrangement, after making the first
representative equal to one. -/
@[expose]
def check (w : Layout) (q i j : ℕ) : Bool :=
  let a := w.first (1 : ℤ) i j
  let b := w.second (1 : ℤ) i j
  windowTest w q i j || collapse q i j || forbidden q a b || forbidden q b a

/-- All ordered pairs of residues for one prime and one arrangement. -/
@[expose]
def all (w : Layout) (q : ℕ) : Bool :=
  (List.range q).all fun i => (List.range q).all fun j => check w q i j

variable {k q i j : ℕ} {x : Label k} {a b : Fin 3 → ℤ} {A B : Fin 3 → Label k}

theorem clear (ord : addOrderOf x = q) (l : Represents x a A) (r : Represents x b B)
    (rules : Rules q A B) : ¬ forbidden q a b := by
  simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rintro ((((h | h) | h) | ⟨lo, (h | h) | h⟩) | ⟨lo, h⟩)
  · exact reject_single ord l r rules _ _ h
  · exact reject_single ord l r rules _ _ h
  · exact reject_single ord l r rules _ _ h
  · exact reject_chain ord l r rules lo _ _ _ h
  · exact reject_chain ord l r rules lo _ _ _ h
  · exact reject_chain ord l r rules lo _ _ _ h
  exact reject_double ord l r rules lo _ _ _ _ h

end ConductorDescent.Interval.Shape
