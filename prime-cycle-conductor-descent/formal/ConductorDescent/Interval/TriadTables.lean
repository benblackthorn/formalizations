module

public import Mathlib.Data.ZMod.Basic

/-!
# The base-three representation of the field of 729 elements

Compute the powers of a root of X^6 - X - 1 over the field
of three elements. Store six ternary digits in ten bits.
A second table allows addition of one in logarithmic
coordinates. The two finite checks independently verify
the recurrence and the addition law.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v


/-- Six consecutive base-three coefficients in a packed table. -/
@[expose]
def get (t i : ℕ) : ℕ := (t >>> (10 * i)) % 1024

/-- Multiply by the indeterminate, replacing its sixth power by one plus itself. -/
@[expose]
def step (n : ℕ) : ℕ :=
  let a := n / 243 % 3
  a + 3 * ((n % 3 + a) % 3) + 9 * (n / 3 % 81)

/-- Add one to the constant coefficient of a ternary polynomial. -/
@[expose]
def bump (n : ℕ) : ℕ := n - n % 3 + (n+1) % 3

/-- Consecutive powers with the next free slot cleared by construction. -/
@[expose]
def powers : ℕ :=
  (List.range 727).foldl (fun t i => t ||| (step (get t i) <<< (10 * (i+1)))) 1

/-- The polynomial for a given logarithm. Index 728 denotes zero. -/
@[expose]
def poly (i : ℕ) : ℕ := get powers i

/-- The inverse lookup, used only to propose a logarithm. -/
@[expose]
def logs : ℕ :=
  (List.range 729).foldl (fun t i => t ||| (i <<< (10 * poly i))) 0

/-- The Zech logarithm of a field element. -/
@[expose]
def zech (i : ℕ) : ℕ := get logs (bump (poly i))

theorem cycle (i : Fin 728) :
    step (poly i.val) = poly ((i.val + 1) % 728) := by
  exact (by decide +kernel : ∀ j : Fin 728, step (poly j.val) = poly ((j.val+1) % 728)) i

theorem zech_check (i : Fin 728) :
    zech i.val ≤ 728 ∧ poly (zech i.val) = bump (poly i.val) ∧
      (zech i.val = 728 ↔ i.val = 364) := by
  exact (by decide +kernel : ∀ j : Fin 728, zech j.val ≤ 728 ∧
    poly (zech j.val) = bump (poly j.val) ∧ (zech j.val = 728 ↔ j.val = 364)) i

end ConductorDescent.Interval.Triad
