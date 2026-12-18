module

public import ConductorDescent.Applications.LowSeparation
public import ConductorDescent.Applications.LowValidity

/-!
# Counting the coordinate choices in a bank

Expand the product of the three multiplicities, each of which
has two possible values. The sum over rows then needs seven
population counts and the width.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Number of selected rows among the first w positions. -/
@[expose]
def number (w x : ℕ) := pop (x &&& (2^w-1))

/-- Weight sum read directly from the three masks. -/
@[expose]
def total (b : Bank) (w : ℕ) :=
  let t := free b
  let d := prompt b
  let r := chosen b
  w + number w r + 8*(number w t + number w (t &&& r)) +
    3*(number w d + number w (d &&& r)) +
    24*(number w (t &&& d) + number w (t &&& d &&& r))

private theorem expansion : ∀ t d r : Bool,
    (if t then 9 else 1) * (if d then 4 else 1) * (1+r.toNat) =
      1+r.toNat + 8*(t.toNat + (t && r).toNat) + 3*(d.toNat + (d && r).toNat) +
        24*((t && d).toNat + (t && d && r).toNat) := by decide

variable {b : Bank} {i w : ℕ}

private theorem row_mass (h : Valid b i) :
    mass (row b i) =
      1 + ((chosen b).testBit i).toNat +
      8*(((free b).testBit i).toNat + ((free b &&& chosen b).testBit i).toNat) +
      3*(((prompt b).testBit i).toNat + ((prompt b &&& chosen b).testBit i).toNat) +
      24*(((free b &&& prompt b).testBit i).toNat +
        ((free b &&& prompt b &&& chosen b).testBit i).toNat) := by
  simp only [mass, weight, ← free_bit h, ← prompt_bit h, ← chosen_bit h, Nat.testBit_and]
  exact expansion _ _ _

theorem mass_total (hw : w ≤ width) (hs : ordered w b = true)
    (hv : ∀ i < w, Valid b i) : ∑ u ∈ rows b w, mass u = total b w := by
  rw [rows, Finset.sum_image (row_injective hw hs hv),
    Finset.sum_congr rfl (fun i hi => row_mass (hv i (Finset.mem_range.mp hi)))]
  simp only [total, number, short_count _ hw, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_range, ← Finset.mul_sum]

end ConductorDescent.Nineteen.Low.Check
