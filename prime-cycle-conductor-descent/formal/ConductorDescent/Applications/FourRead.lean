module

public import ConductorDescent.Applications.FourCircuit
public import ConductorDescent.Applications.FourEquation
import ConductorDescent.Applications.TripleKeys

/-!
# Interpreting the two circulant products

Each bit position gives an ordinary equation in the group
algebra. The proposed multipliers are arbitrary at this stage.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples
open Progression (Coeffs)

/-- The vector at a position in the roster. -/
@[expose]
def atRow (i : ℕ) (f : ℕ → Lanes) : Coeffs := fun t => (f t.val).atBit i

variable {a i : ℕ}

private theorem reduced (a b : ZMod 29) :
    (a.val + 29 - b.val) % 29 = (a - b).val := by decide +revert

theorem row_convolution (i : ℕ) (f g : ℕ → Lanes) :
    atRow i (convolution f g) = product (atRow i f) (atRow i g) := by
  funext t
  rw [atRow, convolution, OddCatalog.small_eq, at_total, OddCatalog.sum_sites]
  simp only [at_times, reduced, product, atRow]

theorem row_pick (hi : i < span) (ha : a + i < rows) (k : ℕ) (t : ZMod 29) :
    (slice a k t.val).testBit i = true ↔ t ∈ pick (item (a + i)) k := by
  rw [← read_pick ha, mem_read, slice, OddCatalog.small_eq, Nat.testBit_and,
    Nat.testBit_shiftRight, mask_bit hi, Bool.and_true]

private theorem at_pick (hi : i < span) (ha : a + i < rows) (k : ℕ) (t : ZMod 29) :
    (mark (slice a k t.val)).atBit i = ink (pick (item (a + i)) k) t := by
  simp only [at_mark, row_pick hi ha, ink]

private theorem row_autoc (hi : i < span) (ha : a + i < rows) (k : ℕ) :
    atRow i (autoc a k) =
      product (back (ink (pick (item (a + i)) k))) (ink (pick (item (a + i)) k)) := by
  have hs (t : ZMod 29) : (29 - t.val) % 29 = (-t).val := by
    simpa using reduced 0 t
  unfold autoc
  rw [row_convolution, product_comm]
  congr 1
  · funext t
    simp only [atRow, hs, at_pick hi ha, back]
  funext t
  exact at_pick hi ha _ _

theorem row_action (hi : i < span) (ha : a + i < rows) :
    atRow i (action a) =
      product (atRow i (multiplier a))
        (kernel (ink (pick (item (a + i)) 1)) (ink (pick (item (a + i)) 2))) := by
  unfold action
  rw [row_convolution, kernel, ← row_autoc hi ha, ← row_autoc hi ha]
  apply congrArg
  funext t
  simp only [atRow, operator, OddCatalog.small_eq, at_diff, Pi.sub_apply]

theorem row_result (hi : i < span) (ha : a + i < rows) :
    atRow i (result a) =
      product (atRow i (multiplier a))
        (source (ink (pick (item (a + i)) 1)) (ink (pick (item (a + i)) 2))) := by
  unfold result target
  rw [row_convolution, row_convolution, source, ← row_autoc hi ha]
  congr 2
  funext t
  simp only [atRow, outer, at_plus, at_pick hi ha, Pi.add_apply]

end ConductorDescent.FourBlocks
