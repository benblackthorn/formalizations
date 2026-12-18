module

public import ConductorDescent.Applications.OddAlignment
import ConductorDescent.Applications.OddPop
public import Mathlib.Data.Finset.Sigma

/-!
# The short list of pairs

Keep the least positive relative multiplier, allowing reflection
of the second mask. Counting the remaining bits gives a list of
327 triples. Each triple records a position difference, a multiplier
minus one, and a position in the sorted list.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Equal second masks for two choices of the relative multiplier. -/
@[expose]
def equalImage (d r : ℕ) : ℕ :=
  flip (Plane.anyBit (fun i => entry ((d * i) % 29) ^^^ entry ((r * i) % 29)) 29)

/-- A smaller positive multiplier gives the same mask, up to reflection. -/
@[expose]
def earlier (d : ℕ) : ℕ := Plane.anyBit (fun r =>
  equalImage d (r + 1) ||| equalImage d (28 - r)) (d - 1)

/-- Matching pairs surviving the test on the second mask. -/
@[expose]
def selected (d k : ℕ) : ℕ := possible d k &&& flip (earlier d >>> k)

/-- Retained triples of relative offset, multiplier index and first mask index. -/
@[expose]
def roster : Finset ((_ : ℕ) × (_ : ℕ) × ℕ) := (Finset.range 4).sigma fun k =>
  (Finset.range 14).sigma fun a => (Finset.range width).filter fun i =>
    (selected (a + 1) k).testBit i

/-- The first mask at a retained triple. -/
@[expose]
def first (r : (_ : ℕ) × (_ : ℕ) × ℕ) := sites r.2.2

/-- The second mask at a retained triple, with the relative dilation applied. -/
@[expose]
def second (r : (_ : ℕ) × (_ : ℕ) × ℕ) := pull (↑(r.2.1 + 1 : ℕ)) 0 (sites (r.2.2 + r.1))

theorem exact_size : roster.card = 327 := by
  have he : total (fun k => total (fun d => pop (selected (d + 1) k)) 14) 4 = 327 := by
    decide +kernel
  simp only [roster, Finset.card_sigma]
  simpa only [total_sum, pop_count] using he

theorem same_mask {i d r : ℕ} (hi : i < width) (hd : d < 29) (hr : r < 29)
    (he : (equalImage d r).testBit i = true) : pull d 0 (sites i) = pull r 0 (sites i) := by
  rw [equalImage, flip_bit hi, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Plane.anyBit_iff] at he
  ext x
  have hx : (entry ((d * x.val) % 29) ^^^ entry ((r * x.val) % 29)).testBit i ≠ true :=
    fun h => he ⟨_, x.val_lt, h⟩
  rw [Nat.testBit_xor, Bool.eq_false_iff.symm,
    show ∀ b c : Bool, (b ^^ c) = false ↔ b = c from by decide] at hx
  rw [pull_mem, pull_mem, add_zero, add_zero, at_site, at_site, ZMod.val_mul, ZMod.val_mul,
    ZMod.val_natCast_of_lt hd, ZMod.val_natCast_of_lt hr, hx]

end ConductorDescent.OddCatalog
