module

public import ConductorDescent.Applications.DigitBatch

/-!
# Time coordinates

Read sums over the cyclic group in increasing residue order.
An edge has displacement one precisely when it crosses the
mask in the direction dictated by its relative sign.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

variable {B : Batch} {p i t : ℕ}

theorem time_add (i t : ℕ) : time ((i + t) % 29) = time i * time t := by
  simp only [time, ← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_add, ofAdd_add]

theorem time_sub (hi : i < 29) (t : ℕ) : time ((29 + t - i) % 29) = (time i)⁻¹ * time t := by
  simp only [time, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
  rw [Nat.cast_sub (by omega), Nat.cast_add, show (↑(29 : ℕ) : ZMod 29) = 0 by decide,
    zero_add, sub_eq_neg_add, ofAdd_add, ofAdd_neg]

theorem time_neg (hi : i < 29) : time ((29 - i) % 29) = (time i)⁻¹ := by
  simpa [time] using time_sub hi 0

theorem time_nontrivial (hi : 0 < i) (hi' : i < 29) : time i ≠ 1 :=
  OddCatalog.nonzero hi hi'

theorem time_sum {α : Type*} [AddCommMonoid α] (f : CyclicTime 29 → α) :
    ∑ j ∈ Finset.range 29, f (time j) = ∑ j, f j := by
  have hh := OddCatalog.sum_sites (fun i => f (time i))
  simpa only [time, ZMod.natCast_zmod_val] using
    hh.trans (by simpa only [time, ZMod.natCast_zmod_val] using Multiplicative.ofAdd.sum_comp f)

theorem source_bit (hp : p < B.width) (hi : i < 29) (b : Bool) (t : ℕ) :
    (source B b t i).testBit p = true ↔
      difference (height (B.row p) (B.code p) b) (time t) (time i) = 1 := by
  rw [source, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
    difference, ← time_add, height_at hp hi, height_at hp (Nat.mod_lt _ (by decide))]
  cases (moving B b i).testBit p <;> cases (moving B b ((i + t) % 29)).testBit p <;>
    cases (negative B b).testBit p <;> decide

theorem moving_bit (hp : p < B.width) (hi : i < 29) (b : Bool) :
    (moving B b i).testBit p = true ↔ height (B.row p) (B.code p) b (time i) ≠ 0 := by
  rw [height_at hp hi]
  cases (moving B b i).testBit p <;> cases (negative B b).testBit p <;> decide

end ConductorDescent.DigitCheck
