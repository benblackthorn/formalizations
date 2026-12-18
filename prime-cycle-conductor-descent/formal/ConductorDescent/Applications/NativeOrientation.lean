module

public import ConductorDescent.Applications.NativeSeparation
public import ConductorDescent.Applications.OddPop

/-!
# Orienting the zero class and summing its weights

The strict comparison with the reflected mask counts just the
representatives with two directions. Adding their number to the
width recovers the desired sum of weights.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog SignedKeys

/-- Zero class after negating the time coordinate. -/
@[expose]
def reflected (b : Bank) (j : ℕ) := color b 0 ((19-j)%19)

/-- Positions at which both directions contribute. -/
@[expose]
def chosen (b : Bank) := gt (reflected b) (color b 0) 19

variable {b : Bank} {i w : ℕ}

theorem direct_code (h : Valid b i) : value (color b 0) 19 i = zeroCode (row b i) := by
  apply rank_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  rw [color_bit h (by decide) hj, Nat.cast_zero, decide_eq_true_eq]

theorem reflected_code (h : Valid b i) :
    value (reflected b) 19 i = zeroCode (reverse (row b i)) := by
  apply rank_congr
  intro j hj
  have he : (↑((19-j)%19) : ZMod 19) = -(j : ZMod 19) := by
    rw [ZMod.natCast_mod, Nat.cast_sub hj.le, ZMod.natCast_self, zero_sub]
  apply Bool.eq_iff_iff.mpr
  rw [reflected, color_bit h (by decide) (by omega), he, Nat.cast_zero,
    decide_eq_true_eq, reverse, neg_eq_zero]

theorem chosen_bit (h : Valid b i) :
    (chosen b).testBit i = decide (zeroCode (row b i) < zeroCode (reverse (row b i))) := by
  apply Bool.eq_iff_iff.mpr
  rw [chosen, polarity h.1, direct_code h, reflected_code h, decide_eq_true_eq]

theorem short_count (m : ℕ) (hw : w ≤ width) :
    pop (m &&& (2^w-1)) = ∑ i ∈ Finset.range w, (m.testBit i).toNat := by
  have he : ((Finset.range width).filter fun i => (m &&& (2^w-1)).testBit i) =
      ((Finset.range w).filter fun i => m.testBit i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h.2.2, h.2.1⟩
    exact fun h => ⟨h.1.trans_le hw, h.2, h.1⟩
  rw [pop_count, he, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases m.testBit i <;> rfl

theorem weight_sum (hw : w ≤ width) (hs : sorted w b = true)
    (hv : ∀ i < w, Valid b i) :
    ∑ u ∈ rows b w, weight u = w + pop (chosen b &&& (2^w-1)) := by
  rw [rows, Finset.sum_image (row_injective hw hs hv), short_count _ hw]
  simp only [weight, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_range]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [chosen_bit (hv i (Finset.mem_range.mp hi))]

end ConductorDescent.Nineteen.Columns
