module

public import ConductorDescent.Census24.PositiveWeights
public import ConductorDescent.Census24.PositiveDistance
public import ConductorDescent.Census24.PositiveRealization

/-!
# Correctness of the signed sums

Subtract the total absolute weight once and add twice the
positive contributions. A uniform shift by 32768 keeps the
result in the open interval from zero to 65536.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

/-- The sum of all absolute weights on a parity column. -/
@[expose]
def budget (f : ℕ → ℕ) := ∑ s ∈ range 12, amplitude (f s)

/-- Unsigned representation of a signed sum. -/
@[expose]
noncomputable def shifted (f : ℕ → ℕ) (a : ℕ) :=
  2 * (∑ s ∈ range 12, gain (f s) s a) + (32768-budget f)

/-- Signed sum with signs given by the selected mask. -/
@[expose]
noncomputable def score (f : ℕ → ℕ) (a : ℕ) : ℤ :=
  ∑ s ∈ range 12, if pick a s then (f s : ℤ)-1610 else -((f s : ℤ)-1610)

variable {f : ℕ → ℕ} {x j : ℕ} {l : List ℕ}

theorem signed_eq (hl : Small l) (z : ℕ × ℕ) (hg : Parity.Good (Parity.read x))
    (hj : j < 2) :
    signed (letters x j) (weights l z) =
      pack 17 (shifted (sequence (letters x j) l z)) 462 := by
  let xs := letters x j
  let q := sequence xs l z
  have hx : xs.length = 12 := letters_length hg hj
  have he : (xs.zip patterns).map (contribution (weights l z)) =
      (List.range 12).map fun i => (pack 17 (gain (q i) i) 462, amplitude (q i)) := by
    rw [← getD_range hx 0, patterns_eq, List.zip_map', List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' : i < xs.length := by rwa [hx, ← List.mem_range]
    have hm : xs.getD i 0 ∈ xs := by
      rw [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem _
    exact contribution_eq hl z (letter_small hm) i
  change signed xs (weights l z) = pack 17 (shifted q) 462
  simp only [signed, he, List.map_map, Function.comp_def, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rw [pack_sum, scale, uniform, pack_add]
  rfl

theorem budget_le (hf : ∀ i, f i ≤ 3220) : budget f ≤ 19320 := by
  have h := sum_le_card_nsmul (range 12) (fun i => amplitude (f i)) 1610
    (fun i _ => by have := hf i; unfold amplitude; split <;> omega)
  simpa only [budget, card_range, smul_eq_mul, Nat.reduceMul] using h

private theorem gain_le (v s a : ℕ) : gain v s a ≤ amplitude v := by
  unfold gain amplitude
  cases pick a s <;> split <;> simp

theorem shifted_bound (hf : ∀ i, f i ≤ 3220) (a : ℕ) :
    0 < shifted f a ∧ shifted f a < 65536 := by
  have hs := budget_le hf
  have ht : ∑ i ∈ range 12, gain (f i) i a ≤ budget f :=
    sum_le_sum fun i _ => gain_le _ _ _
  unfold shifted
  omega

theorem shifted_eq (hf : ∀ i, f i ≤ 3220) (a : ℕ) :
    (shifted f a : ℤ) - 32768 = score f a := by
  have hs : budget f ≤ 32768 := (budget_le hf).trans (by decide)
  rw [shifted, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Int.ofNat_sub hs, budget,
    Nat.cast_sum, Nat.cast_ofNat, Nat.cast_ofNat, add_sub_assoc, sub_sub_cancel_left]
  rw [← sub_eq_add_neg, Finset.mul_sum, ← sum_sub_distrib, score]
  apply sum_congr rfl
  intro i hi
  unfold gain amplitude
  cases pick a i <;> split <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, mul_zero, mul_one, tsub_zero,
      tsub_self, Nat.cast_zero] <;> omega

theorem score_value (hf : ∀ i, f i ≤ 3220) (a : ℕ) :
    (distance (shifted f a) : ℤ) = |score f a| := by
  rw [distance_int, shifted_eq hf]

end ConductorDescent.Pentagon.Positive
