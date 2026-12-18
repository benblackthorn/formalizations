module

public import ConductorDescent.Statements.PhaseFibre
public import Mathlib.RingTheory.RootsOfUnity.Basic
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Interval.Conductors
import ConductorDescent.Interval.Test
import ConductorDescent.Boundary.Roots

/-!
# Inventories and conductors after descent

Once the two normalized rows take values in a prime alphabet, counting
letters in the vanishing sums gives both partitions and the exact
inventory. The row conductors concern the rows before normalization.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {p k h : ℕ} {G : Type u} {A B : G → ℂ}

/-- Multiplication by a nonzero common factor leaves every entry ratio fixed. -/
theorem ratios_phase {a : ℂ} (ha : a ≠ 0) (W : G → ℂ) :
    ratioGroup (phase a W) = ratioGroup W := by
  apply congrArg Subgroup.closure
  ext b
  simp only [Set.mem_ofPred_eq, phase, mul_ne_zero_iff, ne_eq, ha, not_false_eq_true,
    true_and, mul_div_mul_left _ _ ha]

/-- Every entry ratio of a row over the alphabet has the same
power bound as the letters. -/
theorem ratios_le_roots (row : IsRow p A) : ratioGroup A ≤ rootsOfUnity p ℂ := by
  apply (Subgroup.closure_le _).mpr
  rintro z ⟨x, y, _, eq⟩
  change z ∈ rootsOfUnity p ℂ
  rw [mem_rootsOfUnity', eq, div_pow, row, row, div_one]

variable [Fintype G]

/-- Completing a list of letters adds exactly one occurrence of one. -/
theorem occurrences_completed (A : G → ℂ) (z : ℂ) :
    occurrences (completedRow A) z = (if z = 1 then 1 else 0) + occurrences A z := by
  simp only [occurrences, Finset.card_filter, Fintype.sum_option]
  simp [completedRow, eq_comm]

/-- Adding the single correction gives a vanishing list in the same alphabet. -/
theorem completed_zero (row : IsRow k A) (sum : rowSum A = -1) :
    IsRow k (completedRow A) ∧ rowSum (completedRow A) = 0 := by
  constructor
  · rintro (_ | x)
    · exact one_pow k
    · exact row x
  · rw [rowSum, Fintype.sum_option]
    change 1 + rowSum A = 0
    rw [sum, add_neg_cancel]

/-- The missing occurrence is precisely the one which completed the row. -/
theorem prime_inventory (pp : p.Prime) (eq : Fintype.card G + 1 = h * p)
    (row : IsRow p A) (sum : rowSum A = -1) :
    HasPrimeInventory h p A ∧ SplitsIntoCycles h p (completedRow A) := by
  obtain ⟨letters, van⟩ := completed_zero row sum
  have size : Fintype.card (Option G) = h * p := (Fintype.card_option).trans eq
  refine ⟨⟨row, fun z hz => ?_⟩, prime_cycles pp letters van size⟩
  have count := Nat.eq_of_mul_eq_mul_right pp.pos ((prime_count pp letters van hz).trans size)
  rw [occurrences_completed] at count
  by_cases e : z = 1 <;> simp [e] at count ⊢ <;> omega

/-- At least one completed cycle, even after removing its copy of one,
fixes the full conductor of the unphased row. -/
theorem inventory_conductor (lo : 2 < p) (pos : 0 < h)
    {a : ℂ} (ha : a ≠ 0) (inv : HasPrimeInventory h p (phase a A)) :
    rowConductor A = p := by
  let : NeZero p := ⟨by omega⟩
  have all : ∀ z ∈ roots p, z ≠ 1 → ∃ x, phase a A x = z := by
    intro z hz ne
    have count : 0 < occurrences (phase a A) z := by rwa [inv.2 z hz, ite_eq_right ne]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp count
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  have eq := le_antisymm (ratios_le_roots inv.1) (roots_le_ratios lo all)
  rw [rowConductor, ← ratios_phase ha A, eq, Complex.card_rootsOfUnity]

variable [Group G]

/-- The corrected list at each nonidentity lag vanishes on its occurrence type. -/
theorem corrected_zero (pair : (A, B) ∈ legendrePairs k G) {t : G} (ne : t ≠ 1) :
    rowSum (correctedList A B t) = 0 := by
  rw [rowSum, corrected_sum, show autocorrelation A t + autocorrelation B t = -2
    from pair.2.2 t ne, add_neg_cancel]

/-- At each nonidentity lag over the prime alphabet, the corrected list
gives twice as many cycles as a completed row. -/
theorem prime_lag_cycles (pp : p.Prime) (eq : Fintype.card G + 1 = h * p)
    (pair : (A, B) ∈ legendrePairs p G) (t : G) (ne : t ≠ 1) :
    SplitsIntoCycles (2 * h) p (correctedList A B t) := by
  apply prime_cycles pp (corrected_row (P := (A, B)) pair.1 pair.2.1 t) (corrected_zero pair ne)
  rw [Fintype.card_sum, Fintype.card_option, eq, ← two_mul, mul_assoc]

end ConductorDescent.Interval
