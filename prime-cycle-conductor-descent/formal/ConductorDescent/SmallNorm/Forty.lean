module

public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.Statements.Cycles
import ConductorDescent.SmallNorm.MinimalSplitting
import ConductorDescent.Boundary.Slices
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# The forty-letter split at least prime five

A nonempty vanishing part costs at least five letters and cannot cost
six. In a sum of even length through forty, this leaves at most
thirty-three or precisely thirty-five. For minimal sums use the two
added ones in the corrected list.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {X : Multiset ℂ}

private theorem part_size (ho : Odd k) (least : 5 = k.minFac)
    (letters : AllLetters k X) (zero : X.sum = 0) (ne : X ≠ 0) :
    5 ≤ X.card ∧ X.card ≠ 6 := by
  by_cases large : 6 < X.card
  · omega
  have c := short_zero_cycles ho least _ letters (by omega) zero
  obtain ⟨q, a, qp, qd, _, eq⟩ := c.one_if_short (Multiset.card_pos.mpr ne) (by omega)
  have low := Nat.minFac_le_of_dvd qp.two_le qd
  obtain ⟨i, odd⟩ := ho.of_dvd_nat qd
  rw [eq, card_cycleBag]
  omega

private theorem split_parts (ho : Odd k) (least : 5 = k.minFac)
    (letters : AllLetters k X) (zero : X.sum = 0)
    (even : X.card = 35 ∨ Even X.card)
    (window : MinimalWindow X) : Cycles k X := by
  induction X using WellFounded.induction (measure Multiset.card).wf with
  | h X lower =>
    by_cases min : MinimalVanish X
    · exact minimal_split ho.pos least.le letters min window
    obtain ⟨Y, le, sum, ne, diff⟩ : ∃ Y ≤ X, Y.sum = 0 ∧ Y ≠ 0 ∧ Y ≠ X := by
      by_contra! h
      exact min ⟨zero, fun Z l z => or_iff_not_imp_left.mpr (h Z l z)⟩
    obtain ⟨Z, form⟩ := exists_add_of_le le
    have nonempty : Z ≠ 0 := fun nil => diff (by rw [form, nil, add_zero])
    rw [form, Multiset.sum_add, sum, zero_add] at zero
    have left : AllLetters k Y := fun z hz => letters _ (Multiset.mem_of_le le hz)
    have right : AllLetters k Z := fun z hz => letters _ (Multiset.mem_of_le
      (le_add_self.trans_eq form.symm) hz)
    have := part_size ho least left sum ne
    have := part_size ho least right zero nonempty
    have len := congrArg Multiset.card form
    rw [Multiset.card_add] at len
    have small := window.1
    simp only [Nat.even_iff] at even
    have sub (W : Multiset ℂ) (legal : AllLetters k W) (van : W.sum = 0)
        (lt : W.card < X.card) (bound : W.card < 34 ∨ W.card = 35) : Cycles k W := by
      rcases bound with short | exactSize
      · exact Interval.cycles_below_threshold ho.pos legal
          (Interval.below_threshold ho least (.inr (.inl ⟨rfl, short⟩))) van
      exact lower W lt legal van (.inl exactSize) ⟨by omega, .inl exactSize⟩
    rw [form]
    exact (sub Y left sum (by omega) (by omega)).add (sub Z right zero (by omega) (by omega))

/-- Repetition suffices for an even vanishing sum of weight at most forty.
No restriction is needed on the other prime factors of the alphabet. -/
theorem split_forty (ho : Odd k) (least : 5 = k.minFac) (letters : AllLetters k X)
    (small : X.card ≤ 40) (even : Even X.card) (repeated : ¬ X.Nodup) (zero : X.sum = 0) :
    Cycles k X :=
  split_parts ho least letters zero (.inr even) ⟨small, .inr repeated⟩

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The two correction terms are distinct occurrences of the same letter. -/
theorem repeated_correction (A B : G → ℂ) (t : G) :
    ¬ (rowBag (correctedList A B t)).Nodup := by
  intro distinct
  have bad := (Multiset.nodup_map_iff_inj_on univ.nodup).mp distinct
    (.inl none) (mem_univ_val _) (.inr none) (mem_univ_val _) rfl
  contradiction

/-- Up to order 19, if the least prime is five, each corrected nonidentity lag splits. -/
theorem five_lags (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G) (t : G) (ne : t ≠ 1) :
    Cycles k (rowBag (correctedList A B t)) := by
  have row := Interval.corrected_row (P := (A, B)) pair.1 pair.2.1 t
  exact split_forty ho least (letters_rowBag _ row) (by rw [Interval.corrected_length]; omega)
    (by rw [Interval.corrected_length]; exact even_two_mul _) (repeated_correction A B t)
    (Interval.corrected_zero pair ne)

end ConductorDescent.SmallNorm
