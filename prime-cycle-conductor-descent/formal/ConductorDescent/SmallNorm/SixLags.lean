module

public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.Statements.Cycles
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.SplitFourteen
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# The corrected lists at order six

A fourteen-term list that splits has lengths 7 + 7, 3 + 11, or
3 + 3 + 3 + 5. Here the repeated correction gives the splitting
at each nonidentity lag. SixSevenths uses these cases to compute
the projected sum.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G]
  {A B : G → ℂ} {X : Multiset ℂ}

theorem six_lags (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (pair : (A, B) ∈ legendrePairs k G) (t : G) (ne : t ≠ 1) :
    Cycles k (rowBag (correctedList A B t)) := by
  have row := Interval.corrected_row (P := (A, B)) pair.1 pair.2.1 t
  exact split_fourteen ho (least.symm ▸ Nat.minFac_dvd k) (letters_rowBag _ row)
    (Interval.corrected_zero pair ne) (by rw [Interval.corrected_length, size])
    (fun _ => repeated_correction A B t)

private theorem no_three (ho : Odd k) (h : LengthCycles k (· ≠ 3) X)
    (size : X.card = 14) : Two k 7 7 X := by
  have low (p : ℕ) (pp : p.Prime) (dv : p ∣ k) (ne : p ≠ 3) : 5 ≤ p := by
    have := pp.two_le
    obtain ⟨i, hi⟩ := ho.of_dvd_nat dv
    omega
  cases h with
  | nil => simp at size
  | cons p a pp pd ha ne tail =>
    rw [Multiset.card_add, card_cycleBag] at size
    have := low p pp pd ne
    rcases tail.at_most_one low (by omega) with e | ⟨q, b, qp, qd, hb, hn, e⟩
    · rw [e, Multiset.card_zero, add_zero] at size
      subst p
      exact ((by decide : ¬ Nat.Prime 14) pp).elim
    rw [e, card_cycleBag] at size
    have := low q qp qd hn
    have test : ∀ i : Fin 10, i.val.Prime → 5 ≤ i.val → i.val = 5 ∨ i.val = 7 := by decide
    have hp := test ⟨p, by omega⟩ pp (low p pp pd ne)
    have hq := test ⟨q, by omega⟩ qp (low q qp qd hn)
    simp only at hp hq
    obtain rfl : p = 7 := by omega
    obtain rfl : q = 7 := by omega
    exact ⟨pd, qd, a, ha, b, hb, by rw [e]⟩

theorem fourteen_lengths (ho : Odd k) (least : 3 = k.minFac) (cyc : Cycles k X)
    (size : X.card = 14) :
    Two k 7 7 X ∨ Two k 3 11 X ∨
      (3 ∣ k ∧ ∃ a ∈ roots k, ∃ Y, Three k 3 3 5 Y ∧ X = cycleBag 3 a + Y) := by
  rcases extract_cycle cyc 3 with ⟨a, ha, Y, tail, eq⟩ | rest
  swap
  · exact .inl (no_three ho rest size)
  have dv : 3 ∣ k := by rw [least]; exact Nat.minFac_dvd _
  have len : Y.card = 11 := by rw [eq, Multiset.card_add, card_cycleBag] at size; omega
  have bound (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 3) : Y.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega
  rcases odd_partition ho least (by decide) tail (by rw [len]; decide) (by omega) bound with
    ⟨_, d, b, hb, e⟩ | ⟨r, s, rp, sp, lo, le, sum, form⟩
  · rw [len] at d e
    exact .inr (.inl ⟨dv, d, a, ha, b, hb, by rw [eq, e]⟩)
  have nr : r ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ rp)
  obtain rfl : r = 3 := by omega
  obtain rfl : s = 5 := by omega
  exact .inr (.inr ⟨dv, a, ha, Y, form, eq⟩)

end ConductorDescent.SmallNorm
