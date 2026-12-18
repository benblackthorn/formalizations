module

public import ConductorDescent.SmallNorm.FiveRows
public import ConductorDescent.SmallNorm.FiveLengths
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.FullCycle
import ConductorDescent.SmallNorm.Ten
import ConductorDescent.SmallNorm.SingleTail

/-!
# Row partitions for least prime five through order nineteen

A single cycle is excluded on the vanishing side. A single cycle next
to a three-set in the companion is excluded by the trace test. With a
four-set it must have length eleven or thirteen.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {X Y : Multiset ℂ} {S : Finset (Fin 7)}
  {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The remainder after removing the literal seventh roots. -/
@[expose]
def FiveRest (k : ℕ) (S : Finset (Fin 7)) (Y : Multiset ℂ) : Prop :=
  (Y.card = 10 ∧ Two k 5 5 Y) ∨
  (Y.card = 12 ∧ Two k 5 7 Y) ∨
  (Y.card = 14 ∧ Two k 7 7 Y) ∨
  (Y.card = 16 ∧ Two k 5 11 Y) ∨
  (Y.card = 15 ∧ Three k 5 5 5 Y) ∨
  (S.card = 4 ∧ (Y.card = 11 ∨ Y.card = 13) ∧ Y.card ∣ k ∧
    ∃ b ∈ roots k, Y = cycleBag Y.card b)

/-- A pair of blocks or a triple in the first row. -/
theorem five_first (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G) (first : Cycles k (rowBag A)) :
    FiveEven k (rowBag A) ∨ FiveOdd k (rowBag A) := by
  rcases Nat.even_or_odd (rowBag A).card with even | odd
  · exact .inl (five_even ho least first (by rw [card_rowBag]; exact Fintype.card_pos)
      even (by rwa [card_rowBag]))
  rcases five_odd ho least first odd (by rwa [card_rowBag]) with ⟨qp, qd, a, ha, eq⟩ | three
  · exact (exclude_full_cycle ho pair (five_lags ho least size pair) qp qd ha eq).elim
  exact .inr three

private theorem five_rest (ho : Odd k) (least : 5 = k.minFac) (sd : 7 ∣ k)
    (size : Fintype.card G ≤ 19) (lo : 10 ≤ Fintype.card G)
    (pair : (A, B) ∈ legendrePairs k G) (first : Cycles k (rowBag A))
    (part : SeventhPart S) (cyc : Cycles k Y) (eq : rowBag B = seventhBag S + Y) :
    FiveRest k S Y := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card] at len
  have cases := part.size
  rcases Nat.even_or_odd Y.card with even | odd
  · rcases five_even ho least cyc (by omega) even (by omega) with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    omega
  rcases five_odd ho least cyc odd (by omega) with ⟨qp, qd, b, hb, form⟩ | triple
  · have := prime_to_sixteen qp (by omega) (by omega)
    by_cases seven : Y.card = 7
    · rw [seven] at form
      have h : Fintype.card G ≠ 11 := by
        have layout := five_first ho least size pair first
        have := card_rowBag A
        unfold FiveEven FiveOdd at layout
        omega
      exact (exclude_ten ho least (by omega) pair first hb (by rw [eq, form])).elim
    have high : 7 < Y.card := by omega
    have four : S.card = 4 := by
      by_contra ne
      exact single_tail ho least.le sd (.inr (by omega)) pair (five_lags ho least size pair)
        first part qp high hb (by rw [eq, form, card_cycleBag])
    exact .inr (.inr (.inr (.inr (.inr ⟨four, by omega, qd, b, hb, form⟩))))
  rcases triple with h | h | h
  · exact .inr (.inr (.inr (.inr (.inl h))))
  all_goals omega

/-- Necessary paired inventories, with one common cardinality for both rows. -/
theorem five_partitions (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    7 ∣ k ∧ (FiveEven k (rowBag A) ∨ FiveOdd k (rowBag A)) ∧
      ∃ a ∈ roots k, ∃ S : Finset (Fin 7), SeventhPart S ∧
        ((∃ Y, FiveRest k S Y ∧ rowBag (phase a B) = seventhBag S + Y) ∨
          MarkedFive k S (rowBag (phase a B))) := by
  obtain ⟨sd, first, a, ha, S, part, form⟩ := five_companion ho least size pair zero
  have layout := five_first ho least size pair first
  have low : 10 ≤ Fintype.card G := by
    have := card_rowBag A
    unfold FiveEven FiveOdd at layout
    omega
  refine ⟨sd, layout, a, ha, S, part, ?_⟩
  rcases form with ⟨Y, cyc, eq⟩ | marked
  · exact .inl ⟨Y, five_rest ho least sd size low (phase_second ho.pos pair ha)
      first part cyc eq, eq⟩
  exact .inr marked

end ConductorDescent.SmallNorm
