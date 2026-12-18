module

public import ConductorDescent.SmallNorm.SevenBlocks
import ConductorDescent.SmallNorm.FullCycle
import ConductorDescent.Interval.ListCycles

/-!
# Remaining length partitions for least prime seven

The two projections leave only three possible triples and three possible
pairs in a vanishing row. In particular all lengths through twenty and
also twenty-three are excluded for arbitrary finite groups.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k q : ℕ} {X Y : Multiset ℂ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)}

/-- The residual prime partitions of a vanishing row. -/
@[expose]
def SevenFirst (k : ℕ) (X : Multiset ℂ) : Prop :=
  ((X.card = 21 ∨ X.card = 25 ∨ X.card = 27) ∧ Three k 7 7 (X.card - 14) X) ∨
  (X.card = 22 ∧ Two k 11 11 X) ∨
  (X.card = 24 ∧ Two k 11 13 X) ∨
  (X.card = 26 ∧ Two k 13 13 X)

/-- The residual partitions after removing the three or four seventh roots. -/
@[expose]
def SevenRest (k : ℕ) (Y : Multiset ℂ) : Prop :=
  (Y.card = 18 ∧ Two k 7 11 Y) ∨
  (Y.card = 20 ∧ Two k 7 13 Y) ∨
  (Y.card = 21 ∧ Three k 7 7 7 Y) ∨
  (Y.card = 22 ∧ Two k 11 11 Y) ∨
  (Y.card = 24 ∧ (Two k 7 17 Y ∨ Two k 11 13 Y))

private theorem prime_range (qp : q.Prime) (lo : 7 ≤ q) (hi : q ≤ 19) :
    q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
  have test : ∀ i : Fin 20, 7 ≤ i.val → i.val.Prime →
      i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 := by decide
  exact test ⟨q, by omega⟩ lo qp

private theorem odd_seven (ho : Odd k) (least : 7 = k.minFac) (cyc : Cycles k X)
    (odd : Odd X.card) (size : X.card ≤ 27) :
    (X.card.Prime ∧ X.card ∣ k ∧ ∃ a ∈ roots k, X = cycleBag X.card a) ∨
    ((X.card = 21 ∨ X.card = 25 ∨ X.card = 27) ∧ Three k 7 7 (X.card - 14) X) := by
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 7) : X.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    have := seven_gap rp (by omega)
    omega
  rcases odd_partition ho least (by decide) cyc odd (by omega) next with
    one | ⟨r, s, rp, sp, lo, le, sum, form⟩
  · exact .inl one
  have := seven_gap rp lo
  have := prime_range sp (by omega) (by omega)
  obtain rfl : r = 7 := by omega
  exact .inr ⟨by omega, by rw [show X.card - 14 = s by omega]; exact form⟩

private theorem seven_first (ho : Odd k) (least : 7 = k.minFac)
    (size : Fintype.card G ≤ 27) (pair : (A, B) ∈ legendrePairs k G)
    (first : Cycles k (rowBag A)) (part : SeventhPart S)
    (cyc : Cycles k Y) (eq : rowBag B = seventhBag S + Y) : SevenFirst k (rowBag A) := by
  have n := card_rowBag A
  have pos : 0 < (rowBag A).card := by rw [n]; exact Fintype.card_pos
  rcases Nat.even_or_odd (rowBag A).card with even | odd
  · obtain ⟨r, s, rp, sp, lo, le, sum, form⟩ :=
      sorted_two ho least first pos even (by omega)
    have rlist := prime_range rp lo (by omega)
    have large : r ≠ 7 := by
      rintro rfl
      by_cases same : s = 7
      · subst s
        have len := congrArg Multiset.card eq
        rw [card_rowBag, Multiset.card_add, seventh_card] at len
        have cases := part.size
        obtain ⟨q, b, qp, _, hb, tail⟩ := cyc.one_if_short (by omega) (by omega)
        have h := congrArg Multiset.card tail
        rw [card_cycleBag] at h
        exact exclude_single_tail ho least size pair first part qp (by omega) hb (by rw [eq, tail])
      exact exclude_seven_plus ho least size pair sp (by omega) form part cyc eq
    have slist := prime_range sp (by omega) (by omega)
    rcases (show r = 11 ∧ s = 11 ∨ r = 11 ∧ s = 13 ∨ r = 13 ∧ s = 13 by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, form⟩)
    · exact .inr (.inr (.inl ⟨by omega, form⟩))
    exact .inr (.inr (.inr ⟨by omega, form⟩))
  rcases odd_seven ho least first odd (by omega) with ⟨qp, qd, a, ha, form⟩ | triple
  · exact (exclude_full_cycle ho pair (fun _ ht => Interval.corrected_cycles ho least
      (.inr (.inr ⟨le_rfl, size⟩)) pair ht) qp qd ha form).elim
  exact .inl triple

private theorem seven_rest (ho : Odd k) (least : 7 = k.minFac)
    (size : Fintype.card G ≤ 27) (pair : (A, B) ∈ legendrePairs k G)
    (first : Cycles k (rowBag A)) (part : SeventhPart S)
    (cyc : Cycles k Y) (eq : rowBag B = seventhBag S + Y) (lower : 21 ≤ Fintype.card G) :
    SevenRest k Y := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card] at len
  have cases := part.size
  rcases Nat.even_or_odd Y.card with even | odd
  · obtain ⟨r, s, rp, sp, lo, le, sum, form⟩ :=
      sorted_two ho least cyc (by omega) even (by omega)
    have := prime_range rp lo (by omega)
    have := prime_range sp (by omega) (by omega)
    rcases (show r = 7 ∧ s = 11 ∨ r = 7 ∧ s = 13 ∨ r = 11 ∧ s = 11 ∨
        r = 7 ∧ s = 17 ∨ r = 11 ∧ s = 13 by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by omega, form⟩
    · exact .inr (.inl ⟨by omega, form⟩)
    · exact .inr (.inr (.inr (.inl ⟨by omega, form⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by omega, .inl form⟩)))
    exact .inr (.inr (.inr (.inr ⟨by omega, .inr form⟩)))
  rcases odd_seven ho least cyc odd (by omega) with ⟨qp, _, b, hb, tail⟩ | ⟨h, form⟩
  · exact (exclude_single_tail ho least size pair first part qp (by omega) hb
      (by rw [eq, tail, card_cycleBag])).elim
  exact .inr (.inr (.inl ⟨by omega, by rwa [show Y.card - 14 = 7 by omega] at form⟩))

/-- Remaining partitions for a zero row and its phased companion through
order twenty-seven. The companion length is the sum of the two sizes. -/
theorem seven_partitions (ho : Odd k) (least : 7 = k.minFac)
    (size : Fintype.card G ≤ 27) (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    SevenFirst k (rowBag A) ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7), SeventhPart S ∧
      ∃ Y, SevenRest k Y ∧ rowBag (phase a B) = seventhBag S + Y := by
  obtain ⟨first, a, ha, S, part, Y, cyc, eq⟩ := seven_literal ho least size pair zero
  have phased := phase_second ho.pos pair ha
  have layout := seven_first ho least size phased first part cyc eq
  have lower : 21 ≤ Fintype.card G := by
    have := card_rowBag A
    unfold SevenFirst at layout
    omega
  exact ⟨layout, a, ha, S, part, Y, seven_rest ho least size phased first part cyc eq lower, eq⟩

/-- No vanishing row through twenty, or at twenty-three. -/
theorem seven_nonzero (ho : Odd k) (least : 7 = k.minFac)
    (size : Fintype.card G ≤ 20 ∨ Fintype.card G = 23)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  have layout := (seven_partitions ho least (by omega) pair zero).1
  have := card_rowBag A
  unfold SevenFirst at layout
  omega

end ConductorDescent.SmallNorm
