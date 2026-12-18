module

public import ConductorDescent.SmallNorm.SevenPartitions
import ConductorDescent.SmallNorm.Agreements
import ConductorDescent.SmallNorm.ThreeLengths
import ConductorDescent.Interval.ListCycles

/-!
# Excluding vanishing rows at orders twenty-one and twenty-two

In both cases the remainder in the companion must have lengths seven
and eleven. The quotient labels force few lengths at a lag. The full
blocks alone give more agreements than fit at all lags.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ} {S : Finset (Fin 7)}

private theorem common_tail (size : X.card = 21 ∨ X.card = 22) (part : SeventhPart S)
    (rest : SevenRest k Y) (eq : X = seventhBag S + Y) :
    (powerImage 77 X).card ≤ 3 ∧ 60 ≤ agreements 7 X ∧ 121 ≤ agreements 11 X := by
  have len := congrArg Multiset.card eq
  rw [Multiset.card_add, seventh_card] at len
  have cases := part.size
  have tail : Two k 7 11 Y := by
    rcases rest with h | h | h | h | h
    · exact h.2
    all_goals omega
  obtain ⟨_, _, a, _, b, _, form⟩ := tail
  rw [eq, form]
  constructor
  · have h := labels_add 77 (seventhBag S) (cycleBag 7 a + cycleBag 11 b)
    have h₁ := labels_add 77 (cycleBag 7 a) (cycleBag 11 b)
    have := labels_seventh (by decide : 7 ∣ 77) S
    have := labels_cycle (by decide : Nat.Prime 7) (by decide : 7 ∣ 77) a
    have := labels_cycle (by decide : Nat.Prime 11) (by decide : 11 ∣ 77) b
    omega
  constructor
  · have h := agreements_add 7 (seventhBag S) (cycleBag 7 a + cycleBag 11 b)
    have h₁ := agreements_add 7 (cycleBag 7 a) (cycleBag 11 b)
    have h₂ := agreements_lower 7 (cycleBag 11 b)
    rw [card_cycleBag] at h₂
    rw [agreements_cycle (by decide : Nat.Prime 7)] at h₁
    omega
  have h := agreements_add 11 (seventhBag S) (cycleBag 7 a + cycleBag 11 b)
  have h₁ := agreements_add 11 (cycleBag 7 a) (cycleBag 11 b)
  rw [agreements_cycle (by decide : Nat.Prime 11)] at h₁
  omega

private theorem three_sevens (form : Three k 7 7 7 X) :
    (powerImage 77 X).card ≤ 3 ∧ 147 ≤ agreements 7 X := by
  obtain ⟨_, a, _, Y, ⟨_, _, b, _, c, _, bc⟩, eq⟩ := form
  rw [eq, bc]
  have prime : Nat.Prime 7 := by decide
  constructor
  · have := labels_add 77 (cycleBag 7 a) (cycleBag 7 b + cycleBag 7 c)
    have := labels_add 77 (cycleBag 7 b) (cycleBag 7 c)
    have := labels_cycle prime (by decide : 7 ∣ 77) a
    have := labels_cycle prime (by decide : 7 ∣ 77) b
    have := labels_cycle prime (by decide : 7 ∣ 77) c
    omega
  have := agreements_add 7 (cycleBag 7 a) (cycleBag 7 b + cycleBag 7 c)
  have := agreements_add 7 (cycleBag 7 b) (cycleBag 7 c)
  have := agreements_cycle prime a
  have := agreements_cycle prime b
  have := agreements_cycle prime c
  omega

private theorem two_elevens (form : Two k 11 11 X) :
    (powerImage 77 X).card ≤ 2 ∧ 242 ≤ agreements 11 X := by
  obtain ⟨_, _, a, _, b, _, eq⟩ := form
  rw [eq]
  have prime : Nat.Prime 11 := by decide
  have := labels_add 77 (cycleBag 11 a) (cycleBag 11 b)
  have := labels_cycle prime (by decide : 11 ∣ 77) a
  have := labels_cycle prime (by decide : 11 ∣ 77) b
  have := agreements_add 11 (cycleBag 11 a) (cycleBag 11 b)
  have := agreements_cycle prime a
  have := agreements_cycle prime b
  omega

private theorem short_exclusion (ho : Odd k) (least : 7 = k.minFac)
    (size : Fintype.card G = 21 ∨ Fintype.card G = 22)
    (pair : (A, B) ∈ legendrePairs k G) (first : SevenFirst k (rowBag A))
    (part : SeventhPart S) (rest : SevenRest k Y) (eq : rowBag B = seventhBag S + Y) : False := by
  obtain ⟨right, low₇, low₁₁⟩ := common_tail (by rwa [card_rowBag]) part rest eq
  have split (t : G) (ne : t ≠ 1) := Interval.corrected_cycles ho least
    (.inr (.inr ⟨le_rfl, by omega⟩)) pair ne
  have n := card_rowBag A
  rcases first with ⟨h, form⟩ | ⟨h, form⟩ | h | h
  · have len : Fintype.card G = 21 := by omega
    rw [show (rowBag A).card - 14 = 7 by omega] at form
    obtain ⟨left, lo⟩ := three_sevens form
    have cap (t : G) (ne : t ≠ 1) : powerCount 7 1 (rowBag (correctedList A B t)) ≤ 10 := by
      have few := lag_labels ho.pos pair.1 pair.2.1 left right t
      obtain ⟨a, b, c, l, _, hits, _⟩ := length_counts ho.pos
        (lengths_77 ho.pos least (split t ne) few (by decide))
      rw [corrected_length, len] at l
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
    have := agreements_limit ho.pos (A := A) (B := B) pair.1 pair.2.1 _ cap
    omega
  · have len : Fintype.card G = 22 := by omega
    obtain ⟨left, lo⟩ := two_elevens form
    have cap (t : G) (ne : t ≠ 1) : powerCount 11 1 (rowBag (correctedList A B t)) ≤ 16 := by
      have few := lag_labels ho.pos pair.1 pair.2.1 left right t
      obtain ⟨a, b, c, l, use, _, hits⟩ := length_counts ho.pos
        (lengths_77 ho.pos least (split t ne) few (by decide))
      rw [corrected_length, len] at l
      omega
    have := agreements_limit ho.pos (A := A) (B := B) pair.1 pair.2.1 _ cap
    omega
  all_goals omega

/-- No row sum vanishes through order twenty-three with least prime seven. -/
theorem seven_through_23 (ho : Odd k) (least : 7 = k.minFac) (size : Fintype.card G ≤ 23)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  by_cases early : Fintype.card G ≤ 20 ∨ Fintype.card G = 23
  · exact seven_nonzero ho least early pair
  intro zero
  obtain ⟨first, a, ha, S, part, Y, rest, eq⟩ := seven_partitions ho least (by omega) pair zero
  exact short_exclusion ho least (by omega) (phase_second ho.pos pair ha) first part rest eq

end ConductorDescent.SmallNorm
