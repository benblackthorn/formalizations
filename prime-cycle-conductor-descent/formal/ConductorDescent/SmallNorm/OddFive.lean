module

public import ConductorDescent.SmallNorm.FivePartitions
import ConductorDescent.SmallNorm.LargeTail
import ConductorDescent.SmallNorm.SingleTail

/-!
# Remaining zero-row cases at fifteen and seventeen

The single large blocks have been excluded. The three remaining
inventories all involve only blocks of sizes five and seven, with
one partial seven or three punctured pentagons.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The remaining row shapes on the two odd groups. -/
@[expose]
def OddFiveRows (k n : ℕ) (S : Finset (Fin 7)) (X Y : Multiset ℂ) : Prop :=
  (n = 15 ∧ Three k 5 5 5 X ∧ S.card = 3 ∧
    ∃ Z, Two k 5 7 Z ∧ Y = seventhBag S + Z) ∨
  (n = 17 ∧ Three k 5 5 7 X ∧
    ((S.card = 3 ∧ ∃ Z, Two k 7 7 Z ∧ Y = seventhBag S + Z) ∨
      (S.card = 4 ∧ ∃ b ∈ roots k, Y = punctures 5 (seventhBag Sᶜ) + cycleBag 5 b)))

theorem odd_five_rows (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 15 ∨ Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    7 ∣ k ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7), SeventhPart S ∧
      OddFiveRows k (Fintype.card G) S (rowBag A) (rowBag (phase a B)) := by
  obtain ⟨sd, layout, a, ha, S, part, form⟩ := five_partitions ho least (by omega) pair zero
  refine ⟨sd, a, ha, S, part, ?_⟩
  have first : FiveOdd k (rowBag A) := layout.resolve_left (by
    intro h
    have := card_rowBag A
    unfold FiveEven at h
    omega)
  have early (len : Fintype.card G = 15) : Three k 5 5 5 (rowBag A) := by
    have := card_rowBag A
    rcases first with h | h | h
    · exact h.2
    all_goals omega
  have late (len : Fintype.card G = 17) : Three k 5 5 7 (rowBag A) := by
    have := card_rowBag A
    rcases first with h | h | h
    · omega
    · exact h.2
    omega
  have len := card_rowBag (phase a B)
  have cases := part.size
  rcases form with ⟨Y, h, eq⟩ | marked
  · rw [eq, Multiset.card_add, seventh_card] at len
    rcases h with h | h | h | h | h | ⟨four, q, _, b, hb, tail⟩
    · omega
    · exact .inl ⟨by omega, early (by omega), by omega, Y, h.2, eq⟩
    · exact .inr ⟨by omega, late (by omega), .inl ⟨by omega, Y, h.2, eq⟩⟩
    · omega
    · omega
    have qp : Y.card.Prime := by rcases q with e | e <;> rw [e] <;> decide
    exact (exclude_large_tail ho least (by omega) (phase_second ho.pos pair ha)
      first four qp (by omega) hb (eq.trans (congrArg (seventhBag S + ·) tail))).elim
  rcases marked with h | ⟨four, b, hb, h | h⟩ | h
  · omega
  · exact .inr ⟨by omega, late (by omega), .inr ⟨four, b, hb, h.2⟩⟩
  all_goals omega

end ConductorDescent.SmallNorm
