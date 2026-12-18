module

public import ConductorDescent.Statements.NineteenCompanions
import ConductorDescent.Support.Nineteen.CompanionTypes
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.SmallNorm.FiveRows
import ConductorDescent.SmallNorm.FiveLengths
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Boundary.Partition

/-!
# Completing and marking a physical companion
-/

public section

namespace ConductorDescent.Statements

open Order19

open Boundary
open SmallNorm (five_form five_even five_odd seventh_card seventh_letters seventh_complete)

variable {k : ℕ} {B : Row} {S : Finset (Fin 7)}

private theorem physical_companions (ho : Odd k) (least : 5 = k.minFac) (sd : 7 ∣ k)
    (part : SmallNorm.SeventhPart S) (letters : IsRow k B)
    (sum : rowSum B = (seventhBag S).sum) :
    PrimePartition k (rowBag B + seventhBag Sᶜ) ∧
      SmallNorm.NineteenCompanion k S (rowBag B) := by
  have len : (rowBag B).card = 19 := (card_rowBag B).trans size_time
  have options := part.size
  have all := letters_rowBag B letters
  constructor
  · rw [add_comm]
    apply Cycles.partition
    apply Interval.cycles_below_threshold ho.pos
    · exact fun z h => (Multiset.mem_add.mp h).elim (seventh_letters sd _ z) (all _)
    · apply Interval.below_threshold ho least
      rw [Multiset.card_add,len,seventh_card,Finset.card_compl,Fintype.card_fin]
      exact .inr (.inl ⟨rfl,by omega⟩)
    · change (seventhBag Sᶜ + rowBag B).sum = 0
      change (rowBag B).sum = _ at sum
      rw [Multiset.sum_add,sum,← Multiset.sum_add,seventh_complete]
      exact cycle_sum (by decide) _
  rcases five_form ho least sd len.le part all sum with ⟨Y,cyc,eq⟩ | marked
  · rw [eq,Multiset.card_add,seventh_card] at len
    rcases options with three | four
    · have n : Y.card = 16 := by omega
      have even : Even Y.card := by rw [n]; decide
      rcases five_even ho least cyc (by omega) even (by omega) with h | h | h | h | h
      · omega
      · omega
      · omega
      · exact .inl ⟨three,Y,h.2,eq⟩
      omega
    have n : Y.card = 15 := by omega
    have odd : Odd Y.card := by rw [n]; decide
    rcases five_odd ho least cyc odd (by omega) with prime | h | h | h
    · exact ((by decide : ¬ Nat.Prime 15) (n ▸ prime.1)).elim
    · exact .inr (.inl ⟨four,Y,h.2,eq⟩)
    all_goals omega
  rcases marked with h | ⟨four,b,hb,h | h⟩ | h
  · omega
  · omega
  · exact .inr (.inr ⟨four,b,hb,h.2⟩)
  omega

/-- Completing the companion by adding the complementary seventh roots gives
a vanishing list of length 23 or 22, respectively, with the stated physical rows. -/
theorem companion_completions_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → 7 ∣ k → ∀ S, DifferenceTriple S →
    ∀ B : Row, IsRow k B →
      (rowSum B = (seventhBag S).sum →
        (rowBag B + seventhBag Sᶜ).card = 23 ∧
        PrimePartition k (rowBag B + seventhBag Sᶜ) ∧ B₁ k S B) ∧
      (rowSum B = (seventhBag Sᶜ).sum →
        (rowBag B + seventhBag S).card = 22 ∧
        PrimePartition k (rowBag B + seventhBag S) ∧ (B₂ k S B ∨ B₃ k S B)) := by
  intro k ho least sd S hs B letters
  constructor
  · intro sum
    obtain ⟨p,h⟩ := physical_companions ho least sd hs.part letters sum
    refine ⟨?_,p,first_companion h hs.1⟩
    rw [Multiset.card_add,card_rowBag,size_time,seventh_card,
      Finset.card_compl,Fintype.card_fin,hs.1]
  intro sum
  obtain ⟨p,h⟩ := physical_companions ho least sd hs.complement letters sum
  rw [compl_compl] at p
  refine ⟨?_,p,later_companion h hs.1⟩
  rw [Multiset.card_add,card_rowBag,size_time,seventh_card,hs.1]

theorem companion_completions_at_nineteen_statement : CompanionCompletionsAtNineteen :=
  companion_completions_at_nineteen

end ConductorDescent.Statements
