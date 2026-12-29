module

public import Order25PrintedFibreCountCompatibility
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Order25FifthProfileLaw
import Order25ProfileLexRoster
import Order25Profile00112Ticket00

/-! Exhibit profiles with equal ordinary counts and no common ordinary class. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open ProfileData (Offsets panel)
open LegendrePairs.Order25.Lines.Orbit (mass)
open LegendrePairs.Order25.Lines.Orbit.Pointed (OrdinaryFibre local_average_indexed)

/-- The original zero offset gives a concrete class in each of the ten fibres. -/
theorem ordinary_profile_nonempty (i : Fin 10) :
    Nonempty (OrdinaryFibre (printedProfile i)) ∧
      LegendrePairs.Order25.FifthCensus.ordinary
        (panel (printedProfile i) 0) (panel (printedProfile i) 0) :=
  ⟨⟨Quot.mk _ (0 : Offsets)⟩,ProfileData.self _ _⟩

private theorem exclude_exchange (w : Fin 2 → ℕ) (count : ℕ)
    (average : ∑ i, w i = 2 * count) (first : w 0 = 78125) (bad : count = 20375) :
    False := by
  rw [Fin.sum_univ_two, first, bad] at average
  have lower : 78125 ≤ (2 : ℕ) * 20375 :=
    le_trans (Nat.le_add_right _ _) (le_of_eq average)
  exact (by decide : ¬ ((78125 : ℕ) ≤ 2 * 20375)) lower

/-- Exchange 00112 and 00121. The aggregate is unchanged but the proposed
00112 count is too small even for the contribution of its first actor.
No exact class-count theorem or second ticket is needed for this refutation. -/
theorem ordinary_count_exchange_refuted :
    ¬ (∀ i : Fin 10, Nat.card (OrdinaryFibre (printedProfile i)) =
      (![5536,25850,12250,39375,20375,39375,39375,78125,19700,4080] : Fin 10 → ℕ) i) := by
  intro exchanged
  have bad : Nat.card (OrdinaryFibre (printedProfile 4)) = 20375 := exchanged 4
  have first : mass (idx00112.symm 0).val Labels00112 = 78125 :=
    checked00112Ticket00.weight.trans (by decide)
  have count := congrArg (fun f => Nat.card (OrdinaryFibre f)) (read_printed_palette 4)
  exact exclude_exchange (fun i => mass (idx00112.symm i).val Labels00112) _
    (local_average_indexed Labels00112 idx00112) first (count.trans bad)

/-- Equal numerical rows need not give equal ordinary classes. The 00112
word uses only three directions, while 00123 uses four. No input permutation
or output renormalization can separate two copies of the same direction. -/
theorem equal_ordinary_profile_transport_refuted (D E : Offsets) :
    ¬ LegendrePairs.Order25.FifthCensus.ordinary
      (panel (printedProfile 4) D) (panel (printedProfile 6) E) := by
  intro e
  obtain ⟨g,hg,_⟩ := (ProfileData.classify _ _ D E).mp e
  obtain ⟨a,ha⟩ :=
    (same_profile_iff_wordPull (printedProfile 4) (printedProfile 6)).mp ⟨g,hg⟩
  rw [printed_input_read 4,printed_input_read 6,← computedPull_eq] at ha
  have collision : ∀ p q : F, ∃ i j : F,
      printedInput 4 (p*i+q) = printedInput 4 (p*j+q) ∧
      printedInput 6 i ≠ printedInput 6 j := by decide
  obtain ⟨i,j,eq,ne⟩ := collision a.2.1.val a.2.2
  have same : computedPull a (printedInput 4) i = computedPull a (printedInput 4) j :=
    congrArg (fun d : Fin 6 => computedSymbol (a.1.trans (lexPerm d))) eq
  exact ne ((congrFun ha i).symm.trans (same.trans (congrFun ha j)))

/-- Both ordinary counts are 39,375, but even a single shared class is impossible. -/
theorem same_ordinary_count_no_common_class :
    Nat.card (OrdinaryFibre (printedProfile 4)) = 39375 ∧
    Nat.card (OrdinaryFibre (printedProfile 6)) = 39375 ∧
    ¬ ∃ D E : Offsets, LegendrePairs.Order25.FifthCensus.ordinary
      (panel (printedProfile 4) D) (panel (printedProfile 6) E) := by
  refine ⟨ordinary00112_card,ordinary00123_card,?_⟩
  rintro ⟨D,E,h⟩
  exact equal_ordinary_profile_transport_refuted D E h

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
