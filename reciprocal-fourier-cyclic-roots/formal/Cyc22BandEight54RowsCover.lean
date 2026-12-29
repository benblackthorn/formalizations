module

public import Cyc22BandEight54RowsData
public import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Fin.Basic
public import Cyc22ClosedSlotSelectors

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "F₁₁" => ZMod 11

open RF.C22ClosedSlotSelectors (rowStep462)

/-- Binary score with the smallest residue in the most significant position. -/
@[expose] def setScore := @RF.C22ClosedSlotSelectors.bits11

private def test (r : Fin 462) : Prop :=
  (longSet r).card = 5 ∧ (r.val < 461 → setScore (longSet (rowStep462 r)) < setScore (longSet r))

private instance test_dec (r : Fin 462) : Decidable (test r) := by
  unfold test
  infer_instance

private theorem part00 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 0 j) := by decide
private theorem part01 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 1 j) := by decide
private theorem part02 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 2 j) := by decide
private theorem part03 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 3 j) := by decide
private theorem part04 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 4 j) := by decide
private theorem part05 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 5 j) := by decide
private theorem part06 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 6 j) := by decide
private theorem part07 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 7 j) := by decide
private theorem part08 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 8 j) := by decide
private theorem part09 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 9 j) := by decide
private theorem part10 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 10 j) := by decide
private theorem part11 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 11 j) := by decide
private theorem part12 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 12 j) := by decide
private theorem part13 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 13 j) := by decide
private theorem part14 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 14 j) := by decide
private theorem part15 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 15 j) := by decide
private theorem part16 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 16 j) := by decide
private theorem part17 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 17 j) := by decide
private theorem part18 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 18 j) := by decide
private theorem part19 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 19 j) := by decide
private theorem part20 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 20 j) := by decide
private theorem part21 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 21 j) := by decide
private theorem part22 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 22 j) := by decide
private theorem part23 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 23 j) := by decide
private theorem part24 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 24 j) := by decide
private theorem part25 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 25 j) := by decide
private theorem part26 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 26 j) := by decide
private theorem part27 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 27 j) := by decide
private theorem part28 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 28 j) := by decide
private theorem part29 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 29 j) := by decide
private theorem part30 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 30 j) := by decide
private theorem part31 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 31 j) := by decide
private theorem part32 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 32 j) := by decide
private theorem part33 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 33 j) := by decide
private theorem part34 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 34 j) := by decide
private theorem part35 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 35 j) := by decide
private theorem part36 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 36 j) := by decide
private theorem part37 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 37 j) := by decide
private theorem part38 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 38 j) := by decide
private theorem part39 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 39 j) := by decide
private theorem part40 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 40 j) := by decide
private theorem part41 : ∀ j : Fin 11, test (NoHole64.FullSigned.rowSlot 41 j) := by decide

private theorem tested : ∀ r, test r := by
  apply NoHole64.FullSigned.rowBlocks
  intro i
  fin_cases i
  · exact part00
  · exact part01
  · exact part02
  · exact part03
  · exact part04
  · exact part05
  · exact part06
  · exact part07
  · exact part08
  · exact part09
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part38
  · exact part39
  · exact part40
  · exact part41

theorem long_size (r : Fin 462) : (longSet r).card = 5 := (tested r).1

theorem long_injective : Function.Injective longSet := by
  have h : StrictAnti (fun r : Fin 462 => setScore (longSet r)) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    have e := (tested i.castSucc).2 i.isLt
    have next : rowStep462 i.castSucc = i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [next] at e
    exact e
  exact fun _ _ e => h.injective (congrArg setScore e)

/-- Sorted, distinct and of full binomial cardinality. -/
theorem long_covers {S : Finset F₁₁} (hc : S.card = 5) :
    ∃ r : Fin 462, longSet r = S := by
  have eq : Finset.univ.image longSet =
      Finset.powersetCard 5 (Finset.univ : Finset F₁₁) := by
    apply Finset.eq_of_subset_of_card_le
    · intro A h
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,long_size r⟩
    · rw [Finset.card_powersetCard,Finset.card_univ,ZMod.card,
        Finset.card_image_of_injective _ long_injective,Finset.card_univ,Fintype.card_fin]
      decide
  have mem : S ∈ Finset.univ.image longSet := by
    rw [eq]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp mem
  exact ⟨r,hr⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
