module

public import Cyc22BandSevenMajorityFiveRows
import Cyc22BandEight64FullSignedLongCover
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.BooleanAlgebra

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64.FullSigned (rowSlot rowBlocks)

/-- Five long residues in the selected majority-five row. -/
@[expose] def longSet (r : Fin 462) : Finset F₁₁ :=
  Finset.univ.image (fun i => (longValues r i : F₁₁))

theorem row_read (r : Fin 462) :
    Finset.univ.image (fun i : Fin 5 => (rowExponents r (i.castAdd 2) : F₁₁)) =
      longSet r := by
  simp only [rowExponents,Fin.addCases_left,longSet]

theorem dyad_read (r : Fin 462) :
    (rowExponents r 5 : F₁₁) = 1 ∧ (rowExponents r 6 : F₁₁) = -1 := by
  change ((1 : ℕ) : F₁₁) = 1 ∧ ((10 : ℕ) : F₁₁) = -1
  decide

/-- The six-set table at the reversed index is the *complement*
in F₁₁, not a second enumeration assumption. -/
private def test (r : Fin 462) : Prop :=
  longSet r = (BandEight.NoHole64.FullSigned.longSet (Fin.rev r))ᶜ

private instance test_dec (r : Fin 462) : Decidable (test r) := by
  unfold test
  infer_instance

private theorem part00 : ∀ j : Fin 11, test (rowSlot 0 j) := by decide
private theorem part01 : ∀ j : Fin 11, test (rowSlot 1 j) := by decide
private theorem part02 : ∀ j : Fin 11, test (rowSlot 2 j) := by decide
private theorem part03 : ∀ j : Fin 11, test (rowSlot 3 j) := by decide
private theorem part04 : ∀ j : Fin 11, test (rowSlot 4 j) := by decide
private theorem part05 : ∀ j : Fin 11, test (rowSlot 5 j) := by decide
private theorem part06 : ∀ j : Fin 11, test (rowSlot 6 j) := by decide
private theorem part07 : ∀ j : Fin 11, test (rowSlot 7 j) := by decide
private theorem part08 : ∀ j : Fin 11, test (rowSlot 8 j) := by decide
private theorem part09 : ∀ j : Fin 11, test (rowSlot 9 j) := by decide
private theorem part10 : ∀ j : Fin 11, test (rowSlot 10 j) := by decide
private theorem part11 : ∀ j : Fin 11, test (rowSlot 11 j) := by decide
private theorem part12 : ∀ j : Fin 11, test (rowSlot 12 j) := by decide
private theorem part13 : ∀ j : Fin 11, test (rowSlot 13 j) := by decide
private theorem part14 : ∀ j : Fin 11, test (rowSlot 14 j) := by decide
private theorem part15 : ∀ j : Fin 11, test (rowSlot 15 j) := by decide
private theorem part16 : ∀ j : Fin 11, test (rowSlot 16 j) := by decide
private theorem part17 : ∀ j : Fin 11, test (rowSlot 17 j) := by decide
private theorem part18 : ∀ j : Fin 11, test (rowSlot 18 j) := by decide
private theorem part19 : ∀ j : Fin 11, test (rowSlot 19 j) := by decide
private theorem part20 : ∀ j : Fin 11, test (rowSlot 20 j) := by decide
private theorem part21 : ∀ j : Fin 11, test (rowSlot 21 j) := by decide
private theorem part22 : ∀ j : Fin 11, test (rowSlot 22 j) := by decide
private theorem part23 : ∀ j : Fin 11, test (rowSlot 23 j) := by decide
private theorem part24 : ∀ j : Fin 11, test (rowSlot 24 j) := by decide
private theorem part25 : ∀ j : Fin 11, test (rowSlot 25 j) := by decide
private theorem part26 : ∀ j : Fin 11, test (rowSlot 26 j) := by decide
private theorem part27 : ∀ j : Fin 11, test (rowSlot 27 j) := by decide
private theorem part28 : ∀ j : Fin 11, test (rowSlot 28 j) := by decide
private theorem part29 : ∀ j : Fin 11, test (rowSlot 29 j) := by decide
private theorem part30 : ∀ j : Fin 11, test (rowSlot 30 j) := by decide
private theorem part31 : ∀ j : Fin 11, test (rowSlot 31 j) := by decide
private theorem part32 : ∀ j : Fin 11, test (rowSlot 32 j) := by decide
private theorem part33 : ∀ j : Fin 11, test (rowSlot 33 j) := by decide
private theorem part34 : ∀ j : Fin 11, test (rowSlot 34 j) := by decide
private theorem part35 : ∀ j : Fin 11, test (rowSlot 35 j) := by decide
private theorem part36 : ∀ j : Fin 11, test (rowSlot 36 j) := by decide
private theorem part37 : ∀ j : Fin 11, test (rowSlot 37 j) := by decide
private theorem part38 : ∀ j : Fin 11, test (rowSlot 38 j) := by decide
private theorem part39 : ∀ j : Fin 11, test (rowSlot 39 j) := by decide
private theorem part40 : ∀ j : Fin 11, test (rowSlot 40 j) := by decide
private theorem part41 : ∀ j : Fin 11, test (rowSlot 41 j) := by decide

private theorem tested : ∀ r, test r := by
  apply rowBlocks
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

theorem long_size (r : Fin 462) : (longSet r).card = 5 := by
  rw [show longSet r = _ from tested r,Finset.card_compl,
    BandEight.NoHole64.FullSigned.long_size,ZMod.card]

theorem long_injective : Function.Injective longSet := by
  intro i j e
  rw [show longSet i = _ from tested i,show longSet j = _ from tested j] at e
  apply Fin.rev_injective
  apply BandEight.NoHole64.FullSigned.long_injective
  simpa only [compl_compl] using congrArg (fun S : Finset F₁₁ => Sᶜ) e

theorem long_covers {S : Finset F₁₁} (hc : S.card = 5) :
    ∃ r : Fin 462, longSet r = S := by
  have h : (Sᶜ).card = 6 := by rw [Finset.card_compl,ZMod.card,hc]
  obtain ⟨i,hi⟩ := BandEight.NoHole64.FullSigned.long_covers h
  refine ⟨Fin.rev i,?_⟩
  rw [show longSet (Fin.rev i) = _ from tested _,Fin.rev_rev,hi,compl_compl]

theorem long_inj (r : Fin 462) :
    Function.Injective (fun i : Fin 5 => (rowExponents r (i.castAdd 2) : F₁₁)) := by
  let f (i : Fin 5) : F₁₁ := rowExponents r (i.castAdd 2)
  have hc : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 5)).card := by
    change (Finset.univ.image
      (fun i : Fin 5 => (rowExponents r (i.castAdd 2) : F₁₁))).card = _
    rw [row_read,long_size,Finset.card_univ,Fintype.card_fin]
  exact fun i j e => Finset.card_image_iff.mp hc (Finset.mem_univ i) (Finset.mem_univ j) e

theorem short_inj (r : Fin 462) :
    Function.Injective (fun i : Fin 2 => (rowExponents r (Fin.natAdd 5 i) : F₁₁)) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim ((by decide : ((1 : ℕ) : F₁₁) ≠ ((10 : ℕ) : F₁₁)) h)
  · exact False.elim ((by decide : ((10 : ℕ) : F₁₁) ≠ ((1 : ℕ) : F₁₁)) h)
  · rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
