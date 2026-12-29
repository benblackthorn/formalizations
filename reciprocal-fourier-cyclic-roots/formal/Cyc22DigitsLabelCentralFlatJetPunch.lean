module

public import Cyc22DigitsLabelCentralFlatJetFullTotal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- h is the sign centre; t is the other exceptional key.
The direction selects t as one of the five negative sites. -/
@[expose] def choiceAt (h t : F) : Bool := if (t-h)^5 = 1 then true else false

/-- Palette centered at the first mark with sign selected by the second. -/
abbrev fullSet (h t : F) := palette h (choiceAt h t)
/-- Marked palette with the second mark removed. -/
abbrev cutSet (h t : F) : Keys := (fullSet h t).erase t

/-- In C the centre is doubled. In R the centre is absent.
The remaining negative signs use identical keys. -/
abbrev pinC (c : Bool) (h t : F) := markedColumn c h t (cutSet h t)
/-- Reverse marking of the cut column with the chosen orientation. -/
abbrev pinR (c : Bool) (h t : F) := markedColumn c t h (cutSet h t)

variable {h t : F}

theorem cut_mark (hne : h ≠ t) : t ∈ fullSet h t := by
  rw [fullSet,palette_mem,choiceAt]
  rcases C22Digits.Center.marks (sub_ne_zero.mpr hne.symm) with ⟨h₁,_⟩|⟨h₁,_⟩
  · rw [h₁]; decide
  · rw [h₁]; decide

theorem cut_center (h t : F) : h ∉ fullSet h t :=
  Finset.mem_compl.mp (palette_sound h (choiceAt h t)).central

theorem cut_restore (hne : h ≠ t) : insert t (cutSet h t) = fullSet h t :=
  Finset.insert_erase (cut_mark hne)

theorem cut_card (hne : h ≠ t) : (cutSet h t).card = 4 := by
  rw [cutSet,Finset.card_erase_of_mem (cut_mark hne),fullSet,palette_size]

theorem cut_band (hne : h ≠ t) : InBand h t (cutSet h t) := by
  have hc := cut_card hne
  exact ⟨⟨hne,fun he => cut_center h t (Finset.mem_erase.mp he).2,
    Finset.notMem_erase _ _⟩,by omega,by omega⟩

theorem pinC_valid (c : Bool) (hne : h ≠ t) : ValidColumn (pinC c h t) :=
  valid_marked c (cut_band hne) (by rw [cut_card hne]; decide)

theorem pinR_valid (c : Bool) (hne : h ≠ t) : ValidColumn (pinR c h t) :=
  valid_marked c (reverse_band (cut_band hne)) (by rw [cut_card hne]; decide)

theorem pinC_flip (c : Bool) (h t : F) : (pinC c h t)ᶜ = pinR (!c) h t :=
  marked_flip c h t _

theorem pinR_flip (c : Bool) (h t : F) : (pinR c h t)ᶜ = pinC (!c) h t :=
  marked_flip c t h _

theorem cut_mass (hne : h ≠ t) : (∑ x ∈ cutSet h t, x) + t = 5*h := by
  have he := palette_mean h (choiceAt h t)
  rw [centreKey,palette_size] at he
  have hn : ((5 : ℕ) : F) ≠ 0 := by decide
  rw [cutSet,Finset.sum_erase_add _ (fun x => x) (cut_mark hne)]
  have hs := (div_eq_iff hn).mp he
  rw [fullSet,hs,mul_comm]; norm_num

/-- Same double and hole, but the two possible centres still
give disjoint column words. -/
theorem cut_distinct (hne : h ≠ t) : cutSet h t ≠ cutSet t h := by
  intro he
  have hs := cut_mass hne
  rw [he] at hs
  apply hne
  apply mul_left_cancel₀ (by decide : (6 : F) ≠ 0)
  calc
    6*h = 5*h+h := by ring
    _ = 5*t+t := by rw [← hs,← cut_mass hne.symm]; ring
    _ = 6*t := by ring

theorem cut_controls :
    cutSet 0 1 = {3,4,5,9} ∧ cutSet 1 0 = {3,7,8,9} := by decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
