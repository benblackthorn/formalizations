module

public import Cyc22PaleyBandEightFifthReadback
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming paleySignUnit → token

theorem token_sign (i : Bool) : Polarity (token i) := by
  cases i
  · exact .inr rfl
  · exact .inl rfl

theorem token_inj : Function.Injective token := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact ((show (-1:F) ≠ 1 by decide) h).elim
  · exact ((show (1:F) ≠ -1 by decide) h).elim
  · rfl

theorem token_ex {e : F} (he : Polarity e) : ∃ i : Bool, e = token i := by
  rcases he with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

/-- Choice of a nonzero field residue. -/
abbrev UnitKey := ↥((Finset.univ : Keys).erase 0)
/-- Triple from the fifth-power level opposite a chosen sign. -/
abbrev MinusSeat (i : Bool) := ↥((layer5 (-token i)).powersetCard 3)
/-- Sign choice with a triple from its opposite level. -/
abbrev MinusChoices := Σ i : Bool, MinusSeat i
/-- Two origins, two Boolean choices, a scale and an opposite-level triple. -/
abbrev Offset := (F × F) × (Bool × Bool) × UnitKey × MinusChoices

theorem unit_key (v : UnitKey) : v.val ≠ 0 := (Finset.mem_erase.mp v.property).1

theorem seat_ok {i : Bool} (u : MinusSeat i) : Selection (token i) u.val :=
  ⟨token_sign i,(Finset.mem_powersetCard.mp u.property).1,
    (Finset.mem_powersetCard.mp u.property).2⟩

theorem unit_card : Fintype.card UnitKey = 10 := by
  unfold UnitKey
  rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,ZMod.card]

theorem options_card : Fintype.card MinusChoices = 20 := by
  have hc (i : Bool) : Fintype.card (MinusSeat i) = 10 := by
    unfold MinusSeat
    rw [Fintype.card_coe,Finset.card_powersetCard,
      layer5_card (flip_sign (token_sign i))]; decide
  unfold MinusChoices
  rw [Fintype.card_sigma]
  simp [hc]

theorem offset_card : Fintype.card Offset = 96800 := by
  simp only [Offset,Fintype.card_prod,Fintype.card_bool,
    ZMod.card,unit_card,options_card]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
