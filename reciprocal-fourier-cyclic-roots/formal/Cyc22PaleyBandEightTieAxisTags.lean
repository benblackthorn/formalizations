module

public import Cyc22PaleyBandEightTieClassification
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- Choice of two of the five radius indices for a row. -/
abbrev RowChoice := ↥((Finset.univ : Radii).powersetCard 2)
/-- Two radius indices outside the distinguished axis. -/
abbrev FreeChoice (i : Fin 5) := ↥(((Finset.univ : Radii).erase i).powersetCard 2)
/-- An axis index and a pair of other radius indices. -/
abbrev AxisChoice := Σ i : Fin 5, FreeChoice i
/-- Origins, parity choice, row radii and column axis data. -/
abbrev AxisTag := (F × F) × Bool × RowChoice × AxisChoice

theorem row_size (I : RowChoice) : I.val.card = 2 :=
  (Finset.mem_powersetCard.mp I.property).2

theorem free_size {i : Fin 5} (J : FreeChoice i) :
    J.val.card = 2 ∧ i ∉ J.val := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp J.property
  exact ⟨hc,fun hi => (Finset.mem_erase.mp (hs hi)).1 rfl⟩

theorem make_free {i : Fin 5} {J : Radii} (hj : J.card = 2)
    (hi : i ∉ J) : ∃ u : FreeChoice i, u.val = J := by
  have he : J ⊆ (Finset.univ : Radii).erase i := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hx),Finset.mem_univ _⟩
  exact ⟨⟨J,Finset.mem_powersetCard.mpr ⟨he,hj⟩⟩,rfl⟩

theorem axis_options : Fintype.card AxisChoice = 30 := by
  have he (i : Fin 5) : Fintype.card (FreeChoice i) = 6 := by
    unfold FreeChoice
    rw [Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; decide
  unfold AxisChoice
  rw [Fintype.card_sigma]
  simp [he]

theorem axis_tag_card : Fintype.card AxisTag = 72600 := by
  have he : Fintype.card RowChoice = 10 := by
    unfold RowChoice
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,
      Fintype.card_fin]; decide
  simp only [AxisTag,Fintype.card_prod,Fintype.card_bool,ZMod.card,he,axis_options]

/-- Mask obtained from the chosen row spread and column axis. -/
@[expose] def axisMask (t : AxisTag) : Masks :=
  labels t.1.1 t.2.1 false (spread t.2.2.1.val)
    (move t.1.2 (axial t.2.2.2.1)) (move t.1.2 (spread t.2.2.2.2.val))

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
