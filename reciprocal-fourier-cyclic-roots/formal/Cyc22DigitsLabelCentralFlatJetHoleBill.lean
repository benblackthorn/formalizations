module

public import Cyc22DigitsLabelCentralFlatJetFrequencies
import Mathlib.Data.Finset.BooleanAlgebra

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

variable {h t r s : F} {y : Labels} {T A : Keys} {j : ℕ}

theorem hole_slots (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y) :
    activeSlots (holeWord q h t y r s) = raySlots (ray y r s) := by
  classical
  ext i
  rw [slot_mem,raySlots,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    ← slot_eval (holeWord q h t y r s) i]
  exact not_congr (hole_axis hne hy (steady_slot q i))

theorem hole_quiet (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y) :
    live (holeA q h t (holeTerm q h t y r s) y (holeWord q h t y r s)) =
      (chord y r s)ᶜ := by
  ext x
  rw [live_mem,Finset.mem_compl]
  apply not_congr
  rw [← hole_site q hne hy x,← impulse_value,mul_eq_zero,or_iff_left (capWave_ne q _)]

theorem hole_bill (q : C22ProjectiveRoot) (b c : Bool) (hne : h ≠ t)
    (ht : T.card = 3) (hy : Clean y) (hn : ray y r s ≠ 0)
    (he : T ⊆ chord y r s) (hs : RowSafe y r s) :
    lineBin q (pairedRow b T (Sites y),pinR c h t) = rowBill y r s := by
  have p := hole_solution q hne hy hn he
  rw [(hole_read b c hne ht hy p).2.2]
  refine Prod.ext ?_ (hole_second q hne hy ht hn he hs)
  have hh := Finset.card_le_card he
  have hk := Finset.card_le_univ (chord y r s)
  rw [ZMod.card] at hk
  have ha := slots_complement (raySlots (ray y r s))
  change 11 - ((live (holeA q h t (holeTerm q h t y r s) y (holeWord q h t y r s))).card +
    (live (plainB q h y (holeWord q h t y r s))).card) =
      (chord y r s).card - 3 + (3-(raySlots (ray y r s)).card)
  rw [hole_quiet q hne hy,plainB,train_live q h hy,
    Finset.card_image_of_injective _ (clean_inj hy),hole_slots q hne hy,
    Finset.card_compl,ZMod.card]
  omega

/-- Nonzero chord with the prescribed row bin satisfying the safety condition. -/
abbrev SafePlaque (y : Labels) (A : Keys) (j : ℕ) : Prop :=
  ∃ r s, ray y r s ≠ 0 ∧ chord y r s = A ∧ rowBill y r s = (j,0) ∧ RowSafe y r s

theorem SafePlaque.read (q : C22ProjectiveRoot) (b c : Bool)
    (hp : SafePlaque y A j) (hne : h ≠ t) (hy : Clean y)
    (ht : T.card = 3) (ha : T ⊆ A) :
    lineBin q (pairedRow b T (Sites y),pinR c h t) = (j,0) := by
  obtain ⟨r,s,hn,rfl,hb,hs⟩ := hp
  exact (hole_bill q b c hne ht hy hn ha hs).trans hb

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
