module

public import Cyc22DigitsLabelCentralFlatColumns
public import Cyc22PaleySevenFiveTransport
public import Cyc22PlanePhysical
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-! Ordered long-band presentation and the finite family of labelled incidences. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The physical five-key subsets admitting an affine relation for Y. -/
@[expose] noncomputable def incidences (Y : Keys) : Finset Keys := by
  classical
  exact (Finset.univ.powersetCard 5).filter (Coplanar Y)

/-- The actual three-key set and actual five-key subset, both unordered internally. -/
noncomputable def pairs : Finset (Keys × Keys) := by
  classical
  exact (Finset.univ.powersetCard 3 ×ˢ Finset.univ.powersetCard 5).filter
    fun p => Coplanar p.1 p.2

theorem mem_incidences {Y S : Keys} :
    S ∈ incidences Y ↔ S.card = 5 ∧ Coplanar Y S := by
  classical
  simp [incidences]

theorem mem_pairs {Y S : Keys} :
    (Y, S) ∈ pairs ↔ Y.card = 3 ∧ S.card = 5 ∧ Coplanar Y S := by
  classical
  simp [pairs, and_assoc]

/-- The true long row parity, the missing frequency and the sign at its successor. -/
abbrev Flags :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.ColumnCode

/-- Physical row receiver: true puts X in the even band. -/
@[expose] noncomputable def placed :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide.slot

theorem placement (b : Bool) (X Y : Keys) : Oriented (placed b X Y) X Y := by
  cases b <;> simp [placed, SevenField.FiveSide.slot, Oriented, pack_even, pack_odd]

theorem placed_exists {U : Shore} {X Y : Keys} (o : Oriented U X Y) :
    ∃ b, placed b X Y = U := by
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨true, by simp [placed, SevenField.FiveSide.slot, pack_keys]⟩
  · exact ⟨false, by simp [placed, SevenField.FiveSide.slot, pack_keys]⟩

theorem placed_unique {b d : Bool} {X Y : Keys} (sx : X.card = 6) (sy : Y.card = 3)
    (h : placed b X Y = placed d X Y) : b = d := by
  have e := congrArg (fun T => (keys T 0).card) h
  cases b <;> cases d <;> first | rfl | simp [placed, SevenField.FiveSide.slot, pack_even,
      sx, sy] at e

theorem complement_six {S : Keys} (h : S.card = 5) : (Sᶜ).card = 6 := by
  rw [Finset.card_compl, ZMod.card, h]

theorem complement_five {X : Keys} (h : X.card = 6) : (Xᶜ).card = 5 := by
  rw [Finset.card_compl, ZMod.card, h]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
