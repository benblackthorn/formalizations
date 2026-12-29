module

public import Cyc22EraseLiveThreeRecover

public section

/- Only two free hole keys: sum of the three holes is already fixed.
   The nine sorted possibilities refer to the short column I=(0,1,y). -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators
open Moment

/-- Third key of the first triad together with the ordered second triad. -/
abbrev Scene := Axis × Triad
/-- Enumerated scenes for the recovered pair screen. -/
abbrev Screen (d : Scene) : Prop :=
  d = (2,3,4,7) ∨ d = (2,3,5,6) ∨ d = (2,6,9,10) ∨ d = (2,7,8,10) ∨
  d = (3,2,4,9) ∨ d = (3,2,5,8) ∨ d = (3,2,6,7) ∨ d = (3,4,5,6) ∨ d = (3,7,9,10)

/-- Exclusion from the normalized first triad. -/
abbrev outside (y a : Axis) := a ≠ 0 ∧ a ≠ 1 ∧ a ≠ y

/-- Decision procedure for membership in the scene screen. -/
local instance screenDec (d : Scene) : Decidable (Screen d) := by
  unfold Screen
  infer_instance

/-- Decision procedure for avoidance of the normalized first triad. -/
local instance outsideDec (y a : Axis) : Decidable (outside y a) := by
  unfold outside
  infer_instance

theorem horizon {y : Axis} {s : Triad} (which : y = 2 ∨ y = 3) (ord : Rise s)
    (empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0)
    (eq : mass (I y) = mass s) : Screen (y,s) := by
  have away (a : Axis) (h : a ∈ Triple.triple s) : outside y a := by
    have ne : a ∉ Triple.triple (I y) := by
      intro e
      have z : a ∈ Triple.triple (I y) ∩ Triple.triple s := Finset.mem_inter.mpr ⟨e,h⟩
      rw [Finset.card_eq_zero.mp empty] at z
      simp at z
    exact ⟨fun f => ne (by rw [f]; simp [I,Triple.triple]),
      fun f => ne (by rw [f]; simp [I,Triple.triple]),
      fun f => ne (by rw [f]; simp [I,Triple.triple])⟩
  obtain ⟨a,b,c⟩ := s
  have ha := away a (by simp [Triple.triple])
  have hb := away b (by simp [Triple.triple])
  have hc := away c (by simp [Triple.triple])
  have found : c = (1+y-a-b) := by
    calc
      _ = mass (a,b,c) - a - b := by simp only [mass]; ring
      _ = _ := by rw [← eq]; simp only [mass,I]; ring
  subst c
  have chart : ∀ i j : Axis,
      i.val < j.val → j.val < (1+y-i-j).val →
      outside y i → outside y j → outside y (1+y-i-j) →
      Screen (y,i,j,1+y-i-j) := by
    rcases which with rfl|rfl <;> decide +kernel
  exact chart _ _ ord.1 ord.2 ha hb hc

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
