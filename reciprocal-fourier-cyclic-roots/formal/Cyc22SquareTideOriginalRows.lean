module

public import Cyc22SquareTideTwoPlaces
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.EquivFin

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The order is physical residue, not CRT slot order. -/
@[expose] def street : List Site :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

/-- List the sites of U in increasing order of their residues modulo 22. -/
@[expose] def queue (U : Shore) : List Site := street.filter (fun a => decide (a∈U))

theorem street_whole : ∀ i : Site,i∈street := by decide
theorem street_distinct : street.Nodup := by decide

theorem in_queue (U : Shore) (i : Site) : i∈queue U ↔ i∈U := by
  simp [queue,street_whole]

theorem queue_distinct (U : Shore) : (queue U).Nodup :=
  List.Nodup.filter _ street_distinct

theorem queue_size (U : Shore) : (queue U).length=U.card := by
  have e : (queue U).toFinset=U := by
    ext i
    rw [List.mem_toFinset,in_queue]
  rw [← List.toFinset_card_of_nodup (queue_distinct U),e]

/-- Read the site at index i, returning zero outside the list. -/
@[expose] def pointAt (U : Shore) (i : Fin 10) : Site :=
  if h : i.val<(queue U).length then (queue U).get ⟨i.val,h⟩ else 0

theorem inside {U : Shore} (h : U.card=10) (i : Fin 10) :
    i.val<(queue U).length := by rw [queue_size,h]; exact i.isLt

theorem listed {U : Shore} (h : U.card=10) (i : Fin 10) :
    pointAt U i∈U := by
  rw [pointAt,dite_eq_left (inside h i),←in_queue]
  exact List.get_mem _ _

/-- The site of a ten-element shore at position i in residue order. -/
@[expose] def numbered (U : Shore) (h : U.card=10) (i : Fin 10) : ↥U :=
  ⟨pointAt U i,listed h i⟩

theorem numbered_injective {U : Shore} (h : U.card=10) :
    Function.Injective (numbered U h) := by
  intro i j e
  have t : pointAt U i=pointAt U j := congrArg Subtype.val e
  rw [pointAt,pointAt,dite_eq_left (inside h i),dite_eq_left (inside h j)] at t
  have k := (queue_distinct U).get_inj_iff.mp t
  exact Fin.ext (congrArg (@Fin.val (queue U).length) k)

/-- Identify the ten positions with the sites of U in residue order. -/
@[expose] noncomputable def indexTen (U : Shore) (h : U.card=10) : Fin 10 ≃ ↥U :=
  Equiv.ofBijective (numbered U h)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨numbered_injective h,by simp [h]⟩)

theorem indexTen_val (U : Shore) (h : U.card=10) (i : Fin 10) :
    (indexTen U h i).val = pointAt U i := rfl

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
