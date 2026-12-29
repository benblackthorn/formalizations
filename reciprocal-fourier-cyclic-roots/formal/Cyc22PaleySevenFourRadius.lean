module

import Cyc22PaleySixFieldCommon
public import Cyc22PaleyFourCodes
public import Cyc22PaleySevenFourPascal
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/-- Three pairs of opposite residues at radii one, three and four. -/
abbrev sixKeys : Keys := {1,-1,3,-3,4,-4}

/-- Translated and dilated six-site column pattern. -/
abbrev wide (z d : F) := arcs z d sixKeys

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming FourRow → Tag

/-- Parity order of the positive and negative sets selected by a bit. -/
abbrev chooseSide (b : Bool) (P N : Keys) : Shore :=
  match b with
  | true => pack N P
  | false => pack P N

/-- Oriented placement of the outer and inner row sets. -/
abbrev rows (r : Tag) :=
  chooseSide r.2.2 (outer r.1 (fourRay r.2.1)) (SixField.inner r.1 (fourRay r.2.1))

/-- Oriented placement of the wide and short column sets. -/
abbrev cols (r : Tag) :=
  chooseSide r.2.2 (wide r.1 (fourRay r.2.1)) (shorter r.1 (fourRay r.2.1))

/-- Pair of masks specified by the row and column tags. -/
abbrev pair (s : Tag × Tag) : Masks := (rows s.1,cols s.2)

theorem outer_card (z : F) (i : Fin 5) : (outer z (fourRay i)).card = 4 := by
  rw [outer,arc_card z (four_ray_ne i)]
  decide

theorem triple (z : F) (i : Fin 5) : SixField.inner z (fourRay i) = fourTriple z i := by
  simp [SixField.inner,arcs,fourTriple,fourWings,sub_eq_add_neg]

theorem inner_card (z : F) (i : Fin 5) : (SixField.inner z (fourRay i)).card = 3 :=
  (congrArg Finset.card (triple z i)).trans (four_triple_size z i)

theorem wide_card (z : F) (i : Fin 5) : (wide z (fourRay i)).card = 6 := by
  rw [wide,arc_card z (four_ray_ne i)]
  decide

theorem inside (z d : F) : shorter z d ⊆ wide z d := by
  rw [← small_read,wide,arcs,arcs]
  exact Finset.image_mono _ (by decide : normD ⊆ sixKeys)

theorem triple_sum (z : F) (i : Fin 5) : (∑ x ∈ fourTriple z i, x) = 3*z := by
  rw [fourTriple,Finset.sum_insert (four_outside z i),four_pair_sum]
  ring

theorem inner_unique {z w : F} {i j : Fin 5}
    (h : SixField.inner z (fourRay i) = SixField.inner w (fourRay j)) : z = w ∧ i = j := by
  rw [triple,triple] at h
  have he := congrArg (fun s : Keys => ∑ x ∈ s, x) h
  rw [triple_sum,triple_sum] at he
  have hz := mul_left_cancel₀ (by decide : (3:F) ≠ 0) he
  subst w
  exact ⟨rfl,four_triple_unique h⟩

theorem turn_radius (z d : F) :
    outer z (-d) = outer z d ∧ SixField.inner z (-d) = SixField.inner z d := by
  constructor <;> ext x <;>
    simp only [outer,SixField.inner,arcs,Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton,mul_neg,neg_mul,neg_neg,zero_mul] <;> tauto

theorem choose_ray (k : F) {l : F} (hl : l ≠ 0) :
    ∃ i : Fin 5, outer k l = outer k (fourRay i) ∧
      SixField.inner k l = SixField.inner k (fourRay i) := by
  obtain ⟨i,h|h⟩ := four_ray_cover _ hl
  · exact ⟨i,by rw [h],by rw [h]⟩
  · exact ⟨i,by rw [h]; exact (turn_radius k l).1.symm,
      by rw [h]; exact (turn_radius k l).2.symm⟩

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
