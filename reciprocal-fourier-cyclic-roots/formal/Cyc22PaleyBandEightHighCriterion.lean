module

public import Cyc22PaleyBandEightHighReciprocal
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

theorem criterion {i : Index} {H : Keys} {d : F} {q : C22ProjectiveRoot}
    (ha : Admitted (code i) H (dyad d)) (hd : d ≠ 0) :
    Circuit q (code i) H (dyad d) ↔
    i.1 = 0 ∧ ∃ h : F, h ≠ 0 ∧ H = triple h ∧
      (Mirror (frameType i) ∨ dyad d = dyad (2*h)) := by
  refine ⟨necessary ha hd,?_⟩
  rintro ⟨hi,h,hh,rfl,hb⟩
  have hs := (basis_origin i).mpr hi
  rw [← basis_points]
  rcases hb with hm|hr
  · exact mirror_circuit q hh hd (basis i) hs ((basis_grade hs).2.mpr hm)
  · rw [hr]
    exact second_circuit q hh (basis i) hs

/-- Translation of a site set by a field residue. -/
@[expose] def move (z : F) (T : Keys) := T.image (fun t => z+t)

theorem move_card (z : F) (T : Keys) : (move z T).card = T.card :=
  Finset.card_image_of_injective _ fun _ _ h => add_left_cancel h

theorem undo_move (z : F) (T : Keys) : move (-z) (move z T) = T := by
  rw [move,move,Finset.image_image]
  simp only [Function.comp_def,neg_add_cancel_left,Finset.image_id']

theorem move_inj {z : F} {S T : Keys} (h : move z S = move z T) : S = T := by
  simpa only [undo_move] using congrArg (move (-z)) h

theorem moved_back (z : F) (T : Keys) : move z (move (-z) T) = T := by
  simpa only [neg_neg] using undo_move (-z) T

theorem move_apart {z : F} {S T : Keys} (h : Disjoint S T) :
    Disjoint (move z S) (move z T) := by
  apply Finset.disjoint_left.mpr
  intro x hx ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ht
  exact Finset.disjoint_left.mp h ha ((add_left_cancel he) ▸ hb)

theorem move_strip {z : F} {K H N : Keys} {q : C22ProjectiveRoot}
    (a : Circuit q K (move z H) (move z N)) : Circuit q K H N := by
  have h : Circuit q K (H.image (fun t => z+1*t)) (N.image (fun t => z+1*t)) := by
    simpa only [move,one_mul] using a
  have v := normal_circuit (h := z) (d := 1) one_ne_zero h
  simpa only [one_mul,Finset.image_id'] using v

theorem translate_iff {K H N : Keys} (q : C22ProjectiveRoot) (z : F) :
    Circuit q K (move z H) (move z N) ↔ Circuit q K H N := by
  refine ⟨move_strip,fun h => ?_⟩
  apply move_strip (z := -z)
  rw [undo_move,undo_move]
  exact h

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
