module

public import Cyc22SquareTenChords

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {H M N : Finset Z} {t : Bool}

theorem Flat.panel_eq (p : Flat q w (signs M N) H {0,1}) (c : Classes M N)
    (hq : IsPrimitiveRoot q 22) (size : H.card=3) : H = (panel false).1 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have sub : H ⊆ neighbors a := fun _ hh => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,p.equal c hq (y:=0) ha hh (by simp),p.equal c hq (y:=1) ha hh (by simp)⟩
  have le := Finset.card_le_card sub
  have eq := (neighbors_small a).resolve_left (by omega)
  refine (Finset.eq_of_subset_of_card_le sub ?_).trans eq
  rw [size,eq]
  decide

theorem Line.panel_eq (p : Line q w (signs M N) H (triple t)) (c : Classes M N)
    (hq : IsPrimitiveRoot q 22) (size : H.card=4) :
    t=true ∧ H = (panel true).1 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨i,m⟩ := Finset.sdiff_nonempty_of_card_lt_card
    (show (equalRows t a).card < H.card by rw [size]; exact tiny t a)
  obtain ⟨hi,diff⟩ := Finset.mem_sdiff.mp m
  have x : x0 t ∈ triple t := by simp [triple]
  have y : x1 t ∈ triple t := by simp [triple]
  have z : x2 t ∈ triple t := by simp [triple]
  have sub : H ⊆ chord t a i := by
    intro h hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h,?_,?_,?_⟩
    · unfold aligned
      exact decide_eq_true (p.cross c hq ha hh hi x y)
    · unfold aligned
      exact decide_eq_true (p.cross c hq ha hh hi x z)
    · unfold aligned
      exact decide_eq_true (p.cross c hq ha hh hi y z)
  have le := Finset.card_le_card sub
  obtain ⟨b,eq⟩ := (short_chord t a i diff).resolve_left (by omega)
  refine ⟨b,(Finset.eq_of_subset_of_card_le sub ?_).trans eq⟩
  rw [size,eq]
  decide

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
