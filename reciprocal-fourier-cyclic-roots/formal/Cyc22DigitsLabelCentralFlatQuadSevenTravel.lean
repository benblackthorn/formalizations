module

public import Cyc22DigitsLabelCentralFlatQuadSevenPrices

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

variable {q : C22ProjectiveRoot} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {x a w d : F} {L M : Array11}

/-- Raw carriers of one identity. The field order is the input
order R,H,N,Y,T. D and J are derived, never additional data. -/
structure Tile where
  /-- Residues adjoined to the common set to form the last tile column. -/
  R : Keys
  /-- Residues adjoined to the common set to form the first tile column. -/
  H : Keys
  /-- Residues used as the common part of both tile columns. -/
  N : Keys
  /-- First four-site set in the sector-seven tile. -/
  Y : Keys
  /-- Second four-site set in the sector-seven tile. -/
  T : Keys

/-- Union of the first exclusive part and the common tile keys. -/
abbrev Tile.D (s : Tile) := s.H ∪ s.N
/-- Union of the second exclusive part and the common tile keys. -/
abbrev Tile.J (s : Tile) := s.R ∪ s.N
/-- Tile with both pairs of sets interchanged. -/
abbrev Tile.flip (s : Tile) : Tile := ⟨s.H,s.R,s.N,s.T,s.Y⟩

/-- Mask pair obtained from the tile by two affine maps and parity choices. -/
abbrev Tile.image (s : Tile) (b c : Bool) (x a w d : F) :=
  face b c (changeKeys x a s.Y) (changeKeys x a s.T)
    (changeKeys w d s.D) (changeKeys w d s.J)

theorem Tile.other_image (s : Tile) (b c : Bool) (x a w d : F) :
    other (s.image b c x a w d) = s.flip.image (!b) (!c) x a w d :=
  face_swap _ _ _ _ _ _

theorem move_diff (w : F) (hd : d ≠ 0) (J D : Keys) :
    changeKeys w d J \ changeKeys w d D = changeKeys w d (J \ D) := by
  ext z
  obtain ⟨i,rfl⟩ := (changeEquiv w hd).surjective z
  change changeKey w d i ∈ changeKeys w d J \ changeKeys w d D ↔
    changeKey w d i ∈ changeKeys w d (J \ D)
  rw [Finset.mem_sdiff,change_mem w hd,change_mem w hd,change_mem w hd,Finset.mem_sdiff]

variable {Y T D J : Keys}

theorem Frame.travel (h : Frame Y T D J) (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    Frame (changeKeys x a Y) (changeKeys x a T) (changeKeys w d D) (changeKeys w d J) := by
  refine ⟨(moved_card x ha Y).trans h.y,(moved_card x ha T).trans h.t,
    (moved_card w hd D).trans h.d,(moved_card w hd J).trans h.j,?_,?_⟩
  · rw [move_diff w hd,moved_card w hd]
    exact h.lo
  rw [move_diff w hd,moved_card w hd]
  exact h.hi

/-- Condition that all invertible affine images belong to sector seven. -/
abbrev Accepted (q : C22ProjectiveRoot) (s : Tile) :=
  ∀ (b c : Bool) (x w : F) {a d : F}, a ≠ 0 → d ≠ 0 →
    s.image b c x a w d ∈ sectorMasks q 7

theorem flip_accepted {s : Tile} (h : Accepted q s) : Accepted q s.flip := by
  intro b c x w a d ha hd
  have hm := other_sector (h (!b) (!c) x w ha hd)
  rw [Tile.other_image] at hm
  cases b <;> cases c <;> exact hm

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
