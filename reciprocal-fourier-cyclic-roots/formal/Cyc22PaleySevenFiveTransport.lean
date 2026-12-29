module

public import Cyc22PaleySevenFiveOriginal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {q : C22ProjectiveRoot} {U V : Shore} {M N : Keys} {A B : Signal}

/-- Packing of major and minor sets selected by a parity flag. -/
abbrev slot (b : Bool) (M N : Keys) : Shore :=
  if b then pack M N else pack N M

theorem via_minority (f : Input q U V) (hm : M.card = 5) (hn : N.card = 2)
    (v : ChannelsAt q M N (keys V 0) (keys V 1) A B) :
    ∃ (y : F) (i : Fin 5) (R : Keys), R.card = 5 ∧ M = liftRows y (fourRay i) R ∧
      N = SixField.shorter y (fourRay i) ∧ Located q R (keys V 0) (keys V 1) := by
  obtain ⟨y,i,he⟩ := SixField.pair_index hn
  obtain ⟨u,hu,hg⟩ := SixField.coordinates y (four_ray_ne i) hm
  refine ⟨y,i,u.keys,hu,hg,he,?_⟩
  rw [hg,he,← ends_read] at v
  exact located (four_ray_ne i) hu f.evenSize f.oddSize f.overlap f.fault v

/-- The original layer orders are retained, even in the repeated
column branch. A swap of the row equations is recorded by b. -/
theorem Input.transport (f : Input q U V) :
    ∃ (b : Bool) (y : F) (i : Fin 5) (R : Keys), R.card = 5 ∧
      U = slot b (liftRows y (fourRay i) R) (SixField.shorter y (fourRay i)) ∧
      Located q R (keys V 0) (keys V 1) := by
  obtain ⟨A,B,v⟩ := physical_channels (q := q) (U := U) (V := V)
    (by rw [ordered_rank f.positive,f.rowSize]; decide)
  have ht := key_total U
  rw [f.rowSize] at ht
  have hm := key_majority U
  rw [f.majorityFive] at hm
  by_cases hp : (keys U 0).card = 5
  · obtain ⟨y,i,R,hR,he,ho,hl⟩ := via_minority f hp (by omega) v
    refine ⟨true,y,i,R,hR,?_,hl⟩
    change U = pack _ _
    rw [← he,← ho,pack_keys]
  have hn : (keys U 1).card = 5 := by omega
  obtain ⟨y,i,R,hR,ho,he,hl⟩ := via_minority f hn (by omega) v.swap
  refine ⟨false,y,i,R,hR,?_,hl⟩
  change U = pack _ _
  rw [← he,← ho,pack_keys]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
