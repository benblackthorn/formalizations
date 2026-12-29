module

public import Cyc22DigitsLabelCentralFlatQuadSevenLower
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

namespace Sixth

open Unwind

/-- A normalized pair of row quartets and two signed five-sets.
The flag selects where the unrestricted slope occurs. -/
structure Seat where
  /-- Flag selecting the larger range of row scales. -/
  wideRow : Bool
  /-- First row key set of the candidate. -/
  y : Keys
  /-- Second row key set of the candidate. -/
  t : Keys
  /-- First column key set of the candidate. -/
  d : Keys
  /-- Second column key set of the candidate. -/
  j : Keys
  deriving DecidableEq

/-- Allowed orientations and affine transformations of this candidate. -/
abbrev Seat.edges (s : Seat) : Finset Spin :=
  (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    ((Finset.univ : Keys) ×ˢ ((Finset.univ : Keys) ×ˢ
     (allowed s.wideRow ×ˢ allowed (!s.wideRow)))))

/-- Mask pair assembled from the four transformed sets. -/
abbrev Seat.direct (s : Seat) (z : Spin) :=
  face z.1 z.2.1 (changeKeys z.2.2.1 z.2.2.2.2.1 s.y)
    (changeKeys z.2.2.1 z.2.2.2.2.1 s.t)
    (changeKeys z.2.2.2.1 z.2.2.2.2.2 s.d) (changeKeys z.2.2.2.1 z.2.2.2.2.2 s.j)

/-- Direct image or its opposite as selected by the orientation flag. -/
abbrev Seat.restore (s : Seat) (e : Bool × Spin) :=
  if e.1 then other (s.direct e.2) else s.direct e.2

/-- Set of masks in both orientations from all admissible parameters. -/
abbrev Seat.output (s : Seat) :=
  ((Finset.univ : Finset Bool) ×ˢ s.edges).image s.restore

/-- Only an upper bound: no assertion of trivial stabilizers. -/
theorem Seat.size (s : Seat) : s.output.card ≤ 48400 := by
  refine Finset.card_image_le.trans ?_
  simp only [Seat.edges,Finset.card_product,Finset.card_univ,ZMod.card,allowed_size,
    show Fintype.card Bool = 2 by decide]
  cases s.wideRow <;> decide

theorem Seat.family (S : Finset Seat) (h : S.card ≤ 49) :
    (S.biUnion Seat.output).card ≤ 2371600 := by
  have hh := Finset.card_biUnion_le_card_mul S Seat.output 48400 (fun s _ => s.size)
  exact hh.trans (Nat.mul_le_mul_right 48400 h)

/-- Realization of four prescribed sets by allowed affine transformations. -/
abbrev Seat.contains (s : Seat) (Y T D J : Keys) :=
  ∃ x a w d : F, a ∈ allowed s.wideRow ∧ d ∈ allowed (!s.wideRow) ∧
    changeKeys x a s.y = Y ∧ changeKeys x a s.t = T ∧
    changeKeys w d s.d = D ∧ changeKeys w d s.j = J

/-- Representation by an allowed candidate in either orientation. -/
abbrev printed (S : Finset Seat) (Y T D J : Keys) :=
  ∃ s ∈ S, s.contains Y T D J ∨ s.contains T Y J D

/-- Coverage condition for singular frames by the candidate family. -/
abbrev Covers (S : Finset Seat) (q : C22ProjectiveRoot) :=
  ∀ {Y T D J : Keys}, Frame Y T D J → Singular q Y T D J → printed S Y T D J

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
