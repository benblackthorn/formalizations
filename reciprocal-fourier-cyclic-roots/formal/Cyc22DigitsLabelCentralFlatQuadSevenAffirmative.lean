module

public import Cyc22DigitsLabelCentralFlatQuadSevenNegative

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

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {s t : Tile} {a d x w v j g : F} {k : Hand}

/-- Affine match of a listed oriented tile to a permissible neighbor. -/
abbrev Hit (s : Tile) (j : F) (k : Hand) (x a w d : F) :=
  Choice s j ∧ a ≠ 0 ∧ d ≠ 0 ∧
    changeKeys x a (hand k).Y = s.Y ∧ changeKeys x a (hand k).T = s.T ∧
    changeKeys w d (hand k).D = s.D ∧ changeKeys w d (hand k).J = nextJ s j

/-- A scalar match is not used as evidence for this direction.
All four labelled equalities are required, with nonzero slopes. -/
theorem hit_case {r α t δ : F} (h : Hit s j k r α t δ) : Verdict s true := by
  intro q _ hn f hp b c x w a d ha hd
  obtain ⟨hj,hα,hδ,hy,ht,hD,hJ⟩ := h
  rw [response hn f hp hj b c x w ha hd]
  refine iff_of_true ?_ rfl
  have h₁ := mul_ne_zero ha hα
  have h₂ := mul_ne_zero hd hδ
  have hs := (((hand_frame k).travel (x+a*r) (w+d*t) h₁ h₂).face_mem b c).mp
    (positive q k b c (x+a*r) (w+d*t) h₁ h₂)
  simpa only [← compose_keys,hy,ht,hD,hJ] using hs

/-- Read at most one designated neighbour of the given hand. -/
abbrev Annotated (k : Hand) (flag : Bool) := Verdict (hand k) flag

theorem read_annotation {flag : Bool} (e : Annotated k flag)
    (hu : Upper q) (hn : Neighbours q) {y : Spin} (hy : y ∈ box k) :
    marked q (showAt k y) ↔ flag = true :=
  e hu hn (hand_frame k) (positive q k) _ _ _ _
    (allowed_unit (in_box.mp hy).1) (allowed_unit (in_box.mp hy).2)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
