module

public import Cyc22DigitsLabelCentralFlatQuadSevenHeadCut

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

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- Negative and positive sets of a panel. -/
structure Paint where
  /-- Negative key set shared by both columns in the panel. -/
  n : Keys
  /-- Positive key set excluded from both columns in the panel. -/
  p : Keys

/-- Ten regular triple signs, four pair signs and the one
shifted sign. Keep the last one in its own normalization. -/
abbrev paint : Fin 15 → Paint :=
  ![⟨{0,1,10},{4,6,7,8}⟩,⟨{0,1,10},{3,7,8,9}⟩,⟨{1,2,8},{0,3,9,10}⟩,
    ⟨{1,2,8},{0,4,6,9}⟩,⟨{1,2,8},{4,5,6,10}⟩,⟨{1,2,8},{3,4,9,10}⟩,
    ⟨{1,2,8},{3,7,9,10}⟩,⟨{1,2,8},{3,5,9,10}⟩,⟨{1,2,8},{0,3,6,7}⟩,
    ⟨{1,2,8},{3,6,9,10}⟩,⟨{1,10},{2,6,8}⟩,⟨{1,10},{5,7,8}⟩,
    ⟨{1,10},{0,4,8}⟩,⟨{1,10},{0,2,5}⟩,⟨{0,5,6},{3,4,7,8}⟩]

/-- Lists of panel indices and scales grouped by hub. -/
abbrev swatches : Fin 3 → Finset (Fin 15 × F) :=
  ![{(10,1),(11,1),(12,1),(13,1),(10,10),(11,10),(12,10),(13,10)},
    {(0,1),(1,1),(0,10),(1,10),(14,9)},
    {(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1)}]

/-- Positive panel residues dilated by the indicated factor. -/
abbrev swatchP (t : Fin 15 × F) := changeKeys 0 t.2 (paint t.1).p

/-- Negative panel residues dilated by the indicated factor. -/
abbrev swatchN (t : Fin 15 × F) := changeKeys 0 t.2 (paint t.1).n

theorem offered (i : Fin 3) :
    ∀ t ∈ swatches i, t.2 ≠ 0 ∧ swatchN t = hub i := by
  fin_cases i <;> decide +kernel

/-- Only the elementary scalar head, on subsets of the
complement of one normalized negative set. -/
theorem positive_cut (i : Fin 3) :
    plusChoices (hub i) ⊆ (swatches i).image swatchP := by
  fin_cases i <;> decide +kernel

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
