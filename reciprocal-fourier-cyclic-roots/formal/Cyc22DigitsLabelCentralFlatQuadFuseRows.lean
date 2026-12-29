module

public import Cyc22DigitsLabelCentralFlatQuadMarked

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Pair of integer words with a gap and omitted-site count. -/
structure FuseRow where
  /-- First integer word in the gap calculation. -/
  l : Four ℤ
  /-- Second integer word in the gap calculation. -/
  m : Four ℤ
  /-- Field displacement used in the six-arrow test. -/
  gap : F
  /-- Number of positions omitted by the pair of words. -/
  omitted : ℕ

/-- Finite family of paired-word rows indexed by its width. -/
structure FuseDeck where
  /-- Number of paired-word rows in the table. -/
  width : ℕ
  /-- Paired-word data at each valid row index. -/
  words : Fin width → FuseRow

/-- Direct transcription: two signed words, one coefficient
index from the recorded gap row, and the omitted-slot count.
The cloud and pocket remain those of the original cards. -/
abbrev fuseDeck : Fin 4 → FuseDeck :=
  ![⟨8,![⟨(-4,![-4,2,0]),(-1,![-2,0,2]),1,0⟩,
    ⟨(2,![4,-2,0]),(-1,![2,0,-2]),1,0⟩,
    ⟨(-4,![-2,-2,0]),(-4,![-2,0,-2]),1,0⟩,
    ⟨(0,![4,4,0]),(-4,![-2,0,4]),3,0⟩,
    ⟨(0,![2,2,0]),(-2,![1,0,2]),2,0⟩,
    ⟨(0,![-4,-4,0]),(4,![4,0,-4]),1,0⟩,
    ⟨(0,![-4,4,0]),(4,![0,0,4]),1,0⟩,
    ⟨(-4,![4,0,0]),(2,![0,2,4]),1,0⟩]⟩,
    ⟨6,![⟨(4,![-4,4,0]),(0,![4,0,4]),2,0⟩,
    ⟨(2,![4,4,0]),(4,![0,0,4]),5,0⟩,
    ⟨(-4,![-4,-4,0]),(0,![-4,0,-4]),2,0⟩,
    ⟨(4,![0,4,0]),(0,![4,0,4]),2,0⟩,
    ⟨(-4,![-2,4,0]),(2,![-3,0,4]),1,0⟩,
    ⟨(2,![-4,-4,0]),(-4,![0,0,-4]),5,0⟩]⟩,
    ⟨6,![⟨(4,![2,-2,0]),(4,![4,0,-2]),1,0⟩,
    ⟨(4,![4,2,0]),(4,![2,0,2]),1,0⟩,
    ⟨(0,![2,4,0]),(4,![-4,0,4]),2,0⟩,
    ⟨(4,![-4,4,0]),(0,![2,0,4]),1,0⟩,
    ⟨(2,![0,4,0]),(4,![4,0,4]),1,0⟩,
    ⟨(4,![2,-2,0]),(-4,![-4,0,-2]),1,0⟩]⟩,
    ⟨13,![⟨(0,![0,-4,0]),(-2,![-4,0,-4]),2,0⟩,
    ⟨(-2,![2,3,0]),(0,![0,0,3]),2,0⟩,
    ⟨(0,![0,-4,0]),(-4,![-4,0,-4]),2,0⟩,
    ⟨(-4,![2,4,0]),(0,![0,0,4]),1,0⟩,
    ⟨(0,![4,0,0]),(0,![0,4,4]),1,1⟩,
    ⟨(0,![2,0,0]),(0,![0,2,2]),1,1⟩,
    ⟨(0,![4,0,0]),(0,![0,4,4]),1,1⟩,
    ⟨(0,![-4,0,0]),(0,![0,-4,-4]),1,1⟩,
    ⟨(0,![4,0,0]),(0,![0,4,4]),1,1⟩,
    ⟨(0,![2,0,0]),(0,![0,2,2]),1,1⟩,
    ⟨(0,![-2,0,0]),(4,![0,4,-2]),1,0⟩,
    ⟨(4,![0,0,0]),(0,![4,0,4]),1,1⟩,
    ⟨(4,![0,0,0]),(0,![4,0,4]),1,1⟩]⟩]

theorem fuse_width (i : Fin 4) : nCard i = (fuseDeck i).width := by
  fin_cases i <;> rfl

/-- Paired-word row read at the corresponding card index. -/
abbrev fuseAt (i : Fin 4) (j : Fin (nCard i)) :=
  (fuseDeck i).words (Fin.cast (fuse_width i) j)

/-- Gap, common zeros, nonvanishing and support-count checks for a paired row. -/
abbrev fuseTest (i : Fin 4) (j : Fin (nCard i)) :=
  let f := fuseAt i j
  let y := cloud i
  let t := pocket i j
  sixArrows t f.l f.m (-1) 1 f.gap ≠ 0 ∧ pairZeros t y f.l f.m = positions y ∧
    pulses t y f.l f.m ∧ used4 f.l f.m + f.omitted = 4

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
