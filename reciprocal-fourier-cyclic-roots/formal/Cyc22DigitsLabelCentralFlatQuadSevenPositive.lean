module

public import Cyc22DigitsLabelCentralFlatQuadSevenWords01
public import Cyc22DigitsLabelCentralFlatQuadSevenWords04
public import Cyc22DigitsLabelCentralFlatQuadSevenWords07
public import Cyc22DigitsLabelCentralFlatQuadSevenWords10
public import Cyc22DigitsLabelCentralFlatQuadSevenWords13
public import Cyc22DigitsLabelCentralFlatQuadSevenWords16
public import Cyc22DigitsLabelCentralFlatQuadSevenWords19
public import Cyc22DigitsLabelCentralFlatQuadSevenWords22
public import Cyc22DigitsLabelCentralFlatQuadSevenWords25
public import Cyc22DigitsLabelCentralFlatQuadSevenWords28
public import Cyc22DigitsLabelCentralFlatQuadSevenWords31
public import Cyc22DigitsLabelCentralFlatQuadSevenWords34
public import Cyc22DigitsLabelCentralFlatQuadSevenWords37
public import Cyc22DigitsLabelCentralFlatQuadSevenWordsA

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

theorem table (i : Fin 41) : Ticket (tile i) := by
  fin_cases i
  · exact accept01
  · exact accept02
  · exact accept03
  · exact accept04
  · exact accept05
  · exact accept06
  · exact accept07
  · exact accept08
  · exact accept09
  · exact accept10
  · exact accept11
  · exact accept12
  · exact accept13
  · exact accept14
  · exact accept15
  · exact accept16
  · exact accept17
  · exact accept18
  · exact accept19
  · exact accept20
  · exact accept21
  · exact accept22
  · exact accept23
  · exact accept24
  · exact accept25
  · exact accept26
  · exact accept27
  · exact accept28
  · exact accept29
  · exact accept30
  · exact accept31
  · exact accept32
  · exact accept33
  · exact accept34
  · exact accept35
  · exact accept36
  · exact accept37
  · exact accept38
  · exact accept39
  · exact acceptA
  · exact acceptB

/-- Index of one of forty-one tiles with a flip bit. -/
abbrev Hand := Fin 41 × Bool

/-- Tile representative in its selected orientation. -/
abbrev hand (k : Hand) : Tile := if k.2 then (tile k.1).flip else tile k.1

theorem hand_frame (k : Hand) :
    Frame (hand k).Y (hand k).T (hand k).D (hand k).J := by
  have h := (table k.1).1
  unfold hand
  split
  · exact h.swap
  exact h

/-- Every displayed signed identity and its paired complement
really lives on the rank-ten physical sector, including all
independent affine maps and both parity placements. -/
theorem positive (q : C22ProjectiveRoot) (k : Hand) : Accepted q (hand k) := by
  have h := (table k.1).accept q
  unfold hand
  split
  · exact flip_accepted h
  exact h

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
