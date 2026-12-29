module

public import Cyc22DigitsLabelCentralFlatQuadSevenWatch01
public import Cyc22DigitsLabelCentralFlatQuadSevenWatch07
public import Cyc22DigitsLabelCentralFlatQuadSevenWatch13
public import Cyc22DigitsLabelCentralFlatQuadSevenWatch19
public import Cyc22DigitsLabelCentralFlatQuadSevenWatch25
public import Cyc22DigitsLabelCentralFlatQuadSevenWatch31
public import Cyc22DigitsLabelCentralFlatQuadSevenWatch37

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

/-- Two predicted marking flags for each representative and its reversal. -/
abbrev responses : Fin 41 → Bool × Bool :=
  ![(false,true),(false,false),(true,false),(false,true),(false,true),(false,true),
    (true,false),(true,false),(false,false),(false,false),(false,true),(false,true),
    (false,true),(false,true),(true,false),(true,false),(false,false),(true,false),
    (false,true),(false,true),(false,false),(false,false),(false,false),(false,false),
    (false,false),(false,false),(false,false),(false,false),(true,false),(true,false),
    (false,true),(false,false),(false,false),(false,false),(false,false),(true,false),
    (true,false),(false,true),(false,false),(false,false),(false,false)]

/-- Response flag selected by the tile orientation. -/
abbrev flagged (k : Hand) : Bool :=
  if k.2 then (responses k.1).2 else (responses k.1).1

theorem both_notes (i : Fin 41) :
    Annotated (i,false) (responses i).1 ∧ Annotated (i,true) (responses i).2 := by
  fin_cases i
  · exact ⟨note01A,note01B⟩
  · exact ⟨note02A,note02B⟩
  · exact ⟨note03A,note03B⟩
  · exact ⟨note04A,note04B⟩
  · exact ⟨note05A,note05B⟩
  · exact ⟨note06A,note06B⟩
  · exact ⟨note07A,note07B⟩
  · exact ⟨note08A,note08B⟩
  · exact ⟨note09A,note09B⟩
  · exact ⟨note10A,note10B⟩
  · exact ⟨note11A,note11B⟩
  · exact ⟨note12A,note12B⟩
  · exact ⟨note13A,note13B⟩
  · exact ⟨note14A,note14B⟩
  · exact ⟨note15A,note15B⟩
  · exact ⟨note16A,note16B⟩
  · exact ⟨note17A,note17B⟩
  · exact ⟨note18A,note18B⟩
  · exact ⟨note19A,note19B⟩
  · exact ⟨note20A,note20B⟩
  · exact ⟨note21A,note21B⟩
  · exact ⟨note22A,note22B⟩
  · exact ⟨note23A,note23B⟩
  · exact ⟨note24A,note24B⟩
  · exact ⟨note25A,note25B⟩
  · exact ⟨note26A,note26B⟩
  · exact ⟨note27A,note27B⟩
  · exact ⟨note28A,note28B⟩
  · exact ⟨note29A,note29B⟩
  · exact ⟨note30A,note30B⟩
  · exact ⟨note31A,note31B⟩
  · exact ⟨note32A,note32B⟩
  · exact ⟨note33A,note33B⟩
  · exact ⟨note34A,note34B⟩
  · exact ⟨note35A,note35B⟩
  · exact ⟨note36A,note36B⟩
  · exact ⟨note37A,note37B⟩
  · exact ⟨note38A,note38B⟩
  · exact ⟨note39A,note39B⟩
  · exact ⟨noteAA,noteAB⟩
  · exact ⟨noteBA,noteBB⟩

theorem annotations (k : Hand) : Annotated k (flagged k) := by
  obtain ⟨i,u⟩ := k
  cases u
  · exact (both_notes i).1
  exact (both_notes i).2

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
