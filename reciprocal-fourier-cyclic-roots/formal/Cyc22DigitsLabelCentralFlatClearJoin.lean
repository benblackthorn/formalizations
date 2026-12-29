module

public import Cyc22DigitsLabelCentralFlatGenericRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {b c : Bool} {s t u v y z : F} {N : Keys}

theorem from_marks (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    Collision (chart u v N) (ruler y z s) (ruler y z t) :=
  ⟨chart_band m,(ruler_inj hyz).ne hst,(coefficient_gate q b c m hst hyz).mp hm⟩

theorem from_mate (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    Collision (reflected (chart u v N)) (ruler s t y) (ruler s t z) :=
  ⟨reflect_band (chart_band m),(ruler_inj hst).ne hyz,complement_stencil m hst hyz hm⟩

theorem read_original (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    lineBin q (pairedRow b {s,t} {y,z},markedColumn c u v N) =
      readAt (chart u v N) (ruler y z s) := by
  have he := (marked_iff q b c m hst hyz).mp hm
  rw [marked_read q b c m hst hyz he,normalized_bin q m.apart hyz]

theorem regular_joint (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1)
    (ha : RegularRead (chart u v N)) (hb : RegularRead (reflected (chart u v N))) :
    Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) :=
  (coefficient_joint b c m hst hyz hm).mpr
    ⟨ha _ _ (from_marks m hst hyz hm),hb _ _ (from_mate m hst hyz hm)⟩

theorem generic_joint (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1)
    (h : GenericChart (chart u v N)) :
    Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) :=
  regular_joint m hst hyz hm h.regular h.reverse.regular

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
