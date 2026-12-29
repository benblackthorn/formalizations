module

public import Cyc22DigitsLabelCentralFlatJetDuoTagImage

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Four ordered tags, two independent parity flags, all
row maps, and one sign representative per column map. -/
theorem axial_count : axialPairs.card = 96800 := by
  rw [draw_card axial true axialPairs axial_clean axial_unique (painted_iff axial true)]
  decide

/-- Three ordered tags. Here no reflection is factored out. -/
theorem oblique_count : obliquePairs.card = 145200 := by
  rw [draw_card oblique false obliquePairs oblique_clean oblique_unique
    (painted_iff oblique false)]
  decide

theorem shifted_count (q : C22ProjectiveRoot) : (shiftedPairs q).card = 242000 := by
  rw [shifted_image,Finset.card_union_of_disjoint shifted_apart,axial_count,oblique_count]

theorem ordered_four (q : C22ProjectiveRoot) : (sectorMasks q 4).card = 338800 := by
  rw [mean_split,ordinary_count,shifted_count]

theorem four_live (q : C22ProjectiveRoot) :
    jointIn q (sectorMasks q 4) = sectorMasks q 4 := by
  ext p
  rw [jointIn_mem]
  exact ⟨And.left,fun hp => ⟨hp,(five_fixed q).joint hp⟩⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
