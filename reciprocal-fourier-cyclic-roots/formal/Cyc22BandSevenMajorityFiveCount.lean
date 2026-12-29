module

public import Cyc22BandSevenMajorityFiveRecover
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve

noncomputable section

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem exact_image (q : C22ProjectiveRoot) :
    raw q = Finset.univ.image Ticket.pair := by
  ext p
  rcases p with ⟨U,V⟩
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · exact no_missed q
  · rintro ⟨w,hw⟩
    rw [← hw]
    exact no_extra q w

theorem raw_count (q : C22ProjectiveRoot) :
    ((positiveSites q 7 7).filter fun T =>
      majority T.1 = 5 ∧ majority T.2 = 4).card = 629200 := by
  change (raw q).card = 629200
  rw [exact_image,Finset.card_image_of_injective _ Ticket.pair_injective,
    Finset.card_univ,Ticket.count]

/-- The removable part has not yet been subtracted from raw_count.
The tight five- and six-majority labels are disjoint. Only the
inherited directed-to-ordered equality restores the opposite order. -/
theorem signed_seventh (q : C22ProjectiveRoot) :
    ((remaining q).filter fun T => majority T.1 = 5).card = 435600 ∧
    (remaining q).card = 484000 ∧
    (forward q).card = 793760 ∧
    (positiveSites q 7 7).card = 1587520 ∧ bandTotal 7 = 1587520 := by
  obtain ⟨five,tight,bill⟩ := recover_tight q (raw_count q)
  have f : (forward q).card = 793760 := by rw [forward_count,tight]
  exact ⟨five,tight,f,by rw [twice_forward,f],bill⟩

/-- The literal b7 input of the signed adjacent-width reduction. -/
theorem seventh (q : C22ProjectiveRoot) : bandTotal 7 = 1587520 :=
  (signed_seventh q).2.2.2.2

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
