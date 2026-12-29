module

public import Cyc22BandEight54Recover

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

/-- The exact original directed filter. There is no symmetry multiplier,
rank premise, or correction by the transpose. -/
@[expose] def sector (q : C22ProjectiveRoot) : Finset (Shore × Shore) :=
  (positiveSites q 8 8).filter fun T => majority T.1 = 5 ∧ majority T.2 = 4

theorem exact_image (q : C22ProjectiveRoot) :
    sector q = Finset.univ.image Ticket.pair := by
  ext T
  rcases T with ⟨U,V⟩
  rw [sector,Finset.mem_filter,image_iff]
  constructor
  · rintro ⟨pos,five,four⟩
    have raw := pos
    unfold positiveSites at raw
    obtain ⟨sizes,fit,_⟩ := Finset.mem_filter.mp raw
    obtain ⟨hu,hv⟩ := mem_shape.mp sizes
    obtain ⟨a,sh⟩ := orient (U := U) (V := V) hu hv five four
    obtain ⟨w,hw⟩ := recover sh fit q hv five pos
    exact ⟨w,hw⟩
  · rintro ⟨w,e⟩
    have r : w.row = U := congrArg Prod.fst e
    have c : w.col = V := congrArg Prod.snd e
    subst U
    subst V
    exact ⟨realizes q w,w.row_shape.2.1,w.col_shape.2.1⟩

/-- Independent of the other three fields and of the target band total. -/
theorem fiveFour (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 5 ∧ majority T.2 = 4).card = 2734600 := by
  change (sector q).card = 2734600
  rw [exact_image,Finset.card_image_of_injective _ Ticket.pair_injective,
    Finset.card_univ,ticket_count]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
