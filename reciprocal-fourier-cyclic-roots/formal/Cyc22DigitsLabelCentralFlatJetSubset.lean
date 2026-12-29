module

public import Cyc22DigitsLabelCentralFlatJetPinTotal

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

/-- Sector 2 restricted to the three proved column families.
No assertion of exhaustion is built into this definition. -/
abbrev coloured (q : C22ProjectiveRoot) :=
  plainSlice q ∪ (restrictTwo q pinsC ∪ restrictTwo q pinsR)

variable {q : C22ProjectiveRoot} {m : Masks}

theorem coloured_mem :
    m ∈ coloured q ↔ m ∈ sectorMasks q 2 ∧ (doubles m.2 = 0 ∨ m.2 ∈ pinsC ∪ pinsR) := by
  simp only [coloured,plainSlice,restrictTwo,Finset.mem_union,Finset.mem_filter,
    and_or_left]

theorem coloured_sub (q : C22ProjectiveRoot) : coloured q ⊆ sectorMasks q 2 :=
  fun _ h => (coloured_mem.mp h).1

theorem pins_restrict_apart (q : C22ProjectiveRoot) :
    Disjoint (restrictTwo q pinsC) (restrictTwo q pinsR) := by
  apply Finset.disjoint_left.mpr
  exact fun _ hc hr => Finset.disjoint_left.mp pins_apart (Finset.mem_filter.mp hc).2
    (Finset.mem_filter.mp hr).2

theorem plain_restrict_apart (q : C22ProjectiveRoot) :
    Disjoint (plainSlice q) (restrictTwo q pinsC ∪ restrictTwo q pinsR) := by
  apply Finset.disjoint_left.mpr
  intro m hm hn
  have hh : m.2 ∈ pinsC ∪ pinsR := by
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hn with h | h
    · exact .inl (Finset.mem_filter.mp h).2
    · exact .inr (Finset.mem_filter.mp h).2
  exact one_ne_zero ((pinned_double hh).symm.trans (Finset.mem_filter.mp hm).2)

theorem coloured_total (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) :
    (∑ m ∈ coloured q, taggedPrice q f w m) =
      600160*f (0,0)+493680*f (1,0)+87120*f (0,1)+1045440*f (2,1) := by
  rw [coloured,Finset.sum_union (plain_restrict_apart q),
    Finset.sum_union (pins_restrict_apart q),plain_total,pinC_total,pinR_total]
  ring

theorem coloured_bill (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) :
    (∑ m ∈ coloured q, taggedPrice q f w m) = bill (rates 2) f w := by
  rw [coloured_total]
  change _ = 600160*f (0,0)+493680*f (1,0)+87120*f (0,1)+1045440*f (2,1)+0*w
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
