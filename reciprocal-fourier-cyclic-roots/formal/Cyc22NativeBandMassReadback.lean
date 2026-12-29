module

public import Cyc22HistoricalWeightGeometry
public import Cyc22BandMassTransport
import Cyc22RectOriginal
import Cyc22RectNumberGeometry

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace NativeWeightReadback

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.GapTwo.LocalRoute (high low shared firstTest secondTest fires)
open Cyc22.Rect (figures untagged_rank)
open Cyc22.Rect.Grading (fits_order)

/-- Equal physical minority sizes and fitted equal widths imply an untagged
native rectangle, hence full rank. No cardinality or band payment is assumed. -/
theorem fitted_tie_rank (q : C22ProjectiveRoot) (p : Masks)
    (he : p.1.card=p.2.card) (tie : bandMinority p.1=bandMinority p.2)
    (hf : Fits p) : (c22OrderedFourierMinor q p.1 p.2).rank=p.1.card := by
  have a : high p.1 + low p.1 = p.1.card := (figures p.1).1
  have b : high p.2 + low p.2 = p.2.card := (figures p.2).1
  unfold bandMinority at tie
  rw [← (HistoricalWeight.same_statistics p.1).1,
    ← (HistoricalWeight.same_statistics p.2).1] at tie
  have hh : high p.1=high p.2 := by omega
  have hl : low p.1=low p.2 := by omega
  have c := (fits_order he.le).mp
    ((HistoricalWeight.same_capacity (p := p) he.le).mp hf)
  have off : ¬Cyc22.GapTwo.LocalRoute.fires p := by
    have neg : ¬(high p.2<high p.1 ∧ shared p.2<low p.1) := by
      intro h
      omega
    unfold Cyc22.GapTwo.LocalRoute.fires
    rw [ite_eq_right neg]
    intro h
    unfold Cyc22.GapTwo.LocalRoute.secondTest at h
    omega
  rw [HistoricalWeight.same_rank]
  exact untagged_rank q.property p.1 p.2 he.le c.1 c.2 off

theorem ties_zero (q : C22ProjectiveRoot) (s : ℕ) :
    (∑ p ∈ shape s s, tiedLoss q p) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨a,b⟩ := mem_shape.mp hp
  have he : p.1.card=p.2.card := a.trans b.symm
  rw [tiedLoss]
  by_cases tie : bandMinority p.1=bandMinority p.2
  · rw [ite_eq_left tie,trimmed]
    by_cases hf : Fits p
    · rw [ite_eq_left hf,loss_sites,fitted_tie_rank q p he tie hf,sub_self]
    · rw [ite_eq_right hf]
  · rw [ite_eq_right tie]

/-- The actual weighted orbit sum equals the literal fitted positive sum at the
supplied root. This derives the old equal-size conventions without an old
numeric tie oracle, and keeps every rank deficit rather than only its support. -/
theorem original_band (q : C22ProjectiveRoot) {s : ℕ} :
    bandTotal s=∑ p∈positiveSites q s s,loss q (sites p) := by
  calc
    bandTotal s = ∑ p∈shape s s, trimmed q p := by
      rw [diagonal_read,ties_zero,zero_add]
    _ = ∑ p∈shape s s, if Fits p then loss q (sites p) else 0 := by rfl
    _ = ∑ p∈positiveSites q s s,loss q (sites p) :=
      (WeightReadback.ordered_fits q s s).symm

end NativeWeightReadback
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
