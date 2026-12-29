module

public import Cyc22TwelveSingleSevenOrient
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Construct the two ordered parity slices of U from their original minority pair and four
  omissions. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row material slices pair_size)

/-- Row sites assembled from the major omissions and the ordered pair. -/
@[expose] noncomputable def rowOf (o : Row) (C : Finset K) : Shore :=
  material fun e =>
    if e = o.1 then (Cᶜ).image (push (base o.2) (step o.2)) else o.2.val

theorem major_slice (o : Row) (C : Finset K) :
    keys (rowOf o C) o.1 = (Cᶜ).image (push (base o.2) (step o.2)) := by
  rw [rowOf,slices,ite_eq_left rfl]

theorem minor_slice (o : Row) (C : Finset K) :
    keys (rowOf o C) (opp o.1) = o.2.val := by
  rw [rowOf,slices,ite_eq_right (opp_ne _)]

theorem major_count (o : Row) {C : Finset K} (hc : C.card = 4) :
    (keys (rowOf o C) o.1).card = 7 := by
  have hi : Function.Injective (push (base o.2) (step o.2)) := by
    intro x y h
    have hs := congrArg (pull (base o.2) (step o.2)) h
    rwa [pull_push (step_ne o.2), pull_push (step_ne o.2)] at hs
  rw [major_slice, Finset.card_image_of_injective _ hi, Finset.card_compl, hc,
    show Fintype.card K = 11 from ZMod.card 11]

theorem row_size_guard (o : Row) {C : Finset K} (hc : C.card = 4) :
    (rowOf o C).card = 9 ∧ majority (rowOf o C) = 7 ∧ doubles (rowOf o C) ≤ 2 := by
  have ha := major_count o hc
  have hb : (keys (rowOf o C) (opp o.1)).card = 2 := by rw [minor_slice,pair_size]
  rw [← key_total, ← key_majority, ← key_inter]
  rcases bits o.1 with he|he
  · rw [he] at ha hb
    rw [show opp 0 = 1 from rfl] at hb
    rw [ha,hb]
    exact ⟨rfl,rfl,(Finset.card_le_card Finset.inter_subset_right).trans hb.le⟩
  · rw [he] at ha hb
    rw [show opp 1 = 0 from rfl] at hb
    rw [ha,hb]
    exact ⟨rfl,rfl,(Finset.card_le_card Finset.inter_subset_left).trans hb.le⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
