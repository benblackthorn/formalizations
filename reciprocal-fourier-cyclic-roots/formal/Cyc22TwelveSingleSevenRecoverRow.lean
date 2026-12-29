module

public import Cyc22TwelveSingleSevenRow
import Mathlib.Data.Finset.Image

/-! Restore the omissions and both physical row slices, in both directions, in the fixed sorted
  chart. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row by_keys fork)

variable {U : Shore} {o : Row} {r r' : RowFrame U}

theorem original_omissions (h : Aligned o r) (h' : Aligned o r') :
    r.omissions = r'.omissions := by
  unfold RowFrame.omissions RowFrame.majorSites
  rw [h.side,h.start,h.scale,h'.side,h'.start,h'.scale]

theorem built_row (o : Row) {C : Finset K} (hc : C.card = 4) :
    ∃ r : RowFrame (rowOf o C), Aligned o r ∧ r.omissions = C := by
  let r : RowFrame (rowOf o C) :=
    ⟨o.1, base o.2, step o.2, step_ne o.2, (row_size_guard o hc).1,
      major_count o hc, (minor_slice o C).trans (sorted o.2).2⟩
  refine ⟨r,⟨rfl,rfl,rfl⟩,?_⟩
  change ((keys (rowOf o C) o.1).image (pull (base o.2) (step o.2)))ᶜ = C
  have hi : pull (base o.2) (step o.2) ∘ push (base o.2) (step o.2) = id :=
    funext (fun x => pull_push (step_ne o.2) _ x)
  rw [major_slice,Finset.image_image,hi,Finset.image_id,compl_compl]

theorem read_row (h : Aligned o r) : rowOf o r.omissions = U := by
  apply by_keys
  intro e
  rcases fork e o.1 with he|he
  · rw [he,major_slice]
    unfold RowFrame.omissions RowFrame.majorSites
    rw [compl_compl, h.side, h.start, h.scale, Finset.image_image]
    have hi : push (base o.2) (step o.2) ∘ pull (base o.2) (step o.2) = id :=
      funext (fun x => push_pull (step_ne o.2) _ x)
    rw [hi, Finset.image_id]
  · rw [he,minor_slice,opposite_keys h]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
