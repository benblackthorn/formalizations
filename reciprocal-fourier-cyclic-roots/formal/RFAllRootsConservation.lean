module

public import RFAllRootsRoster
import Mathlib.Order.Filter.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.AllRoots

open Module Filter Topology Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι : Type*} [Fintype ι] (F H : ι → MvPolynomial ι ℂ)

/-- All-roots conservation for an actual square affine pencil.
The open-capture condition is needed even for pencils with empty centre. -/
theorem conserve [Module.Finite ℂ (CoordRing F)] (h : Captures F H) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, Module.Finite ℂ (CoordRing (fixedRows F H ε)) ∧
      finrank ℂ (CoordRing (fixedRows F H ε)) = finrank ℂ (CoordRing F) := by
  classical
  let : Fintype (solutions F) := (support_finite F).fintype
  obtain ⟨B, hb, hd, he⟩ := windows F H
  have hc : solutions F ⊆ ⋃ p, B p := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, (hb ⟨q, hq⟩).2⟩
  have hnear := h _ (isOpen_iUnion fun p => (hb p).1) hc
  have hz : ∀ᶠ ε : ℂ in 𝓝 0, ∀ p, ∃ Z, Parcel F (fixedRows F H ε) (B p) p Z :=
    eventually_all.mpr he
  refine (hnear.and (hz.filter_mono nhdsWithin_le_nhds)).mono ?_
  rintro ε ⟨he', hz'⟩
  choose Z hZ using hz'
  exact roster F _ B hd he' Z hZ

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.AllRoots
