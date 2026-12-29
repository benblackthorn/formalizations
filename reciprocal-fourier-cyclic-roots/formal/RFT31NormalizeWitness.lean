module

import RFT31SlotMates
public import RFT31NormalizeLaw
import RFT31SlotPrinted
import RFT31IncidenceOrder
import RFT31PacketTime

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase

open NinthRoster NinthRoster.CyclicFibre AnchorSlot

variable {u ω t : ℂ} {x : Time → ℂ}

theorem memberOrder (hu : IsPrimitiveRoot u 3) (ht : IsOfFinOrder t)
    (i : Fin 29) (b : Bool) (j : Time) : IsOfFinOrder (member i b u t j) := by
  let p := word i b
  have hn := normNe (torsionNorm ht)
  change IsOfFinOrder (original (start p u) (height p) t j)
  rw [read_entry (bounds p) hn j]
  have h0 : IsOfFinOrder (t ^ (-1 : ℤ)) := by
    rw [zpow_neg_one, ← one_div]
    exact CongruenceTorus.Indexed.quotient_order IsOfFinOrder.one ht
  apply h0.mul
  change IsOfFinOrder (u ^ tone p j.val * t ^ (centered (start p u) (height p) (-1)).height j)
  exact IsOfFinOrder.mul (hu.isOfFinOrder (by decide)).pow ht.pow

theorem strandOrder (hu : IsPrimitiveRoot u 3) (ht : IsOfFinOrder t)
    (i : Fin 29) (b : Bool) (j : Time) : IsOfFinOrder (strand i b u t j) :=
  CongruenceTorus.Indexed.quotient_order (memberOrder hu ht i b j) (memberOrder hu ht i b 0)

theorem strandPair (hu : IsPrimitiveRoot u 3) (ht : ‖t‖ = 1) (i : Fin 29) (b : Bool) :
    strand i (!b) u t ∈ mates (strand i b u t) := by
  have hx := unit_member hu ht i b
  have hy := unit_member hu ht i (!b)
  refine ⟨atZero hy, unitZero hx, unitZero hy, ?_⟩
  unfold strand
  rw [sameLag (unit_ne hx 0), sameLag (unit_ne hy 0)]
  exact AnchorSlot.joint i b hu (normNe ht)

theorem byTorsion (hu : IsPrimitiveRoot u 3) (ht : IsOfFinOrder t)
    (i : Fin 29) (b : Bool) : atTorsion i b u t := by
  have hn := torsionNorm ht
  have hx := unit_member hu hn i b
  have he := sameTorsion hx
  refine ⟨atZero hx, strandOrder hu ht i b, ⟨strandPair hu hn i b, strandOrder hu ht i (!b)⟩,
    he, ?_⟩
  change (torsionMates (fixedZero (member i b u t))).Finite
  rw [he]
  have hf := (actual_29 i u hu).2 t ht
  cases b
  · exact hf.1
  · exact hf.2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
