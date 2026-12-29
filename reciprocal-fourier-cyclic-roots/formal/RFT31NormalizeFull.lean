module

public import RFT31NormalizeWitness
public import RFT31NormalizeSigned
import RFT31SlotMates
import RFT31CyclicMates
import RFT31CyclicUnit
import RFT31CyclicRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase

open NinthRoster NinthRoster.CyclicFibre AnchorSlot

variable {u ω t : ℂ} {x : Time → ℂ}

theorem byFull {i : Fin 29} {b : Bool}
    (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : ‖t‖ = 1)
    (hf : full ω (individual i (!b) u ω t)) : atFull i b u ω t := by
  have hx := unit_member hu ht i b
  have hy := unit_member hu ht i (!b)
  have hm := strandPair hu ht i b
  have he : spectrum i (!b) u ω t = individual i (!b) u ω t :=
    sameIndividual hw (unit_ne hy 0)
  have hv := mate_iff (w := spectrum i (!b) u ω t) hw hm (fun _ => rfl)
  have hf' : full ω (spectrum i (!b) u ω t) := by rw [he]; exact hf
  exact ⟨atZero hx, hm, he, hf', hv, finite_mates hf' hv⟩

theorem atOpposite (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : IsOfFinOrder t) (b : Bool) : atFull 16 b u ω t := by
  have hn := torsionNorm ht
  apply byFull hu hw hn
  have hf := (opposite_all_torsion b u ω t hu hw ht).1
  have he : individual 16 (!b) u ω t = P17.power (!b) u ω t := by
    unfold individual
    rw [originalP17]
    exact funext (signed_profile (!b) hu hn ω)
  rw [he]
  exact hf.2.2.1

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
