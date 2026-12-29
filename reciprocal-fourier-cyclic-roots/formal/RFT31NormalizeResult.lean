module

public import RFT31NormalizeFull
import RFT31HalfGeneric
import RFT31LastPrinted

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase

open NinthRoster NinthRoster.CyclicFibre AnchorSlot

variable {u ω t : ℂ}

theorem outsideOrOpposite (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : IsOfFinOrder t) (i : Fin 29) (b : Bool) (h : t ^ 12 ≠ 1 ∨ i = 16) :
    atFull i b u ω t := by
  rcases h with h | rfl
  · apply byFull hu hw (torsionNorm ht)
    exact (Carry.outside_twelfth i b u ω t (orderOf t) hu hw ht.orderOf_pos
      (IsPrimitiveRoot.orderOf t) h).1
  · exact atOpposite hu hw ht b

theorem directlyGeneric (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (i : Fin 29) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ t : ℂ, ‖t‖ = 1 → t ∉ E → ∀ b, atFull i b u ω t := by
  obtain ⟨E, hE, hc⟩ := HalfGuard.directly_generic i u ω hu hw
  refine ⟨E,hE,?_⟩
  intro t ht hn b
  exact byFull hu hw ht (hc t (normNe ht) hn b).1

/-- Original 29 starts, not 29 different orbits. -/
theorem normalized29 : signedStarts := by
  refine ⟨role17,?_⟩
  intro i u ω hu hw
  exact ⟨fun b _ ht => ⟨byTorsion hu ht i b, outsideOrOpposite hu hw ht i b⟩,
    directlyGeneric hu hw i⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
