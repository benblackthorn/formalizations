module

public import RFT31HalfRestrict
public import RFT31SlotMates
public import RFT31CyclicDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot NinthRoster

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

theorem profile_fibre (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : t ≠ 0) (i : Fin 29) (b : Bool)
    (hs : ∀ S r, ¬obstruction (individual i (!b) u ω t) S r) :
    exactFibre i b u ω t := by
  have hh : BoundaryFibre.avoids 26 (individual i (!b) u ω t) := by
    intro S hS hU r hp hr he
    exact hs S r ⟨hS, hU, hp, hr, by simpa only [Nat.cast_ofNat] using he⟩
  have hd : BoundaryFibre.avoids (Fintype.card Label) (individual i (!b) u ω t) := by
    simpa only [Label, ZMod.card] using hh
  refine ⟨BoundaryFibre.finite_fibre (CyclicFibre.cyclic_dual hw) hd 0, ?_⟩
  intro hv
  have hx : Indexed.mating (member i b u t) (member i (!b) u t) := by
    have hp := (actual_29 i u hu).1 t ht
    cases b
    · exact hp
    · intro k hk
      rw [add_comm]
      exact hp k hk
  exact reciprocal_rows hw (unit_member hu hv i b) (unit_member hu hv i (!b)) hx

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
