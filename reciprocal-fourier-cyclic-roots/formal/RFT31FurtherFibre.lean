module

public import RFT31FurtherOffsets
public import RFT31CyclicDual
public import RFT31CyclicMates
public import RFT31MotionScheme

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

variable {P : Raw} {t ω ν : ℂ}

theorem actualWeights (hp : samples P) (hw : IsPrimitiveRoot ω 26)
    (ht : ‖t‖ = 1) (b : Bool) :
    weights ω (source P t b) = CongruenceTorus.profile ω (plain P b t) := by
  rw [rephased hp (normNe ht), weights, sameIndividual hw (normNe (unitAt hp ht b 0))]
  funext k
  exact profile_transform hw (plain P b t) k

theorem identified (hw : IsPrimitiveRoot ω 26) (x y : Row) :
    y ∈ actual ω (weights ω x) ↔
    y 0 = 1 ∧ (∀ j, y j ≠ 0) ∧ CyclicFibre.period y = CyclicFibre.period x := by
  constructor
  · rintro ⟨h0,hn,he⟩
    exact ⟨h0,hn,same_period hw he⟩
  · rintro ⟨h0,hn,hp⟩
    refine ⟨h0,hn,?_⟩
    intro k
    unfold weights
    rw [profile_transform hw, profile_transform hw, hp]

/-- The support comparison is on literally the same candidate y. The
scheme conclusion is re-established at the requested Fourier labelling. -/
theorem anyLabel (hw : IsPrimitiveRoot ω 26) (hv : IsPrimitiveRoot ν 26) (x : Row)
    (h : full ω (weights ω x)) : full ν (weights ν x) := by
  apply fullOfSupport
  apply h.2.subset
  intro y hy
  exact (identified hw x y).mpr ((identified hv x y).mp hy)

theorem oneGuard (hp : samples P) (hw : IsPrimitiveRoot ω 26)
    (ht : ‖t‖ = 1) (b : Bool)
    (hc : BoundaryFibre.avoids 26 (CongruenceTorus.profile (point 26) (plain P b t))) :
    full ω (weights ω (source P t b)) := by
  apply anyLabel root26 hw
  rw [actualWeights hp root26 ht]
  apply BoundaryFibre.finite_fibre (cyclic_dual root26)
  rw [show Fintype.card Time = 26 from ZMod.card 26]
  exact hc

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
