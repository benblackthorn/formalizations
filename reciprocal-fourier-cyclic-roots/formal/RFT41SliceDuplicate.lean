module

import RFT41CaptureRecover
public import RFT41SliceAmbient
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

/-- An old restriction that vanishes kills the entire slice algebra,
including potential nilpotents. Use its very own inverse equation. -/
theorem duplicate (hd : L d ≠ 0) {i : Old d} (hi : sliced L d i = 0) :
    Module.Finite ℂ (CoordRing (sliceRows P d)) ∧
      finrank ℂ (CoordRing (sliceRows P d)) = 0 := by
  obtain ⟨a, ha⟩ := choose_test d hd
  let p := generic (sliceRows P d)
  have hz : location P p.val (old L d i) = 0 := by
    rw [← into_read d ha _ (on_slice P d p)]
    change intoWall d ha (location P p.val) (sliced L d i) = 0
    rw [hi, map_zero]
  have h := mark_old P d p i
  rw [hz, zero_mul] at h
  have vanish (x : CoordRing (sliceRows P d)) : x = 0 := by
    rw [← one_mul x, ← h, zero_mul]
  let : Subsingleton (CoordRing (sliceRows P d)) :=
    ⟨fun x y => (vanish x).trans (vanish y).symm⟩
  exact ⟨Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] CoordRing (sliceRows P d))
    (fun x => ⟨0, Subsingleton.elim _ _⟩), Module.finrank_zero_of_subsingleton⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
