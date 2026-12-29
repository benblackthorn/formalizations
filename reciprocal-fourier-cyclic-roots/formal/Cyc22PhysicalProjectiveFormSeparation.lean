module

public import Cyc22PhysicalProjectiveDeconeAdapter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! Nonzero, nonproportional forms on the original C22 tagged labels. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22FourierCoefficient_zeroSite (q : C22ProjectiveRoot) (j : Fin 22) :
    (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j) 0 = 1 := by
  calc
    _ = q.val ^ (j.val * 0) := c22PhysicalProjective_fourierCoefficient q j 0
    _ = 1 := by rw [Nat.mul_zero, pow_zero]

theorem c22PhysicalProjective_form_ne_zero (q : C22ProjectiveRoot) (i : FourierTag22) :
    (c22PhysicalProjectiveDecone q).form i ≠ 0 := by
  intro h
  have hAt (a : Fin 22) : (c22PhysicalProjectiveDecone q).coefficient i a = 0 := by
    change (c22PhysicalProjectiveDecone q).form i (coordinateVector a) = 0
    simp only [h, LinearMap.zero_apply]
  cases i with
  | inl i =>
      exact one_ne_zero (by
        simpa only [c22PhysicalProjective_coordinateCoefficient, ite_true] using hAt i)
  | inr j =>
      exact one_ne_zero (by simpa only [c22FourierCoefficient_zeroSite] using hAt 0)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
