module

public import Cyc22SquareSlack
public import Cyc22ActualCentralResidualCorank
public import Cyc22ActualPositiveTransformCore

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Original-label zero extension, shared by edge and channel rank proofs. -/
@[expose] def zeroFill (U : Shore) (x : ↥U → ℂ) (i : Fin 22) : ℂ :=
  if hi : i ∈ U then x ⟨i,hi⟩ else 0

theorem zeroFill_supported (U : Shore) (x : ↥U → ℂ) :
    ∀ i, zeroFill U x i ≠ 0 → i ∈ U := by
  intro i hi
  by_contra hn
  exact hi (dite_eq_right hn)

theorem zeroFill_transform (q : C22ProjectiveRoot) (U V : Shore) (x : ↥U → ℂ)
    (hx : ∑ i : ↥U, x i • (c22OrderedFourierMinor q U V).row i = 0) :
    ∀ j ∈ V, c22ActualPositiveTransform q (zeroFill U x) j = 0 := by
  intro j hj
  let g (i : Fin 22) := zeroFill U x i * q.val ^ (i.val * j.val)
  calc
    _ = ∑ i ∈ U, g i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro i _ hi
      simp only [g,zeroFill,dite_eq_right hi,zero_mul]
    _ = ∑ i : ↥U, g i.val := Finset.sum_subtype U (fun _ => Iff.rfl) g
    _ = (∑ i : ↥U, x i • (c22OrderedFourierMinor q U V).row i) ⟨j,hj⟩ := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change zeroFill U x i.val * q.val ^ (i.val.val * j.val) =
        x i * c22OrderedFourierMinor q U V i ⟨j,hj⟩
      rw [zeroFill,dite_eq_left i.property,c22OrderedFourierMinor_entry]
    _ = 0 := by rw [hx]; rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
