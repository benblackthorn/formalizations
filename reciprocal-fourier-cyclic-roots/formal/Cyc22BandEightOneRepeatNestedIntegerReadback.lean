module

public import Cyc22OneRepeatCircularActual
public import Cyc22BandEightOneRepeatPhysicalModTransport
public import Cyc22BandEightOneRepeatNestedUniverse

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)
open RF.CyclicRootRoles.At22.OneRepeatCircular (Terms constantBuckets detTerms)

/-- The nested determinant's actual two signed summands, without the
minority-site correction that vanishes on all five literal rows. -/
@[expose] def nestedCircularBorder
    (h : K) (z : Fin 5 → K) (a : Fin 4 → K) : Matrix (Fin 5) (Fin 5) Terms :=
  fun i j => Fin.lastCases
    (exclusiveTerms (-1) h (-1) 1 (z i) ++ exclusiveTerms 1 h (-1) 1 (z i))
    (fun k => [((z i).val*(a k).val,1)]) j

theorem nestedCircularBorder_read (h : K) (z : Fin 5 → K) (a : Fin 4 → K)
    (avoid : ∀ i, z i ≠ -1 ∧ z i ≠ 1) :
    circularBorder h (-1) 1 z a = nestedCircularBorder h z a := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [circularBorder,nestedCircularBorder,Fin.lastCases_last,correctionTerms,
      ite_eq_right (avoid i).1,ite_eq_right (avoid i).2,List.append_nil]
  · simp only [circularBorder,nestedCircularBorder,Fin.lastCases_castSucc]

/-- The normalized integer condition used by the nested chart checker.
The row and column orders are identical to the original mounted receiver. -/
@[expose] def OneRepeatNormalizedChart.nestedIntegerZero (A : OneRepeatNormalizedChart) : Prop :=
  ∃ hz : A.Z.card = 5, ∃ ha : A.H.card = 4,
    constantBuckets (detTerms 5 (nestedCircularBorder A.h
      (fun i => (ascendingKeys A.Z hz i).val) (fun i => (ascendingKeys A.H ha i).val)))

theorem nestedIntegerZero_iff_circularIntegerZero {A : OneRepeatNormalizedChart}
    (inDomain : A ∈ nestedOneRepeatCharts) :
    A.nestedIntegerZero ↔ A.circularIntegerZero := by
  have read (hz : A.Z.card = 5) (ha : A.H.card = 4) :
      circularBorder A.h (10 : K) 1
        (fun i => (ascendingKeys A.Z hz i).val) (fun j => (ascendingKeys A.H ha j).val) =
      nestedCircularBorder A.h
        (fun i => (ascendingKeys A.Z hz i).val) (fun j => (ascendingKeys A.H ha j).val) := by
    rw [show (10 : K) = -1 by decide]
    exact nestedCircularBorder_read _ _ _ fun i =>
      nested_chart_avoids_short inDomain _ (ascendingKeys A.Z hz i).property
  constructor
  · rintro ⟨hz,ha,e⟩
    exact ⟨hz,ha,(read hz ha).symm ▸ e⟩
  · rintro ⟨hz,ha,e⟩
    exact ⟨hz,ha,read hz ha ▸ e⟩

/-- Original nested positivity reaches exact integer constancy on the
actual normalized uncorrected matrix. No modular test enters. -/
theorem NativeLabels.positive_nested_integer_zero
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (doubled : doubles U = 2) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    (⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
      OneRepeatNormalizedChart).nestedIntegerZero :=
  (nestedIntegerZero_iff_circularIntegerZero
    (L.positive_nested_chart_mem q positive shared major doubled)).mpr
      (L.positive_circularIntegerZero q positive shared)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
