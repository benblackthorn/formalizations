module

public import Cyc22OneRepeatCircularActual
public import Cyc22BandEightOneRepeatMixedUniverse
public import Cyc22BandEightOneRepeatPhysicalModTransport

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)
open RF.CyclicRootRoles.At22.OneRepeatCircular (Terms constantBuckets detTerms)

/-- At the normalized short row −1, the actual border carries −11 with
the +1 phase. At row +1 it carries +11 with the −1 phase. The two shifts
are still the original integer exponents; neither is replaced by a
constant sign attached to the shared column alone. -/
@[expose] def mixedSingleCorrection (h z : K) : Terms :=
  if z = -1 then [(100+(100-h.val),-11)]
  else if z = 1 then [(100+(100-10*h.val),11)] else []

theorem mixedSingleCorrection_length (h z : K) :
    (mixedSingleCorrection h z).length = 1 ↔ z ∈ ({-1,1} : Finset K) := by
  by_cases left : z = -1 <;> by_cases right : z = 1 <;>
    simp [mixedSingleCorrection,left,right,show (1 : K) ≠ -1 by decide]

theorem mixedSingleCorrection_read (h z : K) :
    correctionTerms h (-1) 1 z = mixedSingleCorrection h z := by
  simp only [correctionTerms,mixedSingleCorrection,show (-1 : K).val = 10 by decide,
    show (1 : K).val = 1 by decide,one_mul]

/-- Only this one physical complement row has a nonzero signed correction.
The statement is about the matched actual ascending row order. -/
theorem mixed_correction_unique {A : OneRepeatNormalizedChart}
    (known : A ∈ mixedOneRepeatCharts) (hz : A.Z.card = 5) :
    ∃! i : Fin 5, (mixedSingleCorrection A.h (ascendingKeys A.Z hz i).val).length = 1 := by
  classical
  let z := ascendingKeys A.Z hz
  obtain ⟨x,sole⟩ := Finset.card_eq_one.mp (mixed_chart_one_short known)
  have xread : x ∈ A.Z ∩ ({-1,1} : Finset K) := by rw [sole]; simp
  obtain ⟨i,at_i⟩ := z.surjective ⟨x,(Finset.mem_inter.mp xread).1⟩
  have ix : (z i).val = x := congrArg Subtype.val at_i
  refine ⟨i,(mixedSingleCorrection_length _ _).mpr ?_,?_⟩
  · change (z i).val ∈ ({-1,1} : Finset K)
    rw [ix]
    exact (Finset.mem_inter.mp xread).2
  · intro j hj
    have seen : (z j).val ∈ A.Z ∩ ({-1,1} : Finset K) :=
      Finset.mem_inter.mpr ⟨(z j).property,(mixedSingleCorrection_length _ _).mp hj⟩
    rw [sole,Finset.mem_singleton] at seen
    exact z.injective (Subtype.ext (seen.trans ix.symm))

/-- Exact normalized mixed matrix on the same two signed main terms.
The correction stays present at its unique original side. -/
@[expose] def mixedCircularBorder
    (h : K) (z : Fin 5 → K) (a : Fin 4 → K) : Matrix (Fin 5) (Fin 5) Terms :=
  fun i j => Fin.lastCases
    (exclusiveTerms (-1) h (-1) 1 (z i) ++ exclusiveTerms 1 h (-1) 1 (z i) ++
      mixedSingleCorrection h (z i))
    (fun k => [((z i).val*(a k).val,1)]) j

theorem mixedCircularBorder_read (h : K) (z : Fin 5 → K) (a : Fin 4 → K) :
    circularBorder h (-1) 1 z a = mixedCircularBorder h z a := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [circularBorder,mixedCircularBorder,Fin.lastCases_last,mixedSingleCorrection_read]
  · simp only [circularBorder,mixedCircularBorder,Fin.lastCases_castSucc]

/-- Constant determinant buckets for the mixed circular border in ascending order. -/
@[expose] def OneRepeatNormalizedChart.mixedIntegerZero (A : OneRepeatNormalizedChart) : Prop :=
  ∃ hz : A.Z.card = 5, ∃ ha : A.H.card = 4,
    constantBuckets (detTerms 5 (mixedCircularBorder A.h
      (fun i => (ascendingKeys A.Z hz i).val) (fun i => (ascendingKeys A.H ha i).val)))

theorem mixedIntegerZero_iff_circularIntegerZero (A : OneRepeatNormalizedChart) :
    A.mixedIntegerZero ↔ A.circularIntegerZero := by
  unfold OneRepeatNormalizedChart.mixedIntegerZero OneRepeatNormalizedChart.circularIntegerZero
  simp only [show (10 : K) = -1 by decide,mixedCircularBorder_read]

/-- Both trace conditions are tied to the same native chart: its exact
one-side support and the contradiction input of exact integer constancy. -/
theorem NativeLabels.positive_mixed_integer_zero
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (one : doubles U = 1) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    let A : OneRepeatNormalizedChart := ⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩
    A ∈ mixedOneRepeatCharts ∧ A.mixedIntegerZero :=
  ⟨L.positive_mixed_chart_mem q positive shared major one,
   (mixedIntegerZero_iff_circularIntegerZero _).mpr
     (L.positive_circularIntegerZero q positive shared)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
