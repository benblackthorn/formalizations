module

public import Cyc22BandEightOneRepeatMixedIntegerReadback
import RFW8CircularBorderParity

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)
open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive)
open RF.CyclicRootRoles.At22.OneRepeatCircular (Terms evalTerms detTerms)
open RF.Central11.CoefficientSaturation

/-- Exact half of the actual two exclusive terms: exponents unchanged. -/
private def parityHalfExclusive (v h z : K) : Terms :=
  [(z.val*v.val+(100-(1 : K).val*h.val)+(100-(-1 : K).val*v.val),1),
   (z.val*v.val+(100-(-1 : K).val*h.val)+(100-(1 : K).val*v.val),-1)]

private def parityUnitCorrection (h z : K) : Terms :=
  if z = -1 then [(100+(100-h.val),-1)]
  else if z = 1 then [(100+(100-10*h.val),1)] else []

private theorem parity_exclusive_read (w : ℂ) (v h z : K) :
    evalTerms w (exclusiveTerms v h (-1) 1 z) =
      2 * evalTerms w (parityHalfExclusive v h z) := by
  simp [exclusiveTerms,parityHalfExclusive,evalTerms]; ring

private theorem parity_correction_read (w : ℂ) (h z : K) :
    evalTerms w (mixedSingleCorrection h z) =
      11 * evalTerms w (parityUnitCorrection h z) := by
  by_cases hl : z = -1 <;> by_cases hr : z = 1 <;>
    simp [mixedSingleCorrection,parityUnitCorrection,evalTerms,hl,hr,
      show (1 : K) ≠ -1 by decide]

/-- Exact integer constancy is impossible in the actual overlap-one
chart. No modular-primary coverage packet or generated leaf is imported. -/
theorem mixed_integer_zero_impossible_by_parity {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {A : OneRepeatNormalizedChart} (domain : A ∈ mixedOneRepeatCharts)
    (zero : A.mixedIntegerZero) : False := by
  classical
  obtain ⟨hz,ha,hconst⟩ := zero
  let z := fun i : Fin 5 => (ascendingKeys A.Z hz i).val
  let a := fun i : Fin 4 => (ascendingKeys A.H ha i).val
  have zi : Function.Injective z :=
    Subtype.val_injective.comp (ascendingKeys A.Z hz).injective
  have ai : Function.Injective a :=
    Subtype.val_injective.comp (ascendingKeys A.H ha).injective
  let full (i : Fin 5) :=
    exclusiveTerms (-1) A.h (-1) 1 (z i) ++
      exclusiveTerms 1 A.h (-1) 1 (z i) ++ mixedSingleCorrection A.h (z i)
  let main (i : Fin 5) :=
    parityHalfExclusive (-1) A.h (z i) ++ parityHalfExclusive 1 A.h (z i)
  let corr (i : Fin 5) := parityUnitCorrection A.h (z i)
  have entries (i : Fin 5) :
      evalTerms w (full i) =
        2*evalTerms w (main i)+11*evalTerms w (corr i) := by
    simp only [full, main, corr,
      RF.CyclicRootRoles.At22.OneRepeatCircular.eval_append,
      parity_exclusive_read, parity_correction_read]
    ring
  obtain ⟨i,hi,unique⟩ := mixed_correction_unique domain hz
  have both : z i = -1 ∨ z i = 1 := by
    have h := (mixedSingleCorrection_length A.h (z i)).mp hi
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  have off (j : Fin 5) (ne : j ≠ i) : corr j = [] := by
    have hl : z j ≠ -1 := fun eq => ne (unique j
      ((mixedSingleCorrection_length A.h (z j)).mpr (by simp [eq])))
    have hr : z j ≠ 1 := fun eq => ne (unique j
      ((mixedSingleCorrection_length A.h (z j)).mpr (by simp [eq])))
    simp [corr,parityUnitCorrection,hl,hr]
  obtain ⟨r,s,hs,hit⟩ : ∃ (r : ℕ) (s : ℤ), (s = 1 ∨ s = -1) ∧
      corr i = [(r,s)] := by
    rcases both with hl | hr
    · exact ⟨100+(100-A.h.val),-1,Or.inr rfl,by simp [corr,parityUnitCorrection,hl]⟩
    · exact ⟨100+(100-10*A.h.val),1,Or.inl rfl,
        by simp [corr,parityUnitCorrection,hr,show (1 : K) ≠ -1 by decide]⟩
  have impossible := w8_single_correction_excludes_zero hw z a full main corr
    entries zi ai i r s hs hit off
  change ¬ RF.CyclicRootRoles.At22.OneRepeatCircular.constantBuckets
    (detTerms 5 (mixedCircularBorder A.h z a)) at impossible
  exact impossible hconst

/-- Actual native chart construction and parity alone exclude the mixed
one-row-repeat, one-column-repeat branch at the originally supplied q. -/
theorem no_mixed_positive_by_parity (q : C22ProjectiveRoot) {U V : Shore}
    (positive : (U,V) ∈ positiveSites q 8 8)
    (α β : Fin 2) (widthU : U.card = 8) (widthV : V.card = 8)
    (majorU : (keys U α).card = 6) (majorV : (keys V β).card = 5)
    (oneU : doubles U = 1) (oneV : doubles V = 1) : False := by
  have repeatCard : (keys V β ∩ keys V (opp β)).card = 1 := by
    have hb : β = 0 ∨ β = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) β
    rcases hb with rfl | rfl
    · rw [show opp (0 : Fin 2) = 1 by decide,key_inter,oneV]
    · rw [show opp (1 : Fin 2) = 0 by decide,Finset.inter_comm,key_inter,oneV]
  obtain ⟨h,shared⟩ := Finset.card_eq_one.mp repeatCard
  let labels := nativeLabels U V α β widthU widthV majorU majorV h shared
  obtain ⟨domain,zero⟩ := labels.positive_mixed_integer_zero q positive
    shared majorU oneU
  exact mixed_integer_zero_impossible_by_parity (inverseEvaluationRoot_primitive q)
    domain zero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
