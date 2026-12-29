module

public import Cyc22BandEightSkewNecessaryMasks

import Mathlib.Data.Fintype.Sets

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped Classical
open AdjFold.Twelve (opp opp_ne)
open AdjFold.Twelve.DoubleIndex (by_keys fork)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

private theorem skewRowOmit_neg (o r : K) : skewRowOmit o (-r) = skewRowOmit o r := by
  have B : standardSkewRow.image (fun x : K => -x) = standardSkewRow := by decide
  have h : (standardSkewRow.image (fun x : K => -x)).image (fun x => o+r*x) =
      skewRowOmit o (-r) := by
    rw [Finset.image_image,skewRowOmit]
    apply congrArg (fun f : K → K => standardSkewRow.image f)
    funext x
    change o+r*(-x)=o+(-r)*x
    ring
  rw [← h,B,skewRowOmit]

private theorem skewRowY_neg (t : Fin 3) (o r : K) :
    skewRowY t o (-r) = skewRowY t o r := by
  ext x
  simp [skewRowY,neg_mul,sub_eq_add_neg,or_comm]

attribute [local irreducible] skewNecessaryMasks

/-- Turn the actual four affine key equalities into membership of the
injectively enumerated labelled mask family, with no positivity assumption. -/
theorem mem_skewNecessaryMasks_of_original_shapes
    {U V : Shore} (a beta : Fin 2) (t : Fin 3) (oR oC r m : K) (hr : r ≠ 0) (hm : m ≠ 0)
    (hc : keys V beta = skewColumnMajor t oC m)
    (hn : keys V (opp beta) = skewColumnMinor t oC m)
    (hz : (keys U a)ᶜ = skewRowOmit oR r)
    (hy : keys U (opp a) = skewRowY t oR r) :
    (U,V) ∈ skewNecessaryMasks := by
  obtain ⟨j,sgn⟩ := canonicalSkewStep_sign_complete r hr
  have zread : (keys U a)ᶜ = skewRowOmit oR (canonicalSkewStep j) := by
    rw [hz]
    rcases sgn with h | h
    · rw [h]
    · rw [h,skewRowOmit_neg]
  have yread : keys U (opp a) = skewRowY t oR (canonicalSkewStep j) := by
    rw [hy]
    rcases sgn with h | h
    · rw [h]
    · rw [h,skewRowY_neg]
  rw [skewNecessaryMasks,mem_image_univ_iff_mem_range,Set.mem_range]
  refine ⟨((t,beta,oC,⟨m,hm⟩),(a,oR,j)),?_⟩
  apply Prod.ext
  · change skewRowShore t (a,oR,j) = U
    apply by_keys
    intro e
    rcases fork e a with rfl | he
    · rw [skewRow_major_read,← zread,compl_compl]
    · rw [he,skewRow_minor_read _ _ _ _ _ (opp_ne a),yread]
  · change skewColumnShore (t,beta,oC,⟨m,hm⟩) = V
    apply by_keys
    intro e
    rcases fork e beta with rfl | he
    · rw [skewColumn_major_read,hc]
    · rw [he,skewColumn_minor_read _ _ _ _ _ (opp_ne beta),hn]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
