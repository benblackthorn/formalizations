module

public import Cyc22BandEightOneRepeatPhysicalSufficiency

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Polynomial
open AdjFold.Twelve (opp)
open ZeroRepeat (inverseEvaluationRoot)

/-- Exact determinant-to-positivity receiver on original ordered masks.
The fibres and vectors are linked to the same `keys` on both shores.
Both original repeated row keys are allowed. The two Fits inequalities
are 6+1≤8 and 2+5≤8, independent of exact determinant computation. -/
theorem oneRepeat_nested_positive_both_of_original_integral_zero
    (q : C22ProjectiveRoot) {U V : Shore} (α β : Fin 2) (h l r : K) (lr : l≠r)
    (cardU : U.card=8) (cardV : V.card=8)
    (majorU : majority U=6) (majorV : majority V=5)
    (doubleU : doubles U=2) (doubleV : doubles V=1)
    (short : keys U (opp α)={l,r}) (shared : keys V β ∩ keys V (opp β)={h})
    (z : Fin 5 ≃ ↥((keys U α)ᶜ))
    (a : Fin 4 ≃ ↥(ZeroRepeat.omittedCols (keys V β) (keys V (opp β))))
    (d : aeval (inverseEvaluationRoot q)
      (integralBordered (keys V (opp β)) h l r z a).det=0) :
    (U,V) ∈ positiveSites q 8 8 ∧ (V,U) ∈ positiveSites q 8 8 := by
  have f : Fits (U,V) := by
    change majority U+doubles V ≤ V.card ∧ doubles U+majority V ≤ V.card
    rw [majorU,majorV,doubleU,doubleV,cardV]
    decide
  have ft : Fits (V,U) := by
    change majority V+doubles U ≤ U.card ∧ doubles V+majority U ≤ U.card
    rw [majorU,majorV,doubleU,doubleV,cardU]
    decide
  obtain ⟨g,live,eq⟩ := bordered_kernel_of_integral_eval_zero q h l r lr z a d
  obtain ⟨A,B,ha,hb,sc,sn,nz⟩ := original_signed_line_of_bordered_kernel q
    (keys U α) (keys V β) (keys V (opp β)) h l r lr shared g live eq
  rw [← short] at hb
  exact oneRepeat_positive_in_both_orders q cardU cardV f ft
    (original_rank_drop_of_one_repeat_signed_line q α β A B ha hb sc sn nz)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
