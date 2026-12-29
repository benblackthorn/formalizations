module

public import Cyc22DigitsLabelCentralFlatJetLagBlock
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The two excluded frequencies are fixed to 0 and 1.
Only moments of the negative singleton keys remain. -/
abbrev μ (N : Keys) (i : ℕ) := powerKey N (i+2) - powerKey N (i+1)
/-- Two-by-two minor of moments with consecutive shifts. -/
abbrev minor2 (N : Keys) (i j : ℕ) :=
  μ N i * μ N (j+1) - μ N (i+1) * μ N j

/-- Signed weight vanishing at zero and one. -/
abbrev paint (N : Keys) (x : F) := fieldInk N x * x * (x-1)
/-- Signed weight multiplied by the specified monomial. -/
abbrev signedMono (N : Keys) (i : ℕ) (x : F) := paint N x * x^i
/-- Pair gap times the alternating product of two powers. -/
abbrev minorSlot (i j : ℕ) (a b : F) := (b-a)*(a^i*b^j - a^j*b^i)

/-- Double sum with signed weights on both edge endpoints. -/
abbrev edgeMoment (N : Keys) (f : F → F → F) :=
  ∑ a, ∑ b, paint N a * paint N b * f a b

theorem paint_read (N : Keys) {i : ℕ} (hi : i ≤ 5) :
    (∑ x, signedMono N i x) = -2*μ N i := by
  have he (x : F) :
      signedMono N i x = fieldInk N x * x^(i+2) - fieldInk N x * x^(i+1) := by
    rw [signedMono,paint,pow_add,pow_add x i 1]
    ring
  simp only [he,Finset.sum_sub_distrib]
  rw [signed_key N (r := i+2) (by omega),signed_key N (r := i+1) (by omega),μ,mul_sub]

theorem pair_read (N : Keys) {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) :
    (∑ a, ∑ b, signedMono N i a * signedMono N j b) =
      4*μ N i*μ N j := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,paint_read N hi,paint_read N hj]
  ring

/-- The ordered weight gives 8: each signed moment supplies
a factor −2 and the two orders of the pair agree. -/
theorem minor2_read (N : Keys) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    edgeMoment N (minorSlot i j) = 8*minor2 N i j := by
  have he (a b : F) :
      paint N a * paint N b * minorSlot i j a b =
        signedMono N i a * signedMono N (j+1) b -
        signedMono N (i+1) a * signedMono N j b -
        signedMono N j a * signedMono N (i+1) b +
        signedMono N (j+1) a * signedMono N i b := by
    simp only [minorSlot,signedMono,pow_succ]
    ring
  have ha : i+1 ≤ 5 := by omega
  have hb : j+1 ≤ 5 := by omega
  have hi' : i ≤ 5 := by omega
  have hj' : j ≤ 5 := by omega
  simp only [edgeMoment,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    pair_read N hi' hb,pair_read N ha hj',pair_read N hj' ha,pair_read N hb hi',minor2]
  ring

theorem border_weight (N : Keys) (f : Rate) :
    borderRate N 0 1 f =
      edgeMoment N (fun a b => (b-a)^2 * f ![0,a,b] ![1,a,b]) := by
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp [vdm,paint]
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
