module

public import Cyc22DigitsLabelCentralFlatJetDuoComplete
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem weighted_sum (N : Keys) (f : CoeffRow) :
    (∑ a, ink N a*f a) = (∑ a, f a)-2*∑ a ∈ N, f a := by
  have he (i : F) : ink N i*f i = f i-2*(if i ∈ N then f i else 0) := by
    by_cases hi : i ∈ N <;> simp only [ink,hi,ite_true,ite_false] <;> ring
  have hs : Finset.univ.filter (fun i => i ∈ N) = N := by ext i; simp
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,hs]

/-- Nested line test applied to a single point mass. -/
abbrev atom (X : DuoPlate) (x a : F) : ℤ :=
  productTest (spot x) X.y X.t X.u X.v X.h X.k a

/-- Signed double-marking coefficient at a given residue. -/
abbrev column (X : DuoPlate) (x : F) :=
  signedDuo X.N X.y X.t X.u X.v X.h X.k x

theorem tested (X : DuoPlate) (x : F) :
    X.column x = ∑ a, ink X.N a*X.atom x a := by
  rw [column,← read_all (signedDuo X.N X.y X.t X.u X.v X.h X.k) x]
  simp only [signedDuo,map_sum,multiple_at,Int.cast_id,pair_line,atom]

/-- Genuine coefficient equality in ℤ, with the original signs.
No specialized residue field or norm bound is needed. -/
theorem remaining (ha : Disjoint (Sites X.y) (Sites X.t)) (x : F) :
    X.column x = -2*∑ a ∈ X.N, X.atom x a := by
  rw [tested,weighted_sum X.N (X.atom x)]
  have hz : (∑ a, X.atom x a) = 0 := complete_total (spot x) ha X.u X.v X.h X.k
  rw [hz,zero_sub,neg_mul]

theorem silent_iff_remaining (ha : Disjoint (Sites X.y) (Sites X.t)) :
    X.Silent ↔ ∀ x, (∑ a ∈ X.N, X.atom x a) = 0 := by
  constructor
  · intro he x
    have hs : X.column x = 0 := congrFun he x
    rw [remaining ha] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by decide)
  intro hs
  funext x
  change X.column x = 0
  rw [remaining ha,hs,mul_zero]

theorem basis_apart (w : Fin 3) :
    Disjoint (Sites (basisPlate w).y) (Sites (basisPlate w).t) := by
  fin_cases w <;> decide

theorem basis_negative (w : Fin 3) : (basisPlate w).N = poles := by
  fin_cases w <;> rfl

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
