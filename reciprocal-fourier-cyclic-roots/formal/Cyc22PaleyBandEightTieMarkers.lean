module

public import Cyc22PaleyBandEightTieLaw
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

theorem marker_monic (S : Keys) : (marker S).Monic := by
  induction S using Finset.induction_on with
  | empty => simp [marker]
  | @insert t S ht ih =>
    rw [marker,Finset.prod_insert ht]
    exact (monic_X_sub_C t).mul ih

theorem marker_field : marker Finset.univ = fieldPoly := by
  obtain ⟨u,_,hu⟩ := field_scalar
  have he := congrArg leadingCoeff hu
  have ha : fieldPoly.leadingCoeff = 1 := by
    change fieldPoly.coeff fieldPoly.natDegree = 1
    rw [field_degree,fieldPoly]
    simp [coeff_X_pow,coeff_X]
  have hm : (marker Finset.univ).leadingCoeff = 1 := marker_monic _
  rw [ha,leadingCoeff_mul,leadingCoeff_C,hm,mul_one] at he
  rw [hu,← he,map_one,one_mul]

variable {h : Three} {n c : Panel}

theorem joint_marker (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) :
    fieldPoly = marker h.sites * marker n.points * marker c.points := by
  rw [← marker_field,hc,marker,marker,marker,marker,← Finset.prod_union hd,
    Finset.prod_mul_prod_compl]

/-- Monic quartic with negated cubic parameter. -/
@[expose] def poly4 (s a e f : F) : F[X] := X^4-C s*X^3+C a*X^2+C e*X+C f

theorem marker_four (n : Panel) :
    marker n.points = poly4 n.total (qa n) (qb n) (qc n) := by
  have he : n.points = ({n.a,n.b,n.c,n.d} : Keys) := by
    ext x
    simp only [n.mem,Finset.mem_insert,Finset.mem_singleton]
  rw [he,marker,
    Finset.prod_insert (by simp [n.ab,n.ac,n.ad] : n.a ∉ ({n.b,n.c,n.d} : Keys)),
    Finset.prod_insert (by simp [n.bc,n.bd] : n.b ∉ ({n.c,n.d} : Keys)),
    Finset.prod_insert (by simp [n.cd] : n.c ∉ ({n.d} : Keys)),
    Finset.prod_singleton]
  simp only [poly4,Panel.total,qa,qb,qc,map_add,map_mul,map_neg]
  ring

theorem four_root (n : Panel) (t : F) :
    t ∈ n.points ↔ t^4-n.total*t^3+qa n*t^2+qb n*t+qc n = 0 := by
  rw [← marker_at,marker_four]
  simp only [poly4,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
