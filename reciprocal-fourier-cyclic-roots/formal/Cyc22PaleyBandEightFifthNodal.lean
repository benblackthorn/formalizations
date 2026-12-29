module

public import Cyc22PaleyBandEightFifthPuncture
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial

/-- This product is attached to the actual subset, never to an ordered
five-site record. -/
@[expose] def marker (S : Keys) : F[X] := ∏ x ∈ S, (X - C x)

theorem marker_at (S : Keys) (t : F) : (marker S).eval t = 0 ↔ t ∈ S := by
  change evalRingHom t (marker S) = 0 ↔ _
  rw [marker,map_prod]
  simp [Finset.prod_eq_zero_iff,sub_eq_zero]

theorem marker_live (S : Keys) : marker S ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun x _ => X_sub_C_ne_zero x

theorem marker_card (S : Keys) : (marker S).natDegree = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [marker]
  | @insert t S ht ih =>
    rw [marker,Finset.prod_insert ht]
    change ((X - C t) * marker S).natDegree = _
    rw [natDegree_mul (X_sub_C_ne_zero _) (marker_live _),natDegree_X_sub_C,ih,
      Finset.card_insert_of_notMem ht,Nat.add_comm]

theorem marker_divides {S : Keys} {D : F[X]} (h : ∀ t ∈ S, D.eval t = 0) :
    marker S ∣ D := by
  induction S using Finset.induction_on generalizing D with
  | empty => simp [marker]
  | @insert x S hx ih =>
    have hd : (X - C x) ∣ D :=
      dvd_iff_isRoot.mpr (h x (Finset.mem_insert_self _ _))
    obtain ⟨Q,rfl⟩ := hd
    rw [marker,Finset.prod_insert hx]
    apply mul_dvd_mul_left
    apply ih
    intro t ht
    have he := h t (Finset.mem_insert_of_mem ht)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left
      (sub_ne_zero.mpr fun e => hx (e ▸ ht))

/-- Polynomial vanishing on all residues modulo eleven. -/
@[expose] def fieldPoly : F[X] := X^11-X

theorem field_degree : fieldPoly.natDegree = 11 := by
  have hl : (X:F[X]).natDegree < (X^11:F[X]).natDegree := by
    rw [natDegree_X,natDegree_X_pow]
    decide
  rw [fieldPoly,natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_X_pow]

theorem field_live : fieldPoly ≠ 0 := by
  intro h
  have he := field_degree
  rw [h,natDegree_zero] at he
  omega

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
