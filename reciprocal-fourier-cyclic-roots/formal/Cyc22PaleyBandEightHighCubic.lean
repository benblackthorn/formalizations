module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightHighFactors
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

/-- Two opposite sites determined by a single residue. -/
@[expose] def dyad (d : F) : Keys := {d,-d}

theorem dyad_card {d : F} (hd : d ≠ 0) : (dyad d).card = 2 := by
  simp [dyad,apart_neg hd]

/-- Monic cubic with alternating coefficient signs. -/
@[expose] def cubic (A B C x : F) := x^3 - A*x^2 + B*x - C

/-- Exact description of the field roots of a cubic by a set. -/
abbrev Roots (H : Keys) (A B C : F) : Prop :=
  ∀ x : F, cubic A B C x = 0 ↔ x ∈ H

theorem cubic_exists {H : Keys} (h : H.card = 3) :
    ∃ A B C, Roots H A B C := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp h
  refine ⟨a+b+c,a*b+a*c+b*c,a*b*c,?_⟩
  intro x
  rw [show cubic (a+b+c) (a*b+a*c+b*c) (a*b*c) x =
    (x-a)*(x-b)*(x-c) by unfold cubic; ring]
  simp only [mul_eq_zero,sub_eq_zero,Finset.mem_insert,Finset.mem_singleton,or_assoc]

variable {H : Keys} {A B C : F}

theorem identity (hc : Roots H A B C) (N : Keys) (b : F[X]) (v : ↥H → F[X])
    (n j : ℕ) :
    mixAt N b v (n+3) j - A*mixAt N b v (n+2) j +
      B*mixAt N b v (n+1) j - C*mixAt N b v n j =
      b.coeff j * (∑ t ∈ N, t^n*cubic A B C t) := by
  have h₁ : (∑ t ∈ N, t^(n+3)*b.coeff j) - A*(∑ t ∈ N, t^(n+2)*b.coeff j) +
      B*(∑ t ∈ N, t^(n+1)*b.coeff j) - C*(∑ t ∈ N, t^n*b.coeff j) =
      b.coeff j * (∑ t ∈ N, t^n*cubic A B C t) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [cubic,pow_add]
    ring
  have h₂ : (∑ t : ↥H, t.val^(n+3)*(v t).coeff j) -
      A*(∑ t : ↥H, t.val^(n+2)*(v t).coeff j) +
      B*(∑ t : ↥H, t.val^(n+1)*(v t).coeff j) -
      C*(∑ t : ↥H, t.val^n*(v t).coeff j) = 0 := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc
      _ = t.val^n*cubic A B C t.val*(v t).coeff j := by
        simp only [cubic,pow_add]
        ring
      _ = 0 := by rw [(hc _).mpr t.property,mul_zero,zero_mul]
  unfold mixAt
  linear_combination h₁ + h₂

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
