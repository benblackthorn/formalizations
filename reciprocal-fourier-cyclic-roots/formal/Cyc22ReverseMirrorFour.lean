module

import Cyc22ReversePaleyPeriods
public import Cyc22ReverseMirrorPivot
public import Cyc22ReverseMirrorDifferences
public import Mathlib.Algebra.BigOperators.Fin

/-! Live four-column minor under the cyclic integral lift. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
  renaming twice_live → scale_two

theorem scale_four {k : F} (hk : k ≠ 0) : 14*k^4 ≠ 0 :=
  mul_ne_zero (by decide) (pow_ne_zero _ hk)

/-- Four polynomial columns for the reflected configuration. -/
@[expose] noncomputable def quad (k a b c : F) (i : Fin 4) : F → ℤ[X] :=
  match i.val with
  | 0 => axis k
  | 1 => cross k
  | 2 => fun e => edit k b e - edit k a e
  | _ => fun e => edit k c e - edit k a e

private theorem four_terms (v : Fin 4 → F) :
    (∑ i, v i) = v 0 + (v 1 + (v 2 + v 3)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Finset.univ_unique,Finset.sum_singleton]; rfl

theorem full_four {E : Keys} (he : E.card = 4) {k : F} (hk : k ≠ 0)
    {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Full E (quad k a b c) := by
  intro v hv
  have h := fourth_differences he hab hac hbc (v 0) (2*k*v 1) (14*k^4*v 2) (14*k^4*v 3)
    (by
      intro e hm
      have j := hv e hm
      rw [four_terms] at j
      change atInt (0 : F) (axis k e)*v 0 + (atInt (0 : F) (cross k e)*v 1 +
        (atInt (0 : F) (edit k b e - edit k a e)*v 2 +
         atInt (0 : F) (edit k c e - edit k a e)*v 3)) = 0 at j
      simp only [axis_small,cross_small,map_sub,edit_small] at j
      rw [← j]
      ring)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.1
  · exact (mul_eq_zero.mp h.2.1).resolve_left (scale_two hk)
  · exact (mul_eq_zero.mp h.2.2.1).resolve_left (scale_four hk)
  exact (mul_eq_zero.mp h.2.2.2).resolve_left (scale_four hk)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
