module

import Cyc22PaleyBandSixUpperCut
import Cyc22ReversePaleyPeriods
public import Cyc22ReverseMirrorFour

/-! Three actual uncovered frequencies and one minority column. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSix.Upper
  renaming quadratic_cut → test_three
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
  renaming twice_live → scale_two

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

/-- Leading quadratic expression in the three residue parameters. -/
@[expose] def headTerm (s u t : F) : F := s^2-u-4*s*t+6*t^2

theorem on_cubic {x s u r : F} (hx : x^3 = s*x^2-u*x+r) (t : F) :
    (t-x)^4 = t^4+(s-4*t)*r + (-4*t^3+4*t*u-s*u+r)*x + headTerm s u t*x^2 := by
  unfold headTerm
  linear_combination (x+s-4*t) * hx

theorem three_pivot {E : Keys} {s u r t : F} (he : E.card = 3)
    (hv : ∀ x ∈ E, x^3 = s*x^2-u*x+r) (ht : headTerm s u t ≠ 0)
    (A B G : F) (h : ∀ x ∈ E, A+B*x+G*(t-x)^4 = 0) :
    A = 0 ∧ B = 0 ∧ G = 0 := by
  have j := test_three he (A+G*(t^4+(s-4*t)*r))
    (B+G*(-4*t^3+4*t*u-s*u+r)) (G*headTerm s u t) (by
      intro x hx
      have hh := h x hx
      rw [on_cubic (hv x hx)] at hh
      rw [← hh]
      ring)
  have hg := (mul_eq_zero.mp j.2.2).resolve_right ht
  exact ⟨by simpa [hg] using j.1,by simpa [hg] using j.2.1,hg⟩

/-- Three polynomial columns for the reflected rank test. -/
@[expose] noncomputable def triad (k t : F) (i : Fin 3) : F → ℤ[X] :=
  match i.val with
  | 0 => axis k
  | 1 => cross k
  | _ => edit k t

private theorem three_terms (v : Fin 3 → F) :
    (∑ i, v i) = v 0 + (v 1 + v 2) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Finset.univ_unique,Finset.sum_singleton]; rfl

theorem full_three {E : Keys} (he : E.card = 3) {k s u r t : F} (hk : k ≠ 0)
    (hv : ∀ x ∈ E, x^3 = s*x^2-u*x+r) (ht : headTerm s u t ≠ 0) :
    Full E (triad k t) := by
  intro v hz
  have h := three_pivot he hv ht (v 0) (2*k*v 1) (14*k^4*v 2) (by
    intro x hx
    have j := hz x hx
    rw [three_terms] at j
    change atInt (0 : F) (axis k x)*v 0 + (atInt (0 : F) (cross k x)*v 1 +
      atInt (0 : F) (edit k t x)*v 2) = 0 at j
    rw [axis_small,cross_small,edit_small] at j
    rw [← j]
    ring)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact h.1
  · exact (mul_eq_zero.mp h.2.1).resolve_left (scale_two hk)
  exact (mul_eq_zero.mp h.2.2).resolve_left (scale_four hk)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
