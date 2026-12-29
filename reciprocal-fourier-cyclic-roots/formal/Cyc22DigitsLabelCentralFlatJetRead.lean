module

public import Cyc22DigitsLabelCentralFlatJetPhase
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

/-- Field-valued rate on pairs of triples. -/
abbrev Rate := Labels → Labels → F

/-- Signed sum over all ordered triples with the prescribed rate. -/
abbrev wholeRate (N : Keys) (h : Rate) : F :=
  ∑ a, ∑ b, ∑ c, fieldInk N a * fieldInk N b * fieldInk N c *
    (vdm ![a,b,c] * vdm ![a,b,c] * h ![a,b,c] ![a,b,c])

/-- Signed sum over ordered pairs with the two fixed border sites. -/
abbrev borderRate (N : Keys) (u v : F) (h : Rate) : F :=
  ∑ a, ∑ b, fieldInk N a * fieldInk N b *
    (vdm ![u,a,b] * vdm ![v,a,b] * h ![u,a,b] ![v,a,b])

/-- Vanishing of the functional on the four indexed tests. -/
abbrev Tests (y t : Labels) (L : Rate → F) : Prop :=
  ∀ i : Fin 4, L (test i y t) = 0

variable {N : Keys} {y t : Labels} {u v : F}

theorem whole_tests (hy : Clean y) (ht : Clean t) (h : signedWhole N y t = 0) :
    Tests y t (wholeRate N) := by
  intro i
  apply mul_left_cancel₀ (factor_ne hy ht i)
  rw [mul_zero]
  refine Eq.trans ?_ (whole_read h (i.val+6))
  simp only [wholeRate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : sample (shared y t a b c) (i.val+6) =
      testScale i * factor y t *
        (vdm ![a,b,c] * vdm ![a,b,c] * test i y t ![a,b,c] ![a,b,c]) :=
    phase_read i y t ![a,b,c] ![a,b,c]
  rw [he]
  exact mul_left_comm _ _ _

theorem border_tests (hy : Clean y) (ht : Clean t) (h : signedBorder N y t u v = 0) :
    Tests y t (borderRate N u v) := by
  intro i
  apply mul_left_cancel₀ (factor_ne hy ht i)
  rw [mul_zero]
  refine Eq.trans ?_ (border_read h (i.val+6))
  simp only [borderRate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : sample (crossed y t u v a b) (i.val+6) =
      testScale i * factor y t *
        (vdm ![u,a,b] * vdm ![v,a,b] * test i y t ![u,a,b] ![v,a,b]) :=
    phase_read i y t ![u,a,b] ![v,a,b]
  rw [he]
  exact mul_left_comm _ _ _

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
