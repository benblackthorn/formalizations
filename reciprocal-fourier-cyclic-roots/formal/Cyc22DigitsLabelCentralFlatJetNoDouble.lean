module

public import Cyc22DigitsLabelCentralFlatJetDirection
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

/-- Whole rate applied to a function of the first triple alone. -/
abbrev Whole (N : Keys) (h : Labels → F) := wholeRate N fun x _ => h x
/-- Constant unit weight in the whole-rate sum. -/
abbrev flatWeight : Labels → F := Function.const _ 1
/-- Nonzero first test or simultaneous nonvanishing of the other three. -/
abbrev Stops (A B C D : F) := A ≠ 0 ∨ (B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0)
/-- Stopping criterion applied to the four whole-rate expressions. -/
abbrev Blocked (N : Keys) : Prop :=
  Stops (Whole N flatWeight) (Whole N total) (Whole N sqr) (Whole N cub)

variable {N : Keys} {y t : Labels}

/-- The same free triple is used in both determinants. -/
theorem whole_along (h : Rate) (k : F) (w : Labels → F)
    (e : ∀ x, h x x = k * w x) : wholeRate N h = k * Whole N w := by
  simp only [Whole,wholeRate,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [e]
  ring

theorem shared_shift (y t x : Labels) :
    test 1 y t x x = (mean y - mean t) * total x := by
  change 3 * mean y * mean x - 3 * mean t * mean x = _
  rw [← mean_read x]
  ring

theorem mean_force (h : Tests y t (wholeRate N)) (h₁ : Whole N total ≠ 0) :
    mean y = mean t := by
  have hh := h 1
  rw [whole_along (test 1 y t) _ total (shared_shift y t)] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right h₁)

theorem shared_square (he : mean y = mean t) (x : Labels) :
    test 2 y t x x = (sqr y + sqr t) * sqr x := by
  change 8 * (driftPhase y t x x)^2 + quadratic y t x x = _
  rw [unshift he,quadratic]
  ring

theorem shared_cube (he : mean y = mean t) (x : Labels) :
    test 3 y t x x = (6*(cub y - cub t)) * cub x := by
  change 40 * (driftPhase y t x x)^3 + 15 * driftPhase y t x x * quadratic y t x x +
    6 * cubic y t x x = _
  rw [unshift he,cubic]
  ring

/-- A leading zero alone need not correspond to a singular
matrix. The other three cuts share the original translation. -/
theorem blocked_ne (hy : Clean y) (ht : Clean t)
    (h : Tests y t (wholeRate N)) : ¬ Blocked N := by
  rintro (h₀|⟨h₁,h₂,h₃⟩)
  · exact h₀ (h 0)
  have he := mean_force h h₁
  have hp := h 2
  have hq := h 3
  rw [whole_along (test 2 y t) _ sqr (shared_square he)] at hp
  rw [whole_along (test 3 y t) _ cub (shared_cube he)] at hq
  have hc : cub y = cub t := sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right h₃)).resolve_left (by decide))
  exact opposite hy ht ((mul_eq_zero.mp hp).resolve_right h₂) (by rw [hc])

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
