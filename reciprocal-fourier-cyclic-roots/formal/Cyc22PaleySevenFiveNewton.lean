module

public import Cyc22PaleySevenFiveFivePowers

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- The five positions in the original coordinate pulled back by
the centre and the half-difference of the two minority sites. -/
abbrev cross : Keys := {0,1,-1,2,-2}

theorem cross_size : cross.card = 5 := by decide

/-- Quintic Newton polynomial scaled by the factorial of five. -/
abbrev newtonFive (P : ℕ → F) (x : F) :=
  120*x^5 - 120*P 1*x^4 + 60*((P 1)^2-P 2)*x^3 -
    20*((P 1)^3-3*P 1*P 2+2*P 3)*x^2 +
    5*((P 1)^4-6*(P 1)^2*P 2+3*(P 2)^2+8*P 1*P 3-6*P 4)*x -
    ((P 1)^5-10*(P 1)^3*P 2+15*P 1*(P 2)^2+20*(P 1)^2*P 3 -
      20*P 2*P 3-30*P 1*P 4+24*P 5)

set_option maxHeartbeats 1800000 in
theorem newton_root {R : Keys} (hr : R.card = 5) {x : F} (hx : x ∈ R) :
    newtonFive (powers R) x = 0 := by
  obtain ⟨a,b,c,d,hs⟩ := sum_at_first hr hx
  simp only [newtonFive,powers,hs]
  ring

theorem factor_five {P : ℕ → F} (f : Target P) (x : F) :
    newtonFive P x = 120 * (x * (x-1) * (x+1) * (x-2) * (x+2)) := by
  calc
    _ = 120 * (x * (x-1) * (x+1) * (x-2) * (x+2)) +
          11*(60*x^3-45*x) := by
      rw [newtonFive,f.one,f.two,f.three,f.four,f.five]
      ring
    _ = _ := by rw [show (11:F) = 0 by decide,zero_mul,add_zero]

theorem exact_cross {R : Keys} (hr : R.card = 5) (f : Target (powers R)) : R = cross := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [cross_size,hr])
  intro x hx
  have z := newton_root hr hx
  rw [factor_five f] at z
  have t := (mul_eq_zero.mp z).resolve_left (by decide : (120:F) ≠ 0)
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at t
  simp only [cross,Finset.mem_insert,Finset.mem_singleton]
  simpa only [or_assoc] using t

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
