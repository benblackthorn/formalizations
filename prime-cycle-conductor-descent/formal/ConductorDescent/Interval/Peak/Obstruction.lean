module

public import ConductorDescent.Interval.Peak.Weight
import ConductorDescent.Interval.Peak.Cancel

/-!
# No abelian group of order at least forty-three supports the four blocks
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [CommGroup G] [Fintype G]

namespace Full

open Matrix
open scoped Matrix ComplexOrder

namespace Harmonic

variable {k : Bool → Bool → G → ℝ}

theorem impossible (h : Setup k) (lo : 43 ≤ Fintype.card G) (odd : Odd (Fintype.card G)) :
    False := by
  let f (t : Additive G) := k true false (Additive.toMul t)
  have s (t : Additive G) : f t ^ 2 = 1 := h.sign true false (by decide) _
  refine Dual.impossible (n := (Fintype.card G:ℝ)) (by exact_mod_cast lo)
    (view k true false) (Dual.energy s) (mass h) ?_ ?_ ?_
    (fun _ e => Dual.vanish s e) (fun _ e => pairs h e)
  · have e : ∑ t, f t = 1 := (Equiv.sum_comp Additive.toMul (k true false)).trans (h.rows _ _)
    change _ * ‖Dual.coeff f 0‖ = _
    rw [Dual.zero,e,Complex.ofReal_one,norm_div,norm_one,Complex.norm_natCast,
      Fintype.card_additive,mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  · intro χ
    rw [view,Dual.opp,norm_star,view]
  intro χ ne
  exact Dual.no_two (by rwa [Fintype.card_additive]) ne

end Harmonic

end Full

end ConductorDescent.Interval.Peak
