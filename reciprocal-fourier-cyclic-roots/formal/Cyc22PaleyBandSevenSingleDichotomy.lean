module

public import Cyc22PaleyBandSevenSingleCentered

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open SixField

/-- Consequences of the first four moments at a physical five-set.
'centred' is only an implication; at a nonzero sum the degree-three
equation in this normalized form has not been assumed. -/
structure JetCut (r : Five) (A u v w : F) : Prop where
  first : r.sym1 id * u = 0
  second : ((r.sym1 id)^2 - r.sym2 id) * v = 0
  centred : r.sym1 id = 0 → r.sym3 id * (2*w+5*A*u) = 0

theorem dichotomy {r : Five} (hc : r.keys.card = 5) (hz : 0 ∉ r.keys)
    {A u v w : F} (h : JetCut r A u v w)
    (live : u = 0 → v ≠ 0) (block : v = 0 → 2*w+5*A*u ≠ 0) :
    (r.sym1 id = 0 ∧ (r.sym5 id)^2 = 1 ∧
      ∀ x : F, x ∈ r.keys ↔ x^5 = r.sym5 id) ∨
    (u = 0 ∧ r.sym1 id ≠ 0 ∧ r.keysᶜ = fan.image (fun x => r.sym1 id * x)) := by
  by_cases h₁ : r.sym1 id = 0
  · left
    refine ⟨h₁,central hc hz h₁ ?_⟩
    rcases mul_eq_zero.mp h.second with hl|hr
    · left
      rw [h₁,zero_pow (by decide : 2 ≠ 0),zero_sub] at hl
      exact neg_eq_zero.mp hl
    · right
      exact (mul_eq_zero.mp (h.centred h₁)).resolve_right (block hr)
  · have hu := (mul_eq_zero.mp h.first).resolve_left h₁
    have hv := (mul_eq_zero.mp h.second).resolve_right (live hu)
    exact .inr ⟨hu,h₁,scaled hc hz h₁ (sub_eq_zero.mp hv).symm⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
