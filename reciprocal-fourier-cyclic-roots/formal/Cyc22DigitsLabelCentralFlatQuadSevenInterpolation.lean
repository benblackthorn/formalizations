module

public import Cyc22DigitsLabelCentralFlatQuadSevenCosts

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

variable {Y T D J : Keys} {q : C22ProjectiveRoot}

/-- Interpolation at 0,1,−1. The other possible extra key is
a fixed translation of the two raw moment arguments. -/
theorem ticket_interpolation (Y T D J : Keys) (i : Fin 3) (s u x : F) :
    let g := fun z : F => ticket Y T D J i (z+s) (z^2+u)
    2*g x = 2*g 0 + (g 1-g (-1))*x + (g 1+g (-1)-2*g 0)*x^2 := by
  dsimp only
  fin_cases i <;> simp [ticket,tests,curve,line] <;> ring_nf
  exact Or.inl trivial

theorem translate_project (Y T : Keys) (i : Fin 3) (s u : F) (k : ℕ)
    (h : (Low.fixed D J).card + k + 2 < 10) :
    Costs D J (fun x => x^k * ticket Y T D J i (x+s) (x^2+u)) := by
  let g := fun z : F => ticket Y T D J i (z+s) (z^2+u)
  have h₀ := Costs.monomial (D:=D) (J:=J) k (by omega)
  have h₁ := Costs.monomial (D:=D) (J:=J) (k+1) (by omega)
  have h₂ := Costs.monomial (D:=D) (J:=J) (k+2) (by omega)
  refine h₀.triple h₁ h₂ 2 (2*g 0) (g 1-g (-1)) (g 1+g (-1)-2*g 0) (by decide) ?_
  intro x
  change 2*(x^k*g x) = _
  have hI : 2*g x = 2*g 0 + (g 1-g (-1))*x + (g 1+g (-1)-2*g 0)*x^2 :=
    ticket_interpolation Y T D J i s u x
  rw [pow_add,pow_add,pow_one]
  linear_combination x^k * hI

theorem single_project (f : Frame Y T D J) (w : Singular q Y T D J)
    (h : (J \ D).card = 3) (i : Fin 3) :
    (∑ x ∈ Low.nodes D J, Low.roots (Low.fixed D J) x *
      ticket Y T D J i x (x^2)) = 0 := by
  have hl := (frame_sizes f).2.1
  have hc : Costs D J (fun x => ticket Y T D J i x (x^2)) := by
    simpa only [pow_zero,one_mul,add_zero] using
      translate_project (D:=D) (J:=J) Y T i 0 0 0 (by omega)
  unfold Costs at hc
  rw [single_signed f w h i] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left (by decide)

/-- Squared pair gap times the test at the two power sums. -/
abbrev pairCost (Y T D J : Keys) (i : Fin 3) (x v : F) :=
  (x-v)^2 * ticket Y T D J i (x+v) (x^2+v^2)

theorem pairCost_flip (Y T D J : Keys) (i : Fin 3) (x v : F) :
    pairCost Y T D J i x v = pairCost Y T D J i v x := by
  rw [pairCost,pairCost,add_comm x v,add_comm (x^2) (v^2),
    show (x-v)^2=(v-x)^2 by ring]

theorem pair_cost (f : Frame Y T D J) (h : (J \ D).card = 2) (i : Fin 3) (v : F) :
    Costs D J (fun x => pairCost Y T D J i x v) := by
  have hl := (frame_sizes f).2.1
  exact Costs.square (translate_project (D:=D) (J:=J) Y T i v (v^2) 0 (by omega))
    (translate_project Y T i v (v^2) 1 (by omega))
    (translate_project Y T i v (v^2) 2 (by omega)) v

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
