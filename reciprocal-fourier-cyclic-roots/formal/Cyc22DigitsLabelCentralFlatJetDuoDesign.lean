module

public import Cyc22DigitsLabelCentralFlatJetDuoHinge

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- If r is the hole sum, the double sum is B r.
The other two unknowns are affine functions of r². -/
structure Model where
  /-- Multiplier taking the gap sum to the upper mark sum. -/
  B : F
  /-- Constant term of the left model coefficient. -/
  A₀ : F
  /-- Multiplier of the squared parameter in the left model coefficient. -/
  A₁ : F
  /-- Constant term of the right model coefficient. -/
  D₀ : F
  /-- Multiplier of the squared parameter in the right model coefficient. -/
  D₁ : F

/-- Left model coefficient as an affine function of the squared parameter. -/
abbrev Model.left (g : Model) (r : F) := g.A₀+g.A₁*r^2
/-- Right model coefficient as an affine function of the squared parameter. -/
abbrev Model.right (g : Model) (r : F) := g.D₀+g.D₁*r^2

/-- Nondegeneracy and coefficient relations for the moment model. -/
abbrev Design (Q Z U V : F) (g : Model) :=
  Q ≠ 0 ∧ Q*V-U*Z ≠ 0 ∧ Q*g.B+Z = 0 ∧
  U*(2*g.A₀-3) = V*(2*g.D₀-3) ∧ U*(2*g.A₁-4*g.B^2) = V*(2*g.D₁-4) ∧
  Q*(-2*g.A₀-1) = Z*(-2*g.D₀-1) ∧ Q*(-3*g.B^2-2*g.A₁) = Z*(-3-2*g.D₁)

/-- Five field parameters assigned to each row model. -/
@[expose] def design (z : Fin 4) : Model :=
  match z.val with
  | 0 => ⟨5,6,0,7,2⟩
  | 1 => ⟨3,10,9,7,2⟩
  | 2 => ⟨8,1,0,0,3⟩
  | _ => ⟨10,7,2,7,2⟩

theorem design_spec (z : Fin 4) :
    Design (sqr (firstRow z)) (sqr (lastRow z)) (cub (firstRow z)) (cub (lastRow z))
      (design z) := by
  fin_cases z <;> decide

variable {Q Z' U V s r a d : F} {g : Model}

theorem Design.second (hg : Design Q Z' U V g) (r : F) :
    Q*(g.B*r)+Z'*r = 0 := by rw [← mul_assoc,← add_mul,hg.2.2.1,zero_mul]

theorem Design.third (hg : Design Q Z' U V g) (r : F) :
    U*bend (g.B*r) (g.left r) = V*bend r (g.right r) := by
  obtain ⟨_,_,_,h₀,h₁,_,_⟩ := hg
  calc
    _ = U*(2*g.A₀-3)+U*(2*g.A₁-4*g.B^2)*r^2 := by unfold bend Model.left; ring
    _ = _ := by rw [h₀,h₁]; unfold bend Model.right; ring

theorem Design.fourth (hg : Design Q Z' U V g) (r : F) :
    Q*mid (g.B*r) (g.left r) = Z'*mid r (g.right r) := by
  obtain ⟨_,_,_,_,_,h₀,h₁⟩ := hg
  calc
    _ = Q*(-2*g.A₀-1)+Q*(-3*g.B^2-2*g.A₁)*r^2 := by unfold mid Model.left; ring
    _ = _ := by rw [h₀,h₁]; unfold mid Model.right; ring

/-- Subtract the second, third and fourth jets in that
order. The determinant gate is checked once per chart;
there is no loop over candidate pair products. -/
theorem design_only (hg : Design Q Z' U V g) (hp : PoleData Q Z' U V s r a d) :
    s = g.B*r ∧ a = g.left r ∧ d = g.right r := by
  have hs : s = g.B*r :=
    mul_left_cancel₀ hg.1 (add_right_cancel (hp.second.trans (hg.second r).symm))
  subst s
  have h₃ : U*bend (g.B*r) a-V*bend r d = 0 := sub_eq_zero.mpr hp.third
  have h₄ : Q*mid (g.B*r) a-Z'*mid r d = 0 := sub_eq_zero.mpr hp.fourth
  let x := g.left r
  let z := g.right r
  have k₃ : U*bend (g.B*r) x-V*bend r z = 0 := sub_eq_zero.mpr (hg.third r)
  have k₄ : Q*mid (g.B*r) x-Z'*mid r z = 0 := sub_eq_zero.mpr (hg.fourth r)
  have hU : U*(a-x)-V*(d-z) = 0 := by
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    calc
      _ = U*bend (g.B*r) a-V*bend r d-(U*bend (g.B*r) x-V*bend r z) := by
        unfold bend; ring
      _ = _ := by rw [h₃,k₃,sub_self,mul_zero]
  have hQ : Q*(a-x)-Z'*(d-z) = 0 := by
    apply mul_left_cancel₀ (by decide : (-2 : F) ≠ 0)
    calc
      _ = Q*mid (g.B*r) a-Z'*mid r d-(Q*mid (g.B*r) x-Z'*mid r z) := by
        unfold mid; ring
      _ = _ := by rw [h₄,k₄,sub_self,mul_zero]
  refine ⟨rfl,?_,?_⟩
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ hg.2.1
    calc
      _ = V*(Q*(a-x)-Z'*(d-z))-Z'*(U*(a-x)-V*(d-z)) := by dsimp [x,z]; ring
      _ = _ := by rw [hQ,hU]; ring
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hg.2.1
  calc
    _ = U*(Q*(a-x)-Z'*(d-z))-Q*(U*(a-x)-V*(d-z)) := by dsimp [x,z]; ring
    _ = _ := by rw [hQ,hU]; ring

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
