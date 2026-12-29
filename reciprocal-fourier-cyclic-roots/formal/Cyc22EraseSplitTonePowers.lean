module

public import Cyc22EraseSplitToneMinor

public section

/- Literal integral binomial coefficients with no factorial
   divisions in the residue field. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

theorem monomial (P : Finset F) (c : F) (i j : ℕ) :
    (∑ x ∈ P, ∑ y ∈ P, c*x^i*y^j) = c*mass P i*mass P j := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,mass]

theorem mass4 (P : Finset F) (r s : F) :
    prodMass P 4 r s =
      (1*r^0*s^4)*mass P 0*mass P 4 +
      (4*r^1*s^3)*mass P 1*mass P 3 +
      (6*r^2*s^2)*mass P 2*mass P 2 +
      (4*r^3*s^1)*mass P 3*mass P 1 +
      (1*r^4*s^0)*mass P 4*mass P 0 := by
  have step (x y : F) : (r*x+s*y)^4 =
      (1*r^0*s^4)*x^0*y^4 +
      (4*r^1*s^3)*x^1*y^3 +
      (6*r^2*s^2)*x^2*y^2 +
      (4*r^3*s^1)*x^3*y^1 +
      (1*r^4*s^0)*x^4*y^0 := by ring
  unfold prodMass
  simp only [step,Finset.sum_add_distrib,monomial]

theorem mass5 (P : Finset F) (r s : F) :
    prodMass P 5 r s =
      (1*r^0*s^5)*mass P 0*mass P 5 +
      (5*r^1*s^4)*mass P 1*mass P 4 +
      (10*r^2*s^3)*mass P 2*mass P 3 +
      (10*r^3*s^2)*mass P 3*mass P 2 +
      (5*r^4*s^1)*mass P 4*mass P 1 +
      (1*r^5*s^0)*mass P 5*mass P 0 := by
  have step (x y : F) : (r*x+s*y)^5 =
      (1*r^0*s^5)*x^0*y^5 +
      (5*r^1*s^4)*x^1*y^4 +
      (10*r^2*s^3)*x^2*y^3 +
      (10*r^3*s^2)*x^3*y^2 +
      (5*r^4*s^1)*x^4*y^1 +
      (1*r^5*s^0)*x^5*y^0 := by ring
  unfold prodMass
  simp only [step,Finset.sum_add_distrib,monomial]

theorem mass6 (P : Finset F) (r s : F) :
    prodMass P 6 r s =
      (1*r^0*s^6)*mass P 0*mass P 6 +
      (6*r^1*s^5)*mass P 1*mass P 5 +
      (15*r^2*s^4)*mass P 2*mass P 4 +
      (20*r^3*s^3)*mass P 3*mass P 3 +
      (15*r^4*s^2)*mass P 4*mass P 2 +
      (6*r^5*s^1)*mass P 5*mass P 1 +
      (1*r^6*s^0)*mass P 6*mass P 0 := by
  have step (x y : F) : (r*x+s*y)^6 =
      (1*r^0*s^6)*x^0*y^6 +
      (6*r^1*s^5)*x^1*y^5 +
      (15*r^2*s^4)*x^2*y^4 +
      (20*r^3*s^3)*x^3*y^3 +
      (15*r^4*s^2)*x^4*y^2 +
      (6*r^5*s^1)*x^5*y^1 +
      (1*r^6*s^0)*x^6*y^0 := by ring
  unfold prodMass
  simp only [step,Finset.sum_add_distrib,monomial]

theorem mass8 (P : Finset F) (r s : F) :
    prodMass P 8 r s =
      (1*r^0*s^8)*mass P 0*mass P 8 +
      (8*r^1*s^7)*mass P 1*mass P 7 +
      (28*r^2*s^6)*mass P 2*mass P 6 +
      (56*r^3*s^5)*mass P 3*mass P 5 +
      (70*r^4*s^4)*mass P 4*mass P 4 +
      (56*r^5*s^3)*mass P 5*mass P 3 +
      (28*r^6*s^2)*mass P 6*mass P 2 +
      (8*r^7*s^1)*mass P 7*mass P 1 +
      (1*r^8*s^0)*mass P 8*mass P 0 := by
  have step (x y : F) : (r*x+s*y)^8 =
      (1*r^0*s^8)*x^0*y^8 +
      (8*r^1*s^7)*x^1*y^7 +
      (28*r^2*s^6)*x^2*y^6 +
      (56*r^3*s^5)*x^3*y^5 +
      (70*r^4*s^4)*x^4*y^4 +
      (56*r^5*s^3)*x^5*y^3 +
      (28*r^6*s^2)*x^6*y^2 +
      (8*r^7*s^1)*x^7*y^1 +
      (1*r^8*s^0)*x^8*y^0 := by ring
  unfold prodMass
  simp only [step,Finset.sum_add_distrib,monomial]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
