module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Choose.Basic

public section

/- Integer divided differences. This recursive form evaluates the next
   Newton column without division by any residue-field element. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open scoped BigOperators Classical
open Polynomial

/-- Recursive divided differences of a monomial at earlier nodes and a final argument. -/
@[expose] def H (x : ℕ → ℤ[X]) : ℕ → ℕ → ℤ[X] → ℤ[X]
  | 0, 0, _ => 1
  | 0, _+1, _ => 0
  | a+1, 0, t => t * H x a 0 t
  | a+1, i+1, t => t * H x a (i+1) t + H x a i (x i)

theorem first (x : ℕ → ℤ[X]) (a : ℕ) (t : ℤ[X]) : H x a 0 t = t^a := by
  induction a with
  | zero => simp [H]
  | succ a ih => rw [H,ih,pow_succ,mul_comm]

theorem divide (x : ℕ → ℤ[X]) (a i : ℕ) (t : ℤ[X]) :
    (t-x i) * H x a (i+1) t = H x a i t - H x a i (x i) := by
  induction a with
  | zero => cases i <;> simp [H]
  | succ a ih =>
    rw [H]
    calc
      _ = t * ((t-x i) * H x a (i+1) t) + (t-x i) * H x a i (x i) := by ring
      _ = _ := by rw [ih]; cases i <;> simp only [H] <;> ring

theorem at_one {K : Type} [CommRing K] (x : ℕ → ℤ[X])
    (unit : ∀ i, aeval (1 : K) (x i) = 1) (a i : ℕ) :
    aeval (1 : K) (H x a i (x i)) = (a.choose i : K) := by
  induction a generalizing i with
  | zero => cases i <;> simp [H]
  | succ a ih =>
    cases i with
    | zero => rw [H,map_mul,unit,one_mul,ih]; simp
    | succ i =>
      rw [H,map_add,map_mul,unit,one_mul,ih,ih,Nat.choose_succ_succ,
        Nat.cast_add,add_comm]

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
