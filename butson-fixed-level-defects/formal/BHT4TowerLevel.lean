module

public import BHP3LevelActual
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

public section

/- Literal positive-order powers. The two distinguished words differ at
   one coordinate, independent of all admissible rephasings. -/
namespace BHT4Block.Tower

open BHP3Rect BHP3Rect.Level

/-- One seed axis index for each position in the tensor product. -/
abbrev Word (r : ℕ) := Fin r → Gauss.Axis

theorem order (r : ℕ) : Fintype.card (Word r) = 10 ^ r := by
  change Fintype.card (Fin r → Bool × ZMod 5) = 10 ^ r
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,ZMod.card]

/-- Tensor power of the seed evaluated at the specified primitive fifth root. -/
@[expose] noncomputable def matrix (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) :
    Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun x y => ∏ k, seed ζ hζ (x k) (y k)

theorem fifth (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) (x y : Word r) :
    matrix ζ hζ r x y ^ 5 = 1 := by
  change (∏ k, seed ζ hζ (x k) (y k)) ^ 5 = 1
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => (seed_result ζ hζ).1.2.2 (x k) (y k)

theorem exact_level (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) (hr : 0 < r) :
    IsLeast (attainable (matrix ζ hζ r)) 5 := by
  let u : Fin r := ⟨0,hr⟩
  let a : Word r := fun _ => Stack.origin
  let i : Word r := fun k => if k = u then second else a k
  let q : Fin r → ℂ := fun k => if k = u then ζ else 1
  have mark : (∏ k, q k) = ζ := Fintype.prod_ite_eq' u (fun _ => ζ)
  have cell (k : Fin r) :
      seed ζ hζ (i k) (i k) * seed ζ hζ (a k) (a k) =
        q k * (seed ζ hζ (i k) (a k) * seed ζ hζ (a k) (i k)) := by
    by_cases hk : k = u
    · simp only [i, q, ite_eq_left hk]
      exact seed_cross ζ hζ
    · simp only [i, q, ite_eq_right hk, one_mul]
  refine least_five (matrix ζ hζ r) hζ a i a i ?_ (fifth ζ hζ r)
  have h : (∏ k, seed ζ hζ (i k) (i k) * seed ζ hζ (a k) (a k)) =
      ∏ k, q k * (seed ζ hζ (i k) (a k) * seed ζ hζ (a k) (i k)) :=
    Finset.prod_congr rfl (fun k _ => cell k)
  simp only [Finset.prod_mul_distrib,mark] at h
  exact h

end BHT4Block.Tower
