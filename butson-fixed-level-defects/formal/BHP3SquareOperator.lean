module

public import BHP3SquareIndex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Apply one and the same u to the two tensor exponents. The scale
of the literal square is 100⁻¹, not 10⁻¹. -/
namespace BHP3Rect.Square
open Gauss Transport Full Paired Spectrum.Listed

variable {I : Type*} [Fintype I]

/-- Twisted rectangle-character matrix divided by the order of the seed. -/
@[expose] noncomputable def operator (χ : Phase ℂ) (A : I → I → F) (u : F) :
    Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun a b => (Fintype.card I : ℂ)⁻¹ * χ.val (u * rectangle A a b)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

theorem original_eq (u : F) :
    operator (phase ζ hζ) cell u = original ζ hζ u := by
  unfold operator
  rw [show Fintype.card Axis = 10 by decide,Nat.cast_ofNat]
  rfl

theorem ordinary_entry (u : F) (a b c e : Site) :
    operator (phase ζ hζ) ordinary u (standard (a,b)) (standard (c,e)) =
      original ζ hζ u a c * original ζ hζ (-u) e b := by
  have hsym : original ζ hζ (-u) e b = original ζ hζ (-u) b e :=
    literal_symmetric _ _ _ e b
  have hn : ((Fintype.card Site : ℂ))⁻¹ = (10 : ℂ)⁻¹ * (10 : ℂ)⁻¹ := by
    rw [show Fintype.card Site = 100 by decide,Nat.cast_ofNat,
      show (100 : ℂ) = 10*10 by ring1,mul_inv_rev]
  have h : u * (rect a c - rect b e) = u * rect a c + (-u) * rect b e := by ring1
  rw [hsym]
  unfold Full.original
  simp only [operator,Matrix.of_apply,ordinary_rectangle,hn,h,(phase ζ hζ).add]
  exact (mul_mul_mul_comm _ _ _ _).symm

/-- Linear rearrangement from tensor-square vectors to endomorphism matrices. -/
noncomputable def regroup : (Pair → ℂ) ≃ₗ[ℂ] Matrix Site Site ℂ where
  toFun x := Matrix.of fun a b => x (standard (a,b))
  invFun Y p := Y (standard.symm p).1 (standard.symm p).2
  left_inv x := by
    funext p
    change x (standard (standard.symm p)) = x p
    rw [Equiv.apply_symm_apply]
  right_inv Y := by
    apply Matrix.ext
    intro a b
    change Y (standard.symm (standard (a,b))).1 (standard.symm (standard (a,b))).2 = Y a b
    rw [Equiv.symm_apply_apply]
  map_add' x y := rfl
  map_smul' c x := rfl

theorem regroup_apply (x : Pair → ℂ) (a b : Site) :
    regroup x a b = x (standard (a,b)) := by rfl

theorem ordinary_action (u : F) (x : Pair → ℂ) :
    regroup ((operator (phase ζ hζ) ordinary u).mulVec x) =
      original ζ hζ u * (regroup x * original ζ hζ (-u)) := by
  apply Matrix.ext
  intro a b
  let A := operator (phase ζ hζ) ordinary u
  rw [regroup_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp standard (fun p => A (standard (a,b)) p * x p),
    Fintype.sum_prod_type, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [A]
  rw [ordinary_entry, regroup_apply]
  ring1

end BHP3Rect.Square
