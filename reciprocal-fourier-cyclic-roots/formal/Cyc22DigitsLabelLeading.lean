module

public import Cyc22DigitsLabelResidue
import Mathlib.Algebra.Field.ZMod
public import Cyc22DigitsLabelChart
public import Cyc22DigitsLabelRead
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits

open Polynomial (X)

theorem word_at_one {n : ℕ} (v : ℕ) (i : Fin n) :
    Digits.word (fun _ : Fin n => (1 : ZMod 11)) v i = (v.choose i.val : ZMod 11) := by
  have ht : Digits.nodes (fun _ : Fin n => (1 : ZMod 11)) = X^n := by
    simp [Digits.nodes]
  rw [Digits.word,ht]
  have he := congrArg (fun p : Polynomial (ZMod 11) => p.coeff i.val)
    (Polynomial.modByMonic_add_div ((X+1)^v) (X^n))
  simp only [Polynomial.coeff_add,Polynomial.coeff_X_pow_mul',ite_eq_right (not_le.mpr i.isLt),
    add_zero,Polynomial.coeff_X_add_one_pow] at he
  exact he

variable {U : Finset (Fin 22)} (V : Finset (Fin 22)) (S : Split (p := 11) U)

/-- The odd block has the original sign. The row keys have become
binomial degrees after reduction, not after changing the split. -/
@[expose] def leading : Matrix (Fin S.a ⊕ Fin S.b) ↥V (ZMod 11) :=
  fun i j => Sum.elim
    (fun a : Fin S.a => ((j.val.val % 11).choose a.val : ZMod 11))
    (fun b : Fin S.b => ((j.val.val % 11).choose b.val : ZMod 11) *
      (-1)^(j.val.val % 2)) i

theorem chart_leading : (chartTable V S).map reduce = leading V S := by
  rw [chartTable,Digits.map_lifted,reduce_W]
  apply Matrix.ext
  intro i j
  have h (n : ℕ) (x : ℕ → ℕ) :
      Digits.points n (1 : ZMod 11) x = fun _ => 1 := by
    funext k
    simp [Digits.points]
  cases i <;> simp [Digits.lifted, leading, h, word_at_one]

variable {d : ℕ} (e : Fin (d+1) ≃ (Fin S.a ⊕ Fin S.b)) (f : Fin (d+1) ≃ ↥V)
variable (i j : Fin (d+1))

end C22Digits

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
