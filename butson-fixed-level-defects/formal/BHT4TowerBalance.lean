module

public import BHT4TowerGram
public import BHP3RowsBalance

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Use one common Galois parameter through all factors. The two row
   words are zipped in order, with no transpose or reversal. -/
namespace BHT4Block.Tower

open BHP3Rect
open BHP3Rect.Gauss (Axis)
open BHP3Rect.Paired (phase)
open BHP3Rect.Square (rectangle operator)
open BHP3Rect.Transport (cell)

/-- Sum of seed exponents along the tensor coordinates, reduced modulo five. -/
def exponent (r : ℕ) (x y : Word r) : F := ∑ k, cell (x k) (y k)

/-- Combine the row word and column word position by position. -/
def zip (r : ℕ) : Word r × Word r ≃ (Fin r → Site) where
  toFun a k := (a.1 k,a.2 k)
  invFun t := (fun k => (t k).1, fun k => (t k).2)
  left_inv a := by
    rcases a with ⟨i,j⟩
    rfl
  right_inv t := by
    funext k
    change ((t k).1,(t k).2) = t k
    rfl

private theorem sum_phase {r : ℕ} (χ : Phase ℂ) (x : Fin r → F) :
    χ.val (∑ k, x k) = ∏ k, χ.val (x k) := by
  have aux (s : Finset (Fin r)) : χ.val (∑ k ∈ s, x k) = ∏ k ∈ s, χ.val (x k) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using χ.zero
    | @insert k s hk ih => rw [Finset.sum_insert hk,Finset.prod_insert hk,χ.add,ih]
  exact aux Finset.univ

theorem entries_eq (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) :
    Level.entries (phase ζ hζ) (exponent r) = matrix ζ hζ r := by
  apply Matrix.ext
  intro x y
  exact sum_phase (phase ζ hζ) (fun k : Fin r => cell (x k) (y k))

theorem rectangle_sum {r : ℕ} (a b : Word r × Word r) :
    rectangle (exponent r) a b = ∑ k, rectangle cell (zip r a k) (zip r b k) := by
  simp only [rectangle,exponent,Finset.sum_sub_distrib,Finset.sum_add_distrib]; rfl

theorem operator_product {r : ℕ} (χ : Phase ℂ) (u : F) (a b : Word r × Word r) :
    operator χ (exponent r) u a b =
      ∏ k, operator χ cell u (zip r a k) (zip r b k) := by
  change (Fintype.card (Word r) : ℂ)⁻¹ * χ.val (u * rectangle (exponent r) a b) =
    ∏ k, (Fintype.card Axis : ℂ)⁻¹ * χ.val (u * rectangle cell (zip r a k) (zip r b k))
  have card : (Fintype.card (Word r) : ℂ) = (Fintype.card Axis : ℂ)^r := by
    unfold Word
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [card, ← inv_pow, rectangle_sum, Finset.mul_sum, sum_phase χ,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem balanced (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) (u : F) (hu : u ≠ 0) :
    Rows.Balance (phase ζ hζ) (exponent r) u := by
  let χ := phase ζ hζ
  have bal := Rows.seed_balance ζ hζ hu
  constructor
  · intro i j l
    let f : Fin r → Axis → ℂ := fun k t =>
      operator χ cell u (i k,j k) (l k,t)
    calc
      _ = ∑ t : Word r, ∏ k, f k (t k) :=
        Finset.sum_congr rfl fun t _ => operator_product χ u (i,j) (l,t)
      _ = ∏ k, ∑ t, f k t := word_factor f
      _ = ∏ k, if i k = l k then (1 : ℂ) else 0 :=
        Finset.prod_congr rfl fun k _ => bal.row (i k) (j k) (l k)
      _ = _ := by rw [word_delta,one_pow]
  · intro i j l
    let f : Fin r → Axis → ℂ := fun k s =>
      operator χ cell u (i k,j k) (s,l k)
    calc
      _ = ∑ s : Word r, ∏ k, f k (s k) :=
        Finset.sum_congr rfl fun s _ => operator_product χ u (i,j) (s,l)
      _ = ∏ k, ∑ s, f k s := word_factor f
      _ = ∏ k, if j k = l k then (1 : ℂ) else 0 :=
        Finset.prod_congr rfl fun k _ => bal.col (i k) (j k) (l k)
      _ = _ := by rw [word_delta,one_pow]

end BHT4Block.Tower
