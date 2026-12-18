module

public import ConductorDescent.Interval.Order22Inverse

/-!
# Odd multiplicity of a square

The four cross-ratios of the two inverse pairs occur with
matching multiplicities. The square of the first letter
occurs once more, since squaring is injective in the odd
alphabet.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k : ℕ} {X Y : Finset ℂ} {x y z : ℂ}

private noncomputable def hit (z x : ℂ) : ℕ := if x = z then 1 else 0

private noncomputable def cross (x y z : ℂ) : ℕ :=
  hit z (x / y) + hit z (y / x) + hit z (x⁻¹ / y) + hit z (y / x⁻¹)

private theorem same (x y z : ℂ) : cross x y z = cross y x z := by
  have l : x⁻¹ / y = y⁻¹ / x := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have r : y / x⁻¹ = x / y⁻¹ := by rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm]
  rw [cross, cross, l, r, add_comm (hit z (x / y))]

private theorem formula (ko : Odd k) (a : IsLetter k x) (b : IsLetter k y)
    (trivial : x ≠ 1) (diff : x ≠ y) (other : x ≠ y⁻¹) (ne : z ≠ 1) :
    square {x, x⁻¹, y} z = hit z (x ^ 2) + hit z ((x⁻¹) ^ 2) + cross x y z := by
  have dx : x ∉ ({x⁻¹, y} : Finset ℂ) := by
    simp only [mem_insert, mem_singleton]
    exact not_or.mpr ⟨nonfixed ko a trivial, diff⟩
  have dy : x⁻¹ ∉ ({y} : Finset ℂ) := by
    rw [mem_singleton, inv_eq_iff_eq_inv]
    exact other
  have nx := letter_ne_zero ko.pos.ne' a
  have ny := letter_ne_zero ko.pos.ne' b
  have p : x / x⁻¹ = x ^ 2 := by rw [div_inv_eq_mul, sq]
  have q : x⁻¹ / x = (x⁻¹) ^ 2 := by rw [div_eq_mul_inv, sq]
  simp only [square, sum_insert dx, sum_insert dy, sum_singleton, div_self nx, div_self ny,
    div_self (inv_ne_zero nx), p, q, ite_eq_right (Ne.symm ne), cross, hit]
  omega

private theorem odd_square (ko : Odd k) (left : Three k X) (right : Three k Y)
    (hx : x ∈ X) (hy : y ∈ Y) (diff : x ≠ y) (other : x ≠ y⁻¹)
    (l : X = {x, x⁻¹, y}) (r : Y = {y, y⁻¹, x}) :
    ∃ z : ℂ, z ≠ 1 ∧ Odd (square X z + square Y z) := by
  have a := left.member _ hx
  have b := right.member _ hy
  have nx : x ≠ 1 := fun e => left.away (e ▸ hx)
  have ny : y ≠ 1 := fun e => right.away (e ▸ hy)
  have ne : x ^ 2 ≠ 1 := by
    intro eq
    exact nx (sq_unique ko a (one_pow _) (eq.trans (one_pow _).symm))
  have inv (v : ℂ) (h : IsLetter k v) : IsLetter k v⁻¹ := by
    change (v⁻¹) ^ k = 1
    rw [inv_pow, show v ^ k = 1 from h, inv_one]
  have d : x ^ 2 ≠ (x⁻¹) ^ 2 :=
    fun eq => left.distinct ko hx (sq_unique ko a (inv x a) eq)
  have e : x ^ 2 ≠ y ^ 2 := fun eq => diff (sq_unique ko a b eq)
  have f : x ^ 2 ≠ (y⁻¹) ^ 2 := fun eq => other (sq_unique ko a (inv y b) eq)
  have rev : y ≠ x⁻¹ := fun eq => other (inv_eq_iff_eq_inv.mp eq.symm)
  refine ⟨x ^ 2, ne, cross x y (x ^ 2), ?_⟩
  rw [l, r, formula ko a b nx diff other ne, formula ko b a ny (Ne.symm diff) rev ne,
    same y x]
  have p : hit (x ^ 2) (x ^ 2) = 1 := ite_eq_left rfl
  have q : hit (x ^ 2) ((x⁻¹) ^ 2) = 0 := ite_eq_right (Ne.symm d)
  have u : hit (x ^ 2) (y ^ 2) = 0 := ite_eq_right (Ne.symm e)
  have v : hit (x ^ 2) ((y⁻¹) ^ 2) = 0 := ite_eq_right (Ne.symm f)
  omega

theorem parity (ko : Odd k) (left : Three k X) (right : Three k Y)
    (rule : ∀ z, starCount X z + starCount Y z = 0 ∨ starCount X z + starCount Y z = 3) :
    ∃ z : ℂ, z ≠ 1 ∧ Odd (square X z + square Y z) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by rw [left.size]; decide)
  by_cases hi : x⁻¹ ∈ X
  · obtain ⟨_, _, u, v, d, e, l, r⟩ := shape ko left right rule hx hi
    exact odd_square ko left right u v d e l r
  have y : x ∈ Y ∧ x⁻¹ ∈ Y := by
    have := rule x
    simp only [starCount, hx, hi, ↓reduceIte] at this
    split at this <;> split at this <;> grind
  obtain ⟨_, _, u, v, d, e, l, r⟩ := shape ko right left
    (fun z => by rw [add_comm]; exact rule z) y.1 y.2
  obtain ⟨z, ne, count⟩ := odd_square ko right left u v d e l r
  exact ⟨z, ne, by rwa [add_comm]⟩

end ConductorDescent.Interval.Order22
