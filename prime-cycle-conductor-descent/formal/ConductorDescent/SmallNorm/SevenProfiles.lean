module

public import ConductorDescent.SmallNorm.GramTest
import Mathlib.Data.Finset.Card

/-!
# The two incidence matrices on seven letters

With the triple normalized to zero, one, three, the columns
are either translates and reflected translates of its complement
or sums of the two directions at a common centre. In each case
any three distinct columns have nonzero Gram determinant modulo
nineteen.
-/

public section

namespace ConductorDescent.SmallNorm

open Finset

universe u

variable {G : Type u} [CommGroup G] [Fintype G]

/-- The normalized indicator of a three-set or its complement. -/
@[expose]
def mark (four : Bool) (i : Fin 7) : ℤ :=
  if i = 0 ∨ i = 1 ∨ i = 3 then (if four then 0 else 1)
  else (if four then 1 else 0)

/-- Both directions contribute at the base translate. -/
@[expose]
def symmetric (four : Bool) (i j : Fin 7) : ℤ := mark four (i + j) + mark four (i - j)

/-- A single direction contributes outside the base translate. -/
@[expose]
def directed (p : Bool × Fin 7) (j : Fin 7) : ℤ :=
  mark true (if p.1 then p.2 - j else p.2 + j)

private theorem symmetric_det : ∀ b i j k, i ≠ j → i ≠ k → j ≠ k →
    gramDet (symmetric b i) (symmetric b j) (symmetric b k) % 19 ≠ 0 := by decide

private theorem directed_det : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    gramDet (directed i) (directed j) (directed k) % 19 ≠ 0 := by decide

private theorem detect {I : Type} [Fintype I] [DecidableEq I] (many : 2 < Fintype.card I)
    (col : I → Fin 7 → ℤ)
    (indep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → gramDet (col i) (col j) (col k) % 19 ≠ 0)
    (size : Fintype.card G = 19) {i j k : I} (ij : i ≠ j) (ik : i ≠ k)
    {x y z v : G} (test : ∀ d, x ^ col i d * y ^ col j d * z ^ col k d = v) : x = 1 := by
  by_cases jk : j = k
  · subst k
    have lt : ({i, j} : Finset I).card < (univ : Finset I).card := by
      rw [card_pair ij, card_univ]
      exact many
    obtain ⟨l, _, miss⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert, mem_singleton, not_or] at miss
    apply detect_column size (indep i j l ij (Ne.symm miss.1) (Ne.symm miss.2))
      (x := x) (y := y * z) (z := 1) (v := v)
    intro d
    rw [one_zpow, mul_one, mul_zpow, ← mul_assoc, test]
  exact detect_column size (indep i j k ij ik jk) test

theorem detect_symmetric (size : Fintype.card G = 19) (b : Bool) {i j k : Fin 7}
    (ij : i ≠ j) (ik : i ≠ k) {x y z v : G}
    (test : ∀ d, x ^ symmetric b i d * y ^ symmetric b j d * z ^ symmetric b k d = v) :
    x = 1 := detect (by decide) _ (symmetric_det b) size ij ik test

theorem detect_directed (size : Fintype.card G = 19) {i j k : Bool × Fin 7}
    (ij : i ≠ j) (ik : i ≠ k) {x y z v : G}
    (test : ∀ d, x ^ directed i d * y ^ directed j d * z ^ directed k d = v) :
    x = 1 := detect (by decide) _ directed_det size ij ik test

end ConductorDescent.SmallNorm
