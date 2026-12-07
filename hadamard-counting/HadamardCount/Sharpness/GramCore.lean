/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import HadamardCount.Counting.CountingRealizations

/-!
# Integer boxes, norm shells and the entries of a Gram above the diagonal

Tools for both parts of Proposition 4.1: the box `[-L, L]^n` of integer vectors and its
shells of fixed squared norm, the pigeonhole step that finds a value with many
preimages, and the entries of a Gram matrix above the diagonal, which determine it once
the squared norms of the rows are fixed.
-/

public section

namespace HadamardCount.Sharpness

open Matrix
open scoped BigOperators

/-- The index pairs `(i, j)` with `i < j`: the entries of an `r × r` symmetric matrix
above the diagonal. -/
abbrev OffDiagonal (r : ℕ) := { p : Fin r × Fin r // p.1 < p.2 }

/-- There are at most `r² / 2` index pairs `i < j` in `[r]`. -/
theorem twice_card_offDiagonal_le (r : ℕ) :
    2 * Fintype.card (OffDiagonal r) ≤ r ^ 2 := by
  classical
  let f : OffDiagonal r × Bool → Fin r × Fin r :=
    fun p => if p.2 then p.1.1.swap else p.1.1
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨i,j⟩,h⟩,a⟩ ⟨⟨⟨k,l⟩,h'⟩,b⟩ hab
    change i < j at h
    change k < l at h'
    cases a <;> cases b <;> simp [f] at hab
    · obtain ⟨rfl,rfl⟩ := hab
      rfl
    · obtain ⟨rfl,rfl⟩ := hab
      exact ((not_lt_of_ge h.le) h').elim
    · obtain ⟨rfl,rfl⟩ := hab
      exact ((not_lt_of_ge h.le) h').elim
    · obtain ⟨rfl,rfl⟩ := hab
      rfl
  simpa [pow_two, Nat.mul_comm] using Fintype.card_le_of_injective f hf

/-- The box `[-L, L]^n` of integer vectors. -/
@[expose]
def intBox (n L : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L

theorem mem_intBox {n L : ℕ} {v : Fin n → ℤ} :
    v ∈ intBox n L ↔ ∀ j, -(L : ℤ) ≤ v j ∧ v j ≤ L := by
  simp [intBox, Fintype.mem_piFinset]

theorem card_intInterval (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
  rw [Int.card_Icc]
  omega

theorem card_intBox (n L : ℕ) :
    (intBox n L).card = (2 * L + 1) ^ n := by
  rw [intBox, Fintype.card_piFinset_const, card_intInterval]

/-- The squared norm of an integer vector, as a natural number. -/
@[expose]
def rowNormSq {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  ∑ i, (v i).natAbs ^ 2

theorem cast_rowNormSq {n : ℕ} (v : Fin n → ℤ) :
    (rowNormSq v : ℤ) = ∑ i, v i * v i := by
  simp only [rowNormSq, Nat.cast_sum, pow_two, Nat.cast_mul, Int.natCast_natAbs, abs_mul_abs_self]

theorem rowNormSq_le_box {n L : ℕ} {v : Fin n → ℤ} (hv : v ∈ intBox n L) :
    rowNormSq v ≤ n * L ^ 2 := by
  have h := mem_intBox.mp hv
  calc
    _ ≤ ∑ _ : Fin n, L ^ 2 := Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left
      (by have hj := h j; omega) 2
    _ = _ := by simp

/-- Pigeonhole: on a nonempty finite set `s`, some value `y` of `f` has
`|s| ≤ |f(s)| · |{x ∈ s : f x = y}|`. -/
theorem exists_card_le_card_image_mul_card_fiber {α β : Type*} [DecidableEq β] (s : Finset α)
    (hs : s.Nonempty) (f : α → β) :
    ∃ y ∈ s.image f, s.card ≤ (s.image f).card * (s.filter (fun x => f x = y)).card := by
  obtain ⟨y, hy, hymax⟩ := (s.image f).exists_max_image
    (fun y => (s.filter (fun x => f x = y)).card) (hs.image f)
  refine ⟨y, hy, ?_⟩
  calc
    s.card = ∑ b ∈ s.image f, (s.filter (fun x => f x = b)).card :=
      Finset.card_eq_sum_card_fiberwise fun _ hx => Finset.mem_image_of_mem f hx
    _ ≤ ∑ _ ∈ s.image f, (s.filter (fun x => f x = y)).card :=
      Finset.sum_le_sum fun b hb => hymax b hb
    _ = _ := by simp

/-- The vectors of the box `[-L, L]^n` with squared norm `E`. Rows taken from one shell
give a Gram with every diagonal entry equal to `E`. -/
@[expose]
def intShell (n L E : ℕ) : Finset (Fin n → ℤ) :=
  (intBox n L).filter fun v => rowNormSq v = E

theorem exists_large_shell (n L E : ℕ) (hE : n * L ^ 2 ≤ E) :
    ∃ e ≤ E, (2 * L + 1) ^ n ≤ (E + 1) * (intShell n L e).card := by
  classical
  have hs : (intBox n L).Nonempty := ⟨fun _ => 0, mem_intBox.mpr fun _ => by omega⟩
  obtain ⟨e, he, hf⟩ := exists_card_le_card_image_mul_card_fiber (intBox n L) hs rowNormSq
  have hcard : ((intBox n L).image rowNormSq).card ≤ E + 1 := by
    calc
      _ ≤ (Finset.range (E + 1)).card := Finset.card_le_card
        (fun a ha => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (rowNormSq_le_box hv) hE)))
      _ = _ := Finset.card_range _
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  refine ⟨rowNormSq v, le_trans (rowNormSq_le_box hv) hE, ?_⟩
  exact (card_intBox n L).symm.le.trans <| hf.trans (Nat.mul_le_mul_right _ hcard)

/-- The entries of `AAᵀ` above the diagonal. With the squared norms of the rows, they
determine `AAᵀ` (`rowGram_eq_of_gramData_eq`). -/
@[expose]
def gramData {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) : OffDiagonal r → ℤ :=
  fun p => rowGram A p.1.1 p.1.2

theorem rowGram_apply {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (i j : Fin r) :
    rowGram A i j = ∑ k, A i k * A j k := by
  simp [rowGram, Matrix.mul_apply]

theorem rowGram_symm {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (i j : Fin r) :
    rowGram A i j = rowGram A j i := by
  simp only [rowGram_apply, mul_comm (A i _) (A j _)]

theorem rowGram_diag {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) :
    rowGram A i i = (rowNormSq (A i) : ℤ) :=
  (rowGram_apply A i i).trans (cast_rowNormSq (A i)).symm

theorem rowGram_eq_of_gramData_eq {r n : ℕ} {A B : Matrix (Fin r) (Fin n) ℤ}
    (hd : ∀ i, rowNormSq (A i) = rowNormSq (B i))
    (ho : gramData A = gramData B) : rowGram A = rowGram B := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact congrFun ho ⟨(i,j), h⟩
  · simp [rowGram_diag, hd i]
  · rw [rowGram_symm A i j, rowGram_symm B i j]
    exact congrFun ho ⟨(j,i), h⟩

end HadamardCount.Sharpness
