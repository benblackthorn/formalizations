/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CodedRows
public import HadamardCount.Statements.Counting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Padding a realization to a square matrix with coded rows

`padMatrix d A` makes a square matrix of order `n + d` from a `t × n` matrix.
It keeps the first `min t (n + d)` rows, appends `d` zeros to each, and fills the remaining
rows with zeros. `Sharpness.padGram` takes the leading block of `G` of the same size,
with zeros for any extra rows and columns. The row Gram of `padMatrix d A` is
`Sharpness.padGram (rowGram A)` at order `n + d`.

The padding map is injective for `t ≤ n`. For `n ≥ 1`, the per-row cap and
`d = (⌈K²⌉ + 4) n` give coded rows of `n + d` bits (`padMatrix_codedRows`).
Under these assumptions, `|𝒜(G; t, n)|` is at most the number of realizations of the padded
Gram matrix with coded rows (`paddedCount_le`).
-/

public section

namespace HadamardCount.Counting

private theorem natAbs_le_sq (a : ℤ) : (a.natAbs : ℝ) ≤ (a : ℝ)^2 := by
  calc
    (a.natAbs : ℝ) = ((a.natAbs : ℤ) : ℝ) := (Int.cast_natCast a.natAbs).symm
    _ ≤ ((a^2 : ℤ) : ℝ) := Int.cast_le.mpr (Int.natAbs_le_self_sq a)
    _ = (a : ℝ)^2 := Int.cast_pow a 2

/-- The row `a` followed by `d` zeros. -/
@[expose]
def padRowZeros {n : ℕ} (d : ℕ) (a : Fin n → ℤ) : Fin (n+d) → ℤ :=
  Fin.addCases a (fun _ => 0)

@[simp] theorem padRowZeros_left {n : ℕ} (d : ℕ) (a : Fin n → ℤ) (j : Fin n) :
    padRowZeros d a (Fin.castAdd d j) = a j := Fin.addCases_left ..
@[simp] theorem padRowZeros_right {n : ℕ} (d : ℕ) (a : Fin n → ℤ) (j : Fin d) :
    padRowZeros d a (Fin.natAdd n j) = 0 := Fin.addCases_right ..

/-- The square matrix of order `n + d` whose row at index `i` is the padded row of `A`
when `i < t`, and zero otherwise. -/
@[expose]
def padMatrix {n t : ℕ} (d : ℕ) (A : ZMat t n) : ZMat (n+d) (n+d) :=
  fun i => if h : i.val < t then padRowZeros d (A ⟨i.val, h⟩) else 0

theorem padMatrix_gram {n t : ℕ} (d : ℕ) (A : ZMat t n) :
    rowGram (padMatrix d A) = Sharpness.padGram (n := n+d) (rowGram A) := by
  ext i j
  by_cases hi : i.val < t <;> by_cases hj : j.val < t <;>
    simp [rowGram, Matrix.mul_apply, Matrix.transpose_apply, padMatrix, Sharpness.padGram, hi, hj,
      Fin.sum_univ_add]

theorem padMatrix_injective {n t : ℕ} (d : ℕ) (ht : t ≤ n) :
    Function.Injective (padMatrix (n := n) (t := t) d) := by
  intro A B h
  ext i j
  let u : Fin (n+d) := ⟨i.val, by omega⟩
  have hi : u.val < t := i.isLt
  have he := congrArg (fun X : ZMat (n+d) (n+d) => X u (Fin.castAdd d j)) h
  simpa [padMatrix, hi, u] using he

private theorem exists_encode_padded {n : ℕ} (d : ℕ) (a : Fin n → ℤ)
    (h : 1 + 3*n + ∑ j, (a j).natAbs ≤ n+d) :
    ∃ b, FullRowCode.decode b = padRowZeros d a := by
  let xs := List.ofFn a
  have hx : xs.length ≤ n+d := by simp [xs]
  have hw : (FullRowCode.word xs).length ≤ n+d := by
    simpa only [FullRowCode.word_length, xs, List.length_ofFn, List.map_ofFn, Fin.sum_ofFn,
      Function.comp_apply] using h
  obtain ⟨b,hb⟩ := FullRowCode.exists_bits_of_list xs hx hw
  refine ⟨b, hb.trans ?_⟩
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [xs]
  · simp [xs]

private theorem padRowZeros_normSq {n : ℕ} (d : ℕ) (a : Fin n → ℤ) :
    ∑ j, (padRowZeros d a j : ℝ)^2 = ∑ j, (a j : ℝ)^2 := by
  simp [Fin.sum_univ_add]

/-- For `n ≥ 1` and under the per-row cap, `padMatrix d A` has coded rows when `A` is a
realization of `G` and `d = (⌈K²⌉ + 4) n`. -/
theorem padMatrix_codedRows {n t : ℕ} {K : ℝ} {G : ZMat t t} (hn : 1 ≤ n)
    (hcap : PerRowCap n G K) {A : ZMat t n} (hA : A ∈ realizations t n G) :
    CodedRows (padMatrix ((Nat.ceil (K^2)+4)*n) A) := by
  let L := Nat.ceil (K^2)
  let d := (L+4)*n
  have hceil : K^2 ≤ (L : ℝ) := Nat.le_ceil _
  have hroom : 1 + 3*n + L*n ≤ n+d := by dsimp [d]; nlinarith
  have hnormSq (i : Fin t) : ∑ j, (A i j : ℝ)^2 ≤ (L*n : ℕ) := by
    have hi := hcap i
    change rowGram A = G at hA
    rw [← hA, rowGram_diag, Int.cast_sum] at hi
    simp only [Int.cast_pow] at hi
    push_cast
    exact hi.trans (mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n))
  have hsmall (i : Fin t) : ∑ j, (A i j).natAbs ≤ L*n := by
    have h' : (∑ j, ((A i j).natAbs : ℝ)) ≤ ((L*n : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => natAbs_le_sq (A i j))).trans (hnormSq i)
    exact_mod_cast h'
  have hmax : L*n ≤ n+d := by omega
  intro i
  by_cases hi : i.val < t
  · let i' : Fin t := ⟨i.val,hi⟩
    change (∃ b, FullRowCode.decode b = padMatrix d A i) ∧ _
    simp only [padMatrix, dite_eq_left hi]
    refine ⟨exists_encode_padded d (A i') (by linarith only [hroom,hsmall i']), ?_⟩
    rw [padRowZeros_normSq]
    exact (hnormSq i').trans (by exact_mod_cast hmax)
  · change (∃ b, FullRowCode.decode b = padMatrix d A i) ∧ _
    simp only [padMatrix, dite_eq_right hi, Pi.zero_apply, Int.cast_zero,
      zero_pow (by decide : 2≠0),
      Finset.sum_const_zero, Nat.cast_nonneg, and_true]
    obtain ⟨b,hb⟩ := FullRowCode.exists_bits_of_list (n := n+d) [] (by simp) (by
      simp [FullRowCode.word]; omega)
    refine ⟨b, ?_⟩
    funext j
    simpa using congrFun hb j

/-- Under the per-row cap with `1 ≤ n` and `t ≤ n`, `|𝒜(G; t, n)|` is at most the number
of realizations of the padded Gram matrix with coded rows, at order `n + (⌈K²⌉ + 4) n`. -/
theorem paddedCount_le {n t : ℕ} {K : ℝ} {G : ZMat t t} (hn : 1 ≤ n)
    (ht : t ≤ n) (hc : PerRowCap n G K) :
    let N := n + (Nat.ceil (K^2)+4)*n
    realizationCount t n G ≤ codedCount N (Sharpness.padGram (n := N) G) := by
  let d := (Nat.ceil (K^2)+4)*n
  let F := realizations t n G
  let T := codedRealizations (n+d) (Sharpness.padGram (n := n+d) G)
  have hm : (padMatrix d '' F) ⊆ T := by
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨padMatrix_codedRows hn hc hA, ?_⟩
    change rowGram (padMatrix d A) = Sharpness.padGram (n := n+d) G
    exact (padMatrix_gram d A).trans (congrArg (Sharpness.padGram (n := n+d)) hA)
  calc
    realizationCount t n G = (padMatrix d '' F).ncard :=
      (padMatrix_injective d ht).injOn.ncard_image.symm
    _ ≤ codedCount (n+d) (Sharpness.padGram (n := n+d) G) :=
      Set.ncard_le_ncard hm (finite_codedRealizations _ _)

end HadamardCount.Counting
