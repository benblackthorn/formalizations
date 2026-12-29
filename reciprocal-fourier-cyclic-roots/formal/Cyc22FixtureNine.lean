module

public import Cyc22FixtureCells
public import Cyc22SampleRank

public section

/- Width nine, ordered original labels. No assumption on any count.
The decoded powers are for z = -q, not q². -/
noncomputable section
namespace Cyc22.Eleven.Fixture

/-- Nine integer row labels of the reference Fourier minor. -/
@[expose]
def rows : Fin 9 → ℕ := vec9 0 6 8 10 11 12 16 18 20
/-- Nine integer column labels of the reference Fourier minor. -/
@[expose]
def cols : Fin 9 → ℕ := vec9 0 3 4 6 9 13 16 18 19
/-- Reference row labels viewed as physical sites. -/
@[expose]
def U (i : Fin 9) : ZMod 22 := rows i
/-- Reference column labels viewed as physical sites. -/
@[expose]
def V (j : Fin 9) : ZMod 22 := cols j
/-- Eight row indices with index four omitted. -/
@[expose]
def ρ : Fin 8 → Fin 9 := vec8 0 1 2 3 5 6 7 8
/-- Eight column indices with the last index omitted. -/
@[expose]
def κ : Fin 8 → Fin 9 := vec8 0 1 2 3 4 5 6 7

theorem physical_indices : ∀ i : Fin 9,
    (U i).val = rows i ∧ (V i).val = cols i ∧
      ∀ j : Fin 9, i < j → rows i < rows j ∧ cols i < cols j := by decide

/-- Sign from parity and exponent from reduction modulo eleven. -/
@[expose]
def mark (a : ℕ) : Mark :=
  ⟨if a % 2 = 0 then 1 else -1, ⟨a % 11, Nat.mod_lt a (by decide)⟩⟩

/-- Signed exponent matrix for the reference nine-by-nine minor. -/
@[expose]
def A : Matrix (Fin 9) (Fin 9) Mark :=
  Matrix.of fun i j => mark (rows i * cols j)

variable {K : Type} [Field K]

/-- Fourier minor at the original nine row and column sites. -/
@[expose]
def original (q : K) : Matrix (Fin 9) (Fin 9) K :=
  Matrix.of fun i j => q ^ ((U i).val * (V j).val)

private theorem reduce_pow (x : K) (n a : ℕ) (h : x ^ n = 1) :
    x ^ a = x ^ (a % n) := by
  calc
    _ = x ^ (a % n + n * (a / n)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem cast_sign (a : ℕ) :
    (((mark a).sign : ℤ) : K) = (-1 : K) ^ a := by
  rw [reduce_pow (-1 : K) 2 a (by rw [pow_two, neg_mul_neg, one_mul])]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h
  · have hs : (mark a).sign = 1 := by
      change (if a % 2 = 0 then (1 : ℤˣ) else -1) = 1
      exact ite_eq_left h
    rw [hs, h]
    change ((1 : ℤ) : K) = (-1 : K) ^ 0
    simp
  · have hs : (mark a).sign = -1 := by
      change (if a % 2 = 0 then (1 : ℤˣ) else -1) = -1
      exact ite_eq_right (by omega)
    rw [hs, h]
    change ((-1 : ℤ) : K) = (-1 : K) ^ 1
    simp

theorem original_eq (q : K) (h : (-q) ^ 11 = 1) :
    sample A (-q) = original q := by
  apply Matrix.ext
  intro i j
  let a := rows i * cols j
  change (((mark a).sign : ℤ) : K) * (-q) ^ (a % 11) = q ^ ((U i).val * (V j).val)
  rw [(physical_indices i).1, (physical_indices j).2.1]
  change (((mark a).sign : ℤ) : K) * (-q) ^ (a % 11) = q ^ a
  rw [cast_sign, ← reduce_pow (-q) 11 a h, ← mul_pow, neg_one_mul, neg_neg]

/-- Only the omitted row is arithmetic data. All eight other rows
come from the literal selected rows in the given order. -/
theorem extend_row [DecidableEq K] (P : Matrix (Fin 9) (Fin 9) K)
    (d : Fin 8 → K) (h : ∀ j, (∑ i, d i * P (ρ i) j) = P 4 j) :
    Upper 8 P := by
  let L : Matrix (Fin 9) (Fin 8) K := Matrix.of fun i k =>
    if i = 4 then d k else if ρ k = i then 1 else 0
  let R : Matrix (Fin 8) (Fin 9) K := Matrix.of fun k j => P (ρ k) j
  have cover : ∀ i : Fin 9, i = 4 ∨ ∃ a : Fin 8, ρ a = i := by decide
  have inj : ∀ i j : Fin 8, ρ i = ρ j → i = j := by decide
  refine ⟨L, R, ?_⟩
  intro i j
  unfold productCell
  apply decide_eq_true
  rw [Matrix.mul_apply]
  change (∑ k : Fin 8,
    (if i = 4 then d k else if ρ k = i then 1 else 0) * P (ρ k) j) = P i j
  by_cases hi : i = 4
  · subst i
    simpa only [ite_true] using h j
  obtain ⟨a, ha⟩ := (cover i).resolve_left hi
  subst i
  rw [Finset.sum_eq_single a]
  · simp [hi]
  · intro b _ hba
    rw [ite_eq_right hi, ite_eq_right (mt (inj b a) hba), zero_mul]
  · intro hbad
    exact (hbad (Finset.mem_univ a)).elim

end Cyc22.Eleven.Fixture
end
