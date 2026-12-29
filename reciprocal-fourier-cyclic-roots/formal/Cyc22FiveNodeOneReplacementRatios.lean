module

public import Cyc22FiveNodeCoordinates01236

import Mathlib.Tactic.LinearCombination

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open scoped BigOperators

section
variable {R : Type*} [CommRing R]

/-- Five-by-five evaluation matrix for the specified monomial exponents. -/
@[expose] def mono5 (r : Fin 5 → R) (exponents : Fin 5 → ℕ) : Matrix (Fin 5) (Fin 5) R :=
  fun i j => (r i)^(exponents j)

/-- Coordinates of the fifth power after reducing to the five-term basis. -/
@[expose] def powerFive (A B K L : R) : Fin 5 → R := ![L,-K,B,-A,0]

/-- Coordinates of the seventh power after reducing to the five-term basis. -/
def powerSeven (A B K L : R) : Fin 5 → R := ![-A*L,A*K,L-A*B,A^2-K,B]

/-- Coordinates of the eighth power after reducing to the five-term basis. -/
def powerEight (A B K L : R) : Fin 5 → R :=
  ![B*L,-A*L-B*K,B^2+A*K,L-2*A*B,A^2-K]

/-- Evaluate one coordinate column on the original monomial basis. -/
@[expose] def readCoordinates (r : R) (c : Fin 5 → R) : R :=
  ∑ j : Fin 5, c j * r^j.val

theorem coord5 (r A B K L : R) (h : r^5+A*r^3-B*r^2+K*r-L = 0) :
    r^5 = readCoordinates r (powerFive A B K L) := by
  simp [readCoordinates, powerFive, Fin.sum_univ_succ]; linear_combination h

theorem coord6 (r A B K L : R) (h : r^5+A*r^3-B*r^2+K*r-L = 0) :
    r^6 = readCoordinates r (powerSix A B K L) := by
  simp [readCoordinates, powerSix, Fin.sum_univ_succ]; linear_combination r*h

theorem coord7 (r A B K L : R) (h : r^5+A*r^3-B*r^2+K*r-L = 0) :
    r^7 = readCoordinates r (powerSeven A B K L) := by
  simp [readCoordinates, powerSeven, Fin.sum_univ_succ]; linear_combination (r^2-A)*h

theorem coord8 (r A B K L : R) (h : r^5+A*r^3-B*r^2+K*r-L = 0) :
    r^8 = readCoordinates r (powerEight A B K L) := by
  simp [readCoordinates, powerEight, Fin.sum_univ_succ]
  linear_combination (r^3-A*r+B)*h

/-- First replace the stated original unit column, then move it to its
actual ordered destination. The sign is the sign of that actual move. -/
theorem ratio_one_move
    (r : Fin 5 → R) (atCol : Fin 5) (k : ℕ) (c : Fin 5 → R) (s : Equiv.Perm (Fin 5))
    (read : ∀ i, (r i)^k = readCoordinates (r i) c) :
    (mono5 r (fun j => if s j = atCol then k else (s j).val)).det =
      (Equiv.Perm.sign s : R) * (c atCol * (vand5 r).det) := by
  let M := (vand5 r).updateCol atCol (fun i => (r i)^k)
  have bind : M.submatrix id s =
      mono5 r (fun j => if s j = atCol then k else (s j).val) := by
    apply Matrix.ext
    intro i j
    change M i (s j) = (r i)^(if s j = atCol then k else (s j).val)
    by_cases hj : s j = atCol
    · simp [M, hj]
    · simp [M, hj, Matrix.updateCol_ne, vand5]
  have updated : M.det = c atCol * (vand5 r).det := by
    have evalCol : (fun i => (r i)^k) = fun i => ∑ j, c j • vand5 r i j := by
      funext i
      exact (read i).trans (by simp [readCoordinates, vand5, smul_eq_mul])
    unfold M
    rw [evalCol, Matrix.det_updateCol_sum, smul_eq_mul]
  rw [← bind, Matrix.det_permute', updated]

private def move3 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
private def move2 : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * move3
private def move1 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * move2

private theorem signMove3 : Equiv.Perm.sign move3 = -1 := by
  exact Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)

private theorem signMove2 : Equiv.Perm.sign move2 = 1 := by
  rw [move2, Equiv.Perm.sign_mul, signMove3]
  rw [Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
  simp

private theorem signMove1 : Equiv.Perm.sign move1 = -1 := by
  rw [move1, Equiv.Perm.sign_mul, signMove2]
  rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2), mul_one]

theorem ratio01235 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,3,5]).det = (vand5 r).det * (0) := by
  have d := ratio_one_move r 4 5 (powerFive A B K L) (Equiv.refl (Fin 5))
    (fun i => coord5 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 =>
      if (Equiv.refl (Fin 5)) j = 4 then 5 else ((Equiv.refl (Fin 5)) j).val) =
      (![0,1,2,3,5] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, Equiv.Perm.sign_refl] at d
  rw [d]
  simp [powerFive, mul_comm]

theorem ratio01236 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,3,6]).det = (vand5 r).det * (-A) := by
  have d := ratio_one_move r 4 6 (powerSix A B K L) (Equiv.refl (Fin 5))
    (fun i => coord6 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 =>
      if (Equiv.refl (Fin 5)) j = 4 then 6 else ((Equiv.refl (Fin 5)) j).val) =
      (![0,1,2,3,6] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, Equiv.Perm.sign_refl] at d
  rw [d]
  simp [powerSix, mul_comm]

theorem ratio01245 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,4,5]).det = (vand5 r).det * (A) := by
  have d := ratio_one_move r 3 5 (powerFive A B K L) move3
    (fun i => coord5 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 => if move3 j = 3 then 5 else (move3 j).val) =
      (![0,1,2,4,5] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, signMove3] at d
  rw [d]
  simp [powerFive, mul_comm]

theorem ratio01237 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,3,7]).det = (vand5 r).det * (B) := by
  have d := ratio_one_move r 4 7 (powerSeven A B K L) (Equiv.refl (Fin 5))
    (fun i => coord7 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 =>
      if (Equiv.refl (Fin 5)) j = 4 then 7 else ((Equiv.refl (Fin 5)) j).val) =
      (![0,1,2,3,7] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, Equiv.Perm.sign_refl] at d
  rw [d]
  simp [powerSeven, mul_comm]

theorem ratio01246 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,4,6]).det = (vand5 r).det * (-B) := by
  have d := ratio_one_move r 3 6 (powerSix A B K L) move3
    (fun i => coord6 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 => if move3 j = 3 then 6 else (move3 j).val) =
      (![0,1,2,4,6] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, signMove3] at d
  rw [d]
  simp [powerSix, mul_comm]

theorem ratio01345 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,3,4,5]).det = (vand5 r).det * (B) := by
  have d := ratio_one_move r 2 5 (powerFive A B K L) move2
    (fun i => coord5 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 => if move2 j = 2 then 5 else (move2 j).val) =
      (![0,1,3,4,5] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, signMove2] at d
  rw [d]
  simp [powerFive, mul_comm]

theorem ratio01238 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,3,8]).det = (vand5 r).det * (A^2-K) := by
  have d := ratio_one_move r 4 8 (powerEight A B K L) (Equiv.refl (Fin 5))
    (fun i => coord8 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 =>
      if (Equiv.refl (Fin 5)) j = 4 then 8 else ((Equiv.refl (Fin 5)) j).val) =
      (![0,1,2,3,8] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, Equiv.Perm.sign_refl] at d
  rw [d]
  simp [powerEight, mul_comm]

theorem ratio01247 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,4,7]).det = (vand5 r).det * (-(A^2-K)) := by
  have d := ratio_one_move r 3 7 (powerSeven A B K L) move3
    (fun i => coord7 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 => if move3 j = 3 then 7 else (move3 j).val) =
      (![0,1,2,4,7] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, signMove3] at d
  rw [d]
  simp [powerSeven, mul_comm]; ring

theorem ratio01346 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,3,4,6]).det = (vand5 r).det * (-K) := by
  have d := ratio_one_move r 2 6 (powerSix A B K L) move2
    (fun i => coord6 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 => if move2 j = 2 then 6 else (move2 j).val) =
      (![0,1,3,4,6] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, signMove2] at d
  rw [d]
  simp [powerSix, mul_comm]

theorem ratio02345 (r : Fin 5 → R) (A B K L : R)
    (h : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,2,3,4,5]).det = (vand5 r).det * (K) := by
  have d := ratio_one_move r 1 5 (powerFive A B K L) move1
    (fun i => coord5 (r i) A B K L (h i))
  have slots : (fun j : Fin 5 => if move1 j = 1 then 5 else (move1 j).val) =
      (![0,2,3,4,5] : Fin 5 → ℕ) := by
    funext j
    fin_cases j <;> decide
  rw [slots, signMove1] at d
  rw [d]
  simp [powerFive, mul_comm]

end

end RF.CyclicRootRoles.At22.ZeroRepeat
