module

public import RFCentralPrimeParseval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation

public section

namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

noncomputable section

/-- Exponent of one Leibniz determinant term, reduced cyclically. -/
@[expose] def minorExponent (a b : Fin 4 → ZMod 11)
    (σ : Equiv.Perm (Fin 4)) : ZMod 11 :=
  ∑ i, a (σ i) * b i

/-- Universal integer coefficient vector of a four-point Fourier minor.
The only determinant permutations are on Fin 4. -/
@[expose] def minorBank (a b : Fin 4 → ZMod 11) (v : ZMod 11) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 4),
    if v = minorExponent a b σ then (Equiv.Perm.sign σ : ℤ) else 0

theorem character_sum {α : Type*} {q : ℂ}
    (hq : IsPrimitiveRoot q 11) (k : ZMod 11) (s : Finset α)
    (f : α → ZMod 11) :
    (∏ i ∈ s, character q k (f i)) = character q k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, character_add hq]

/-- A coefficient bank is exactly the actual four-point Fourier determinant;
no certificate of an already evaluated Fourier matrix is assumed. -/
theorem minor_bank_read {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (a b : Fin 4 → ZMod 11) (k : ZMod 11) :
    read q (minorBank a b) k =
      Matrix.det (fun i j : Fin 4 => character q k (a i * b j)) := by
  unfold read minorBank
  simp only [Int.cast_sum, Finset.mul_sum]
  erw [Finset.sum_comm, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  change (∑ v : ZMod 11, character q k v *
      ((if v = minorExponent a b σ then (Equiv.Perm.sign σ : ℤ)
        else 0 : ℤ) : ℂ)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin 4, character q k (a (σ i) * b i)
  rw [character_sum hq]
  change _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * character q k (minorExponent a b σ)
  rw [Finset.sum_eq_single (minorExponent a b σ)]
  · simp [mul_comm]
  · intro v _ hv
    simp [hv]
  · simp

/-- The four centered universal shape representatives in the proof,
in the order S1, S2, A0, A1. They are not physical population masks. -/
@[expose] def fixedLabel (t i : Fin 4) : ZMod 11 :=
  if t = 0 then ![9, 10, 1, 2] i
  else if t = 1 then ![7, 10, 1, 4] i
  else if t = 2 then ![0, 1, 4, 6] i
  else ![1, 2, 3, 5] i

/-- Literal universal integer vectors. All 16 entries are checked from
the same 24-permutation definition in the four small row lemmas. -/
@[expose] def fixedVector (t u : Fin 4) (v : ZMod 11) : ℤ :=
  match t.val, u.val with
  | 0, 0 => ![-2, -1, -2, 5, 0, -1, -1, 0, 5, -2, -1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 0, 1 => ![0, 1, 2, -3, -2, 2, 2, -2, -3, 2, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 0, 2 => ![-4, 1, -2, -1, 2, 2, 2, 2, -1, -2, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 0, 3 => ![-2, 1, 0, -2, 0, 2, 2, 0, -2, 0, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 1, 0 => ![0, 1, 2, -3, -2, 2, 2, -2, -3, 2, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 1, 1 => ![-2, 1, -2, -3, 4, 1, 1, 4, -3, -2, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 1, 2 => ![2, -2, -1, 0, 0, 2, 2, 0, 0, -1, -2]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 1, 3 => ![-4, 1, 0, 0, -2, 3, 3, -2, 0, 0, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 2, 0 => ![-4, 1, -2, -1, 2, 2, 2, 2, -1, -2, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 2, 1 => ![2, -2, -1, 0, 0, 2, 2, 0, 0, -1, -2]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 2, 2 => ![1, 3, 0, 2, 0, -1, -4, 2, -2, 1, -2]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 2, 3 => ![0, 1, 2, 0, 1, -2, 4, -3, -3, 0, 0]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 3, 0 => ![-2, 1, 0, -2, 0, 2, 2, 0, -2, 0, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 3, 1 => ![-4, 1, 0, 0, -2, 3, 3, -2, 0, 0, 1]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 3, 2 => ![0, 1, 2, 0, 1, -2, 4, -3, -3, 0, 0]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | 3, 3 => ![1, 0, -4, 2, 3, 0, -1, 0, -3, 0, 2]
    (⟨v.val, v.val_lt⟩ : Fin 11)
  | _, _ => 0

set_option maxHeartbeats 2000000 in
private theorem fixed_row0 (u : Fin 4) (v : ZMod 11) :
    fixedVector 0 u v = minorBank (fixedLabel 0) (fixedLabel u) v := by
  fin_cases u <;> fin_cases v <;> decide

set_option maxHeartbeats 2000000 in
private theorem fixed_row1 (u : Fin 4) (v : ZMod 11) :
    fixedVector 1 u v = minorBank (fixedLabel 1) (fixedLabel u) v := by
  fin_cases u <;> fin_cases v <;> decide

set_option maxHeartbeats 2000000 in
private theorem fixed_row2 (u : Fin 4) (v : ZMod 11) :
    fixedVector 2 u v = minorBank (fixedLabel 2) (fixedLabel u) v := by
  fin_cases u <;> fin_cases v <;> decide

set_option maxHeartbeats 2000000 in
private theorem fixed_row3 (u : Fin 4) (v : ZMod 11) :
    fixedVector 3 u v = minorBank (fixedLabel 3) (fixedLabel u) v := by
  fin_cases u <;> fin_cases v <;> decide

theorem fixed_vector_eq_bank (t u : Fin 4) (v : ZMod 11) :
    fixedVector t u v = minorBank (fixedLabel t) (fixedLabel u) v := by
  fin_cases t
  · exact fixed_row0 u v
  · exact fixed_row1 u v
  · exact fixed_row2 u v
  · exact fixed_row3 u v

end
end RF.Central11.CoefficientSaturation
