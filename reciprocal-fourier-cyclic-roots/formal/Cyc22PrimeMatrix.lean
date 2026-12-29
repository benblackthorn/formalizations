module

public import Cyc22PrimeBalanced
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

/-- Physical prime coordinates. Output r is the row, input x the column. -/
@[expose] def primeMatrix (w : ℂ) (D S : Finset F) : Matrix (↥D) (↥S) ℂ :=
  fun r x => w ^ (r.val.val * x.val.val)

theorem prime_matrix_rank {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (D S : Finset F) (hc : D.card = S.card) :
    (primeMatrix w D S).rank = D.card := by
  let e : (Fin D.card ⊕ Fin 0) ≃ ↥D := Fintype.equivOfCardEq (by simp)
  let x (k : ℕ) := if h : k < D.card then (e (Sum.inl ⟨k,h⟩)).val.val else 0
  let v (j : ↥S) := j.val.val
  let l (_ : ↥S) := (0 : ℕ)
  have hx : Function.Injective (fun i : Fin D.card => w ^ x i.val) := by
    intro i j h
    simp only [x,dite_eq_left i.isLt,dite_eq_left j.isLt] at h
    have he : e (Sum.inl i) = e (Sum.inl j) := by
      apply Subtype.ext
      apply ZMod.val_injective 11
      exact hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
    exact Sum.inl.inj (e.injective he)
  have hy : Function.Injective (fun _ : Fin 0 => w ^ (0 : ℕ)) := by
    intro i
    exact Fin.elim0 i
  have hS : Covered v l S 0 := fun r hr => ⟨⟨r,hr⟩,rfl,rfl⟩
  have hE : Covered v l ∅ 1 := fun _ hr => (Finset.notMem_empty _ hr).elim
  have h := balanced_raw (v := v) (l := l) (D := S) (E := ∅)
    hw x (fun _ => 0) hx hy (by simp [hc]) (by simp [hc]) (by simp [hc]) hS hE
  have hr :
      raw D.card 0 (fun i => w ^ x i) (fun _ => w ^ (0 : ℕ)) v (fun j => (-1)^l j) =
        (primeMatrix w D S).submatrix e (Equiv.refl ↥S) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl k =>
      change (w ^ x k.val) ^ v j = w ^ ((e (Sum.inl k)).val.val * j.val.val)
      rw [show x k.val = (e (Sum.inl k)).val.val from dite_eq_left k.isLt,pow_mul]
    | inr k => exact Fin.elim0 k
  rw [hr,Matrix.rank_submatrix,Nat.add_zero] at h
  exact h

theorem prime_matrix_injective {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (D S : Finset F) (hc : D.card = S.card) :
    Function.Injective (primeMatrix w D S).mulVec := by
  classical
  let e : ↥S ≃ ↥D := Fintype.equivOfCardEq (by simp [hc])
  let B := (primeMatrix w D S).submatrix e (Equiv.refl ↥S)
  have hr : B.rank = Fintype.card ↥S := by
    unfold B
    rw [Matrix.rank_submatrix,prime_matrix_rank hw D S hc,hc,Fintype.card_coe]
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr))
  intro x y h
  apply hi
  funext i
  exact congrFun h (e i)

end

end Legendre.Kary.Signed.C22PrimeNewton
