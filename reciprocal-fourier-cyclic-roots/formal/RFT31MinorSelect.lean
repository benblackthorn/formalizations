module

public import RFT31IncidenceRows
public import Mathlib.LinearAlgebra.Matrix.Adjugate

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

/-- Replacing row k pairs the new vector with column k of the adjugate. -/
theorem replace_det (A : Matrix (Fin m) (Fin m) ℤ) (k : Fin m) (v : Fin m → ℤ) :
    (A.updateRow k v).det = probe v (fun j => A.adjugate j k) := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  change (∑ j, A.adjugate j k * v j) = ∑ j, v j * A.adjugate j k
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem replace_preserving (A : Matrix (Fin m) (Fin m) ℤ) (ha : A.det ≠ 0)
    (hs : separates R) (k : Fin m) : ∃ i, (A.updateRow k (R i)).det ≠ 0 := by
  let b (j : Fin m) := A.adjugate j k
  have he : probe (A k) b = A.det := by
    change probe (A k) (fun j => A.adjugate j k) = A.det
    rw [← replace_det, Matrix.updateRow_eq_self]
  by_contra hbad
  have hz (i : ι) : probe (R i) b = 0 := by
    by_contra hh
    exact hbad ⟨i, by rw [replace_det]; exact hh⟩
  have hb : ∀ j, b j = 0 := hs b hz
  apply ha
  rw [← he]
  exact Finset.sum_eq_zero fun j _ => by rw [hb j, mul_zero]

/-- Previously installed rows are unchanged. No ordering of the input
constraint set, or rational scalar-extension result, is needed. -/
theorem install (hs : separates R) (s : Finset (Fin m)) :
    ∃ A : Matrix (Fin m) (Fin m) ℤ, A.det ≠ 0 ∧ ∀ j ∈ s, ∃ i, A j = R i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by rw [Matrix.det_one]; exact one_ne_zero, by simp⟩
  | insert k s hk ih =>
    obtain ⟨A, ha, hh⟩ := ih
    obtain ⟨i, hi⟩ := replace_preserving A ha hs k
    refine ⟨A.updateRow k (R i), hi, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with he | hm
    · subst j
      exact ⟨i, Matrix.updateRow_self⟩
    · have hne : j ≠ k := by
        intro he
        exact hk (he ▸ hm)
      rw [Matrix.updateRow_ne hne]
      exact hh j hm

theorem genuine_minor (hs : separates R) :
    ∃ A : Matrix (Fin m) (Fin m) ℤ, A.det ≠ 0 ∧ ∀ j, ∃ i, A j = R i := by
  obtain ⟨A, ha, hh⟩ := install hs Finset.univ
  exact ⟨A, ha, fun j => hh j (Finset.mem_univ j)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
