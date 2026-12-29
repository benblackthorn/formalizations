module

public import RFT31IncidenceFlags
import Mathlib.Data.Fin.SuccPred

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

theorem pull_flag {u : ℕ} (f : Fin m → Fin u) (hf : Function.Injective f)
    (a : Option (Fin u)) : ∃ b : Option (Fin m), ∀ j, flag a (f j) = flag b j := by
  by_cases h : ∃ i, a = some (f i)
  · obtain ⟨i, rfl⟩ := h
    exact ⟨some i, fun j => by simp [flag, hf.eq_iff]⟩
  · refine ⟨none, ?_⟩
    intro j
    have hne : a ≠ some (f j) := fun he => h ⟨j, he⟩
    simp [flag, hne]

theorem delete_preserves (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hd : ∀ i, directed (A i)) (i j : Fin (m + 1)) :
    ∀ k, directed (A.submatrix i.succAbove j.succAbove k) := by
  intro k
  obtain ⟨a, b, h⟩ := hd (i.succAbove k)
  have hj : Function.Injective j.succAbove := Fin.succAbove_right_injective
  obtain ⟨p, hp⟩ := pull_flag _ hj a
  obtain ⟨q, hq⟩ := pull_flag _ hj b
  refine ⟨p, q, ?_⟩
  funext t
  change A (i.succAbove k) (j.succAbove t) = flag p t - flag q t
  rw [h, arrow, Pi.sub_apply, hp, hq]

theorem row_choice {v : Fin m → ℤ} (h : directed v) :
    (∑ j, v j) = 0 ∨ (∃ j, |v j| ≤ 1 ∧ ∀ k, k ≠ j → v k = 0) := by
  obtain ⟨a, c, rfl⟩ := h
  cases a with
  | none =>
    cases c with
    | none => left; simp [arrow]
    | some j =>
      right
      exact ⟨j, by simp [arrow, flag], fun k hk => by simp [arrow, flag, Ne.symm hk]⟩
  | some i =>
    cases c with
    | none =>
      right
      exact ⟨i, by simp [arrow, flag], fun k hk => by simp [arrow, flag, Ne.symm hk]⟩
    | some j =>
      left
      simpa [probe] using probe_arrow (some i) (some j) (fun _ => 1)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
