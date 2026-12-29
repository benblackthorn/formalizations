module

public import BHMinimalityStatement

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (hadamard)
open scoped ComplexConjugate

private theorem coefficients {a c : ℂ} (r : Fin 4 → ℂ)
    (h : ∀ j, r j = a ∨ r j = -a ∨ r j = a * c ∨ r j = -(a * c)) :
    ∃ L M : Fin 4 → ℚ, ∀ j, r j = a * ((L j : ℂ) + c * (M j : ℂ)) := by
  have digit (j : Fin 4) : ∃ l m : ℚ, r j = a * ((l : ℂ) + c * (m : ℂ)) := by
    rcases h j with h | h | h | h
    · exact ⟨1, 0, by simp [h]⟩
    · exact ⟨-1, 0, by simp [h]⟩
    · exact ⟨0, 1, by simp [h]⟩
    · exact ⟨0, -1, by simp [h]⟩
  choose L M e using digit
  exact ⟨L, M, e⟩

theorem row_form : fourRows := by
  intro c hc i k _
  let r (j : Fin 4) := family c i j * conj (family c k j)
  by_cases even : k = 0 ∨ k = 2
  · have h (j : Fin 4) : r j = 1 ∨ r j = -1 ∨ r j = 1 * c ∨ r j = -(1 * c) := by
      rcases even with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [r, family]
    obtain ⟨L, M, e⟩ := coefficients r h
    exact ⟨1, L, M, one_ne_zero, e⟩
  · have odd : k = 1 ∨ k = 3 := by fin_cases k <;> simp_all
    have rev : conj c * c = 1 := (mul_comm _ _).trans hc
    have h (j : Fin 4) : r j = conj c ∨ r j = -conj c ∨
        r j = conj c * c ∨ r j = -(conj c * c) := by
      rcases odd with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [r, family, hc, rev]
    obtain ⟨L, M, e⟩ := coefficients r h
    exact ⟨conj c, L, M, right_ne_zero_of_mul_eq_one hc, e⟩

theorem family_hadamard {c : ℂ} (hc : c * conj c = 1) : hadamard (family c) := by
  have unit (i j : Fin 4) : family c i j * conj (family c i j) = 1 := by
    fin_cases i <;> fin_cases j <;> simp [family, hc]
  refine ⟨unit, fun i => by simp [unit], ?_⟩
  intro i k ne
  fin_cases i <;> fin_cases k <;> first | exact False.elim (ne rfl) |
    simp [Fin.sum_univ_four, family, hc]

end BHMinimality
end
