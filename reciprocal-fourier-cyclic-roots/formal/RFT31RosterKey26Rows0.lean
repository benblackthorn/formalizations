module

public import RFT31RosterKey26Statement

public section

namespace RFT31.OriginalTernaryPremises.LiteralRoster

theorem checked00 : RawReader (0 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked01 : RawReader (1 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked02 : RawReader (2 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked03 : RawReader (3 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked04 : RawReader (4 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked05 : RawReader (5 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked06 : RawReader (6 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem checked07 : RawReader (7 : Fin 32) := by
  refine ⟨rfl, ?_⟩
  intro b j
  cases b <;> fin_cases j <;> exact ⟨rfl, rfl⟩

end RFT31.OriginalTernaryPremises.LiteralRoster
