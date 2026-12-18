module

public import ConductorDescent.Interval.PentadCheck

/-!
# Fifth inventories opposite ⟨14,1,1,1,1⟩
-/

public section

namespace ConductorDescent.Interval.Pentad

private theorem case0 : test ⟨14,1,1,1,1⟩ ⟨14,1,1,1,1⟩ = true := by
  decide +kernel

private theorem case1 : test ⟨14,1,1,1,1⟩ ⟨7,8,1,1,1⟩ = true := by
  decide +kernel

private theorem case2 : test ⟨14,1,1,1,1⟩ ⟨7,1,8,1,1⟩ = true := by
  decide +kernel

private theorem case3 : test ⟨14,1,1,1,1⟩ ⟨7,1,1,8,1⟩ = true := by
  decide +kernel

private theorem case4 : test ⟨14,1,1,1,1⟩ ⟨7,1,1,1,8⟩ = true := by
  decide +kernel

private theorem case5 : test ⟨14,1,1,1,1⟩ ⟨0,15,1,1,1⟩ = true := by
  decide +kernel

private theorem case6 : test ⟨14,1,1,1,1⟩ ⟨0,1,15,1,1⟩ = true := by
  decide +kernel

private theorem case7 : test ⟨14,1,1,1,1⟩ ⟨0,1,1,15,1⟩ = true := by
  decide +kernel

private theorem case8 : test ⟨14,1,1,1,1⟩ ⟨0,1,1,1,15⟩ = true := by
  decide +kernel

private theorem case9 : test ⟨14,1,1,1,1⟩ ⟨0,8,8,1,1⟩ = true := by
  decide +kernel

private theorem case10 : test ⟨14,1,1,1,1⟩ ⟨0,8,1,8,1⟩ = true := by
  decide +kernel

private theorem case11 : test ⟨14,1,1,1,1⟩ ⟨0,8,1,1,8⟩ = true := by
  decide +kernel

private theorem case12 : test ⟨14,1,1,1,1⟩ ⟨0,1,8,8,1⟩ = true := by
  decide +kernel

private theorem case13 : test ⟨14,1,1,1,1⟩ ⟨0,1,8,1,8⟩ = true := by
  decide +kernel

private theorem case14 : test ⟨14,1,1,1,1⟩ ⟨0,1,1,8,8⟩ = true := by
  decide +kernel

private theorem case15 : test ⟨14,1,1,1,1⟩ ⟨10,2,2,2,2⟩ = true := by
  decide +kernel

private theorem case16 : test ⟨14,1,1,1,1⟩ ⟨3,9,2,2,2⟩ = true := by
  decide +kernel

private theorem case17 : test ⟨14,1,1,1,1⟩ ⟨3,2,9,2,2⟩ = true := by
  decide +kernel

private theorem case18 : test ⟨14,1,1,1,1⟩ ⟨3,2,2,9,2⟩ = true := by
  decide +kernel

private theorem case19 : test ⟨14,1,1,1,1⟩ ⟨3,2,2,2,9⟩ = true := by
  decide +kernel

theorem checked0 : Done ⟨14,1,1,1,1⟩ := by
  intro q h
  simp only [others,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19

end ConductorDescent.Interval.Pentad
