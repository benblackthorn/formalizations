module

public import ConductorDescent.Interval.DyadicTest

/-!
# Bisections opposite the triple (0,1,1)
-/

public section

namespace ConductorDescent.Interval.Dyadic

private theorem test0 : checked (0,1,1)
    [(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(3,3)] = true := by
  decide +kernel

private theorem test1 : checked (0,1,1)
    [(0,4),(1,4),(2,4),(3,4),(4,4)] = true := by
  decide +kernel

private theorem test2 : checked (0,1,1)
    [(0,5),(1,5),(2,5),(3,5)] = true := by
  decide +kernel

private theorem test3 : checked (0,1,1)
    [(4,5),(5,5)] = true := by
  decide +kernel

private theorem test4 : checked (0,1,1)
    [(0,6),(1,6),(2,6),(3,6)] = true := by
  decide +kernel

private theorem test5 : checked (0,1,1)
    [(4,6)] = true := by
  decide +kernel

private theorem test6 : checked (0,1,1)
    [(5,6),(6,6)] = true := by
  decide +kernel

theorem checked011 : Done (0,1,1) := by
  intro b h
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6

end ConductorDescent.Interval.Dyadic
