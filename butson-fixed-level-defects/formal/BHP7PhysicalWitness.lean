module

public import BHP7PhysicalStatement
import BHP7PhysicalSolution

noncomputable section

namespace BHP7Printed.Witness
open BHP7Quadratic (product realHadamard marked)

public theorem dyadic_one :
    ∃ K : Matrix (Fin (2^1)) (Fin (2^1)) ℝ,
      realHadamard K ∧ BHP3Printed.BH (product K) 8 ∧
      IsLeast (BHP3Printed.levels (product K)) 8 ∧
      marked Complex.ofRealHom (product K) (0,0) = 27 ∧
      marked (Rat.castHom ℂ) (product K) (0,0) = 15 := by
  obtain ⟨K, hK, hb, h⟩ := physical_levels.2 1
  have actual : atMark 8 K (0,0) := BHP7Printed.solution.1 (2^1) (by decide) K hK
  refine ⟨K, hK, hb, actual.1, ?_, ?_⟩
  · exact h.2.2.1.trans (by decide)
  · exact h.2.2.2.1.trans (by decide)

end BHP7Printed.Witness
