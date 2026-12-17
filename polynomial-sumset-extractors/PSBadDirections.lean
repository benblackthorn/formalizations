module

public import PSDirectionData

/-! Simultaneous bias along independent directions. -/

public section
namespace PolynomialSums

/-- For a fixed list of directions independent modulo the space, the completion
bound contributes the failure exponent `q` once per direction. -/
theorem independent_bad_of_lists
    (complete : ∀ d : ℕ, 1 ≤ d → CompletionTail d) (lists : DirectionListTail) :
    IndependentBadTail := by
  intro d hd
  obtain ⟨C, hC, tail⟩ := complete d hd
  refine ⟨C, hC, ?_⟩
  intro n t h b q hb hq
  exact lists n t d h b q hd (tail t b q hb hq)

end PolynomialSums
