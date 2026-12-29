module

public import Order25TableABCProjectiveStatement
import Order25TableABCProjectiveKernels

/-! Verify the orders of the projective translation kernels for the six matrices. -/

public section
namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open GapPair.Projected.FourierRigidity (table_abc_indexed_row)
open GapPair.Projected.FourierRigidity.TableProjective
  (Moves ProjectiveWord movesEquiv table_abc_projective_kernel_cards)

theorem printedProjectiveKernels : printedProjectiveKernelClaim :=
  table_abc_projective_kernel_cards

/-- The zero and original row-cubic boards test both shores on the same labels. -/
theorem printedProjectiveKernels_literal :
    (Nat.card {q : ProjectiveWord // Moves (SixTables.member 0) q} = 25 ∧
      Nat.card {q : ProjectiveWord // Moves (fun i j => SixTables.member 0 j i) q} = 25) ∧
    (Nat.card {q : ProjectiveWord // Moves (SixTables.member 3) q} = 5 ∧
      Nat.card {q : ProjectiveWord // Moves (fun i j => SixTables.member 3 j i) q} = 5) :=
  ⟨printedProjectiveKernels (0 : Fin 6), table_abc_projective_kernel_cards (3 : Fin 6)⟩

/-- For the representative 000 the projective row translation kernel has order 25. -/
theorem unquotiented_projective_orders_refuted :
    ¬ (∀ n : Fin 6,
      let k : ℕ := if n = 0 then 125 else 25
      Nat.card {q : ProjectiveWord // Moves (SixTables.member n) q} = k ∧
      Nat.card {q : ProjectiveWord // Moves (fun i j => SixTables.member n j i) q} = k) := by
  intro wrong
  have actual : Nat.card {q : ProjectiveWord // Moves (SixTables.member 0) q} = 25 := by
    refine (Nat.card_congr (movesEquiv (SixTables.member (0 : Fin 6)))).trans ?_
    exact (table_abc_indexed_row (0 : Fin 6)).2.1
  have impossible : (25 : ℕ) = 125 := actual.symm.trans (wrong (0 : Fin 6)).1
  exact (by decide : (25 : ℕ) ≠ 125) impossible

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
end
