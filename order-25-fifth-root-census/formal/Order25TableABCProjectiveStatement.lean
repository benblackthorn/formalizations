module

public import Order25ProjectiveKernelStatement
public import Order25LabelsSixStatement

/-! State the two projective kernel orders for each representative. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord)

/-- The two projective translation kernel orders on each original table board.
The words are identified only up to an additive constant. -/
@[expose] def printedProjectiveKernelClaim : Prop :=
  ∀ n : Fin 6,
    let k : ℕ := if n = 0 then 25 else 5
    Nat.card {q : ProjectiveWord // Moves (SixTables.member n) q} = k ∧
    Nat.card {q : ProjectiveWord // Moves (fun i j => SixTables.member n j i) q} = k

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
end
