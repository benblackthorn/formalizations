module

public import Order25PrintedProfileOrbitData
public import Order25GapPairLiteralStatement
public import Mathlib.Data.Fin.VecNotation

/-! State the maximum dephased real defect in each profile. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open GapPair.Projected.FourierRigidity (printedProfile)

/-- Dephased real defect on the ten original profile rows: all offsets,
the actual zero offset, and the same maximum on the ordinary panel class
closure. Neither transposition nor an unmarked defect is substituted. -/
@[expose] def printedRealMaxClaim : Prop :=
  let π : Fin 10 → Directions := printedProfile
  let board (i : Fin 10) (D : GapData.PhaseTable) : GapData.EMatrix :=
    fun u v => u.2*v.1 + D (u.1,v.1) + v.2*π i v.1 u.1
  let ceiling : Fin 10 → ℕ := ![96,64,40,36,32,32,32,28,32,32]
  ∀ i : Fin 10,
    (∀ D : GapData.PhaseTable, GapData.defect ℝ (board i D) ≤ ceiling i) ∧
    GapData.defect ℝ (board i 0) = ceiling i ∧
    IsGreatest {d : ℕ | ∃ A : GapData.EMatrix,
      (∃ D : GapData.PhaseTable, GapData.ordinaryEquiv (board i D) A) ∧
      GapData.defect ℝ A = d} (ceiling i)

end LegendrePairs.Order25.FifthCensus.ProfileData
end
