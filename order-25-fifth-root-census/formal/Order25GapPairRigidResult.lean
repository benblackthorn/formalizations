module

public import Order25GapPairRigidQuot

public section

/- Prove the sharp off-Fourier gap of 48, compare the two spectra at all four embeddings and
count 26 ordinary and 13 transpose-extended maximizing classes. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem gap_and_counts :
    IsGreatest values 48 ∧ admissible witness ∧ admissible mate ∧
    signed phase witness = 48 ∧ defect ℝ phase witness = 64 ∧ defect ℝ phase mate = 64 ∧
    defect ℚ phase witness = 16 ∧ defect ℚ phase mate = 40 ∧
    (∀ w : Fˣ, (angular phase witness w).charpoly = (angular phase mate w).charpoly) ∧
    (∀ A : EMatrix, admissible A → (signed phase A = 48 ↔ locus A)) ∧
    Nat.card (Quot GapData.ordinary) = 26 ∧ Nat.card (Quot GapData.extended) = 13 := by
  obtain ⟨best,hw,hm,s,r,r',q,q',spec,att⟩ := before_counts
  exact ⟨best,hw,hm,s,r,r',q,q',spec,att,ordinary_count,extended_count⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts
end
