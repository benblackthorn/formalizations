module

public import Order25FifthCensusStatement

/-! State the normalization of unit gains with fixed permutations. -/

public section

namespace LegendrePairs.Order25.FifthCensus

/-- Normalize the original row and column gains with one common scalar,
then compare the two existence statements at the same ordered permutations. -/
@[expose] def printedUnitGainNormalizationClaim : Prop :=
  ∀ (H K : Square) (r c : Equiv.Perm Axis), butson H → butson K →
    (∀ a b : Axis → ℂ, unitGain a → unitGain b →
      (∀ i j, K i j = H (r i) (c j) * a i * b j) →
      (∀ i j, (a i * b j) ^ 5 = 1) ∧
      ∃ z : ℂ, z ≠ 0 ∧
        (∀ i, (a i * z) ^ 5 = 1) ∧ (∀ j, (b j / z) ^ 5 = 1) ∧
        ∀ i j, K i j = H (r i) (c j) * (a i * z) * (b j / z)) ∧
    ((∃ a b : Axis → ℂ, unitGain a ∧ unitGain b ∧
        ∀ i j, K i j = H (r i) (c j) * a i * b j) ↔
      (∃ a b : Axis → ℂ, (∀ i, a i ^ 5 = 1) ∧
        (∀ j, b j ^ 5 = 1) ∧
        ∀ i j, K i j = H (r i) (c j) * a i * b j))

end LegendrePairs.Order25.FifthCensus
end
