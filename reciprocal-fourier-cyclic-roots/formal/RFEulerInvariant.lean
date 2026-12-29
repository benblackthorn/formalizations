module

public import RFLossConservation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Euler

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

/-- Forms span the full dual; distinctness is of hyperplanes, not
of chosen normalizations. -/
abbrev Essential (L : I → Dual ℂ E) : Prop := rows L Finset.univ = ⊤

/-- Distinct labels define distinct hyperplanes. -/
abbrev Distinct (L : I → Dual ℂ E) : Prop :=
  Function.Injective (fun i => LinearMap.ker (L i))

/-- Inclusion-exclusion in projective space. The intersection for
J has Euler characteristic n minus its row rank, including zero
when the projective intersection is empty. -/
noncomputable abbrev projectiveEuler (L : I → Dual ℂ E) : ℤ :=
  ∑ J : Finset I, (-1 : ℤ) ^ J.card * ((finrank ℂ E : ℤ) - finrank ℂ (rows L J))

/-- Projective Euler characteristic with the sign of the projective dimension. -/
noncomputable abbrev beta (L : I → Dual ℂ E) : ℤ :=
  (-1 : ℤ) ^ (finrank ℂ E - 1) * projectiveEuler L

/-- A genuine decone and the result on every such decone. If even
the ambient projective space is empty its length is zero. -/
abbrev CriticalLength (L : I → Dual ℂ E) (w : I → ℂ) (c : ℤ) : Prop :=
  (Nonempty (Patch L) ∨ (finrank ℂ E = 0 ∧ c = 0)) ∧
  ∀ P : Patch L, Module.Finite ℂ (P.Scheme w) ∧ (finrank ℂ (P.Scheme w) : ℤ) = c

/-- The only literature premise in the numerical specialization:
Varchenko, Lemma 2.8 after deconing, for an already finite scheme.
The weight argument is unbalanced; it need not have simple zeros. -/
abbrev VarchenkoUnbalancedInput (L : I → Dual ℂ E) : Prop :=
  Essential L → Distinct L → (∀ i, L i ≠ 0) →
    ∀ η : I → ℂ, (∀ i, η i ≠ 0) → (∑ i, η i) = 0 → (∀ R, ¬ Active L η R) →
      ∀ P : Patch L, Module.Finite ℂ (P.Scheme η) → (finrank ℂ (P.Scheme η) : ℤ) = beta L

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Euler
