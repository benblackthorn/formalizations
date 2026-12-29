module

public import Order25GapPairDefect
public import Order25GapPairOff
public import Order25GapPairPhysical
import Order25LinesEntries

public section

/- Both matrices belong to the domain and their angular polynomials exclude the Fourier case.
-/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

open LegendrePairs.Order25.Lines (tone tone_sub)
open scoped ComplexConjugate

/-- Evaluate each exponent with the same character χ. -/
@[expose]
def entries (χ : F → ℂ) (A : EMatrix) : Square := fun i j => χ (A i j)

/-- Impose the given matrix and translation tests and exclude the primary Fourier polynomial. -/
def domain (χ : F → ℂ) (B R C : EMatrix → Prop) (A : EMatrix) : Prop :=
  B A ∧ (R A ∨ C A) ∧ (angular χ A 1).charpoly ≠ fourier

/-- Evaluation at the primary root gives fifth roots of unity and row Gram matrix 25I. -/
@[expose]
def physicalB (A : EMatrix) := butson (entries phase A)
/-- The projective rows of the evaluated matrix admit a nonconstant coordinate multiplier. -/
@[expose]
def physicalR (A : EMatrix) := translates (entries phase A)
/-- The projective columns of the evaluated matrix admit a nonconstant coordinate multiplier. -/
def physicalC (A : EMatrix) := translates (turn (entries phase A))

theorem positive_domain (A : EMatrix) :
    domain phase physicalB physicalR physicalC A ↔ GapData.domain A := by
  unfold domain
  rw [positive_angle]; rfl

theorem table (b : Bool) : entries phase (digit b) = board b 1 := by
  funext i j
  change phase (digit b i j) = phase (1 * digit b i j)
  rw [one_mul]

theorem physical_column (A : EMatrix) : physicalC A ↔ physicalR (GapData.transposed A) :=
  Iff.rfl

theorem actual_row (b : Bool) : physicalB (digit b) ∧ physicalR (digit b) := by
  unfold physicalB physicalR
  rw [table]
  exact (input b 1 (by decide)).1

theorem original_gram (b : Bool) (i r : Axis) :
    (∑ j, phase (digit b i j - digit b r j)) = if i=r then 25 else 0 := by
  have law (j : Axis) : phase (digit b i j - digit b r j) =
      entries phase (digit b) i j * conj (entries phase (digit b) r j) :=
    tone_sub _ _
  simp only [law]
  exact (actual_row b).1.2 i r

theorem original_shift (b : Bool) :
    (∃ j k : Axis, j.1 ≠ k.1) ∧ ∀ i j : Axis, digit b (rise i) j = digit b i j + j.1 := by
  refine ⟨⟨(1,0),(0,0),(by decide)⟩,?_⟩
  intro i j
  change (i.2+1)*j.1 + j.2*port j.1 i.1 + tilt b * offset i.1 j.1 =
    i.2*j.1 + j.2*port j.1 i.1 + tilt b * offset i.1 j.1 + j.1
  ring

theorem actual_domains :
    domain phase physicalB physicalR physicalC witness ∧
    domain phase physicalB physicalR physicalC mate := by
  have w : physicalB witness ∧ physicalR witness := by
    rw [← witness_slots]
    exact actual_row true
  have m : physicalB mate ∧ physicalR mate := by
    rw [← mate_slots]
    exact actual_row false
  exact ⟨⟨w.1,Or.inl w.2,witness_out⟩,⟨m.1,Or.inl m.2,mate_out⟩⟩

theorem fixed_slots :
    domain phase physicalB physicalR physicalC witness ∧
    domain phase physicalB physicalR physicalC mate ∧ pairValues phase :=
  ⟨actual_domains.1,actual_domains.2,named_values⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
