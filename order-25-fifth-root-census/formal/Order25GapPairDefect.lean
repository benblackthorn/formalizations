module

public import Order25GapPairAngular
public import Order25GapPairMarks
public import Order25GapPairBucket
import Order25GapPairRanks
import Order25GapPairMate
import Order25GapPairWitness
import Order25LinesEntries

public section

/- Use algebraMap on coefficients and their differences in the defect calculation for the two
digit arrays. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

open LegendrePairs.Order25.Lines (tone tone_sub)
open scoped ComplexConjugate

export LegendrePairs.Order25.FifthCensus.GapData (Motion)

/-- The character-weighted sum of velocity differences for rows i and r. -/
@[expose]
def residual {K : Type} [Field K] [Algebra K ℂ]
    (χ : F → ℂ) (A : EMatrix) (X : Motion K) (i r : Axis) : ℂ :=
  ∑ j : Axis, χ (A i j - A r j) * algebraMap K ℂ (X i j - X r j)

/-- Velocities solving all distinct row equations with the row and column at c fixed. -/
@[expose]
def velocities (K : Type) [Field K] [Algebra K ℂ]
    (χ : F → ℂ) (A : EMatrix) (c : Axis) : Set (Motion K) :=
  {X | (∀ i r : Axis, i ≠ r → residual χ A X i r = 0) ∧
    (∀ j : Axis, X c j = 0) ∧ (∀ i : Axis, X i c = 0)}

/-- Dimension over K of the dephased solutions for the given character. -/
@[expose]
def defect (K : Type) [Field K] [Algebra K ℂ] (χ : F → ℂ) (A : EMatrix) : ℕ :=
  Module.finrank K (Submodule.span K (velocities K χ A (0,0)))

/-- The difference between the dephased real and rational dimensions for χ. -/
@[expose]
def signed (χ : F → ℂ) (A : EMatrix) : ℤ :=
  (defect ℝ χ A : ℤ) - (defect ℚ χ A : ℤ)

section
variable (K : Type) [Field K] [Algebra K ℂ]

/-- The marked tangent space of either example expressed as functions of two sites. -/
@[expose]
def lifted (b : Bool) (c : Axis) : Submodule K (Motion K) where
  carrier := {X | Matrix.of X ∈ marked (algebraMap K ℂ) (board b 1) c c}
  zero_mem' := (marked (algebraMap K ℂ) (board b 1) c c).zero_mem
  add_mem' := by
    intro X Y hx hy
    exact (marked (algebraMap K ℂ) (board b 1) c c).add_mem hx hy
  smul_mem' := by
    intro t X hx
    exact (marked (algebraMap K ℂ) (board b 1) c c).smul_mem t hx

/-- Identify dephased velocity functions with their matrices, preserving the scalar field. -/
def matrixView (b : Bool) (c : Axis) :
    ↥(lifted K b c) ≃ₗ[K] ↥(marked (algebraMap K ℂ) (board b 1) c c) where
  toFun X := ⟨Matrix.of X.val,X.property⟩
  invFun Y := ⟨fun i j => Y.val i j,Y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem literal_rows (b : Bool) (X : Motion K) (i r : Axis) :
    residual phase (digit b) X i r =
      rowValue (algebraMap K ℂ) (board b 1) (Matrix.of X) i r := by
  unfold residual rowValue
  refine Finset.sum_congr rfl fun j _ => ?_
  change tone (digit b i j - digit b r j) * algebraMap K ℂ (X i j - X r j) =
    tone (1*digit b i j) * conj (tone (1*digit b r j)) *
      (algebraMap K ℂ (X i j) - algebraMap K ℂ (X r j))
  rw [one_mul,one_mul,tone_sub,map_sub]

theorem literal_space (b : Bool) (c : Axis) :
    velocities K phase (digit b) c = (lifted K b c : Set (Motion K)) := by
  apply Set.ext
  intro X
  constructor
  · rintro ⟨h,hr,hc⟩
    refine ⟨?_,hc,hr⟩
    intro i r n
    exact (literal_rows K b X i r).symm.trans (h i r n)
  · rintro ⟨h,hc,hr⟩
    exact ⟨fun i r n => (literal_rows K b X i r).trans (h i r n),hr,hc⟩

theorem at_origin (b : Bool) :
    defect K phase (digit b) = markDim (algebraMap K ℂ) (board b 1) origin origin := by
  rw [defect,literal_space,Submodule.span_eq,mark_read]
  exact (matrixView K b origin).finrank_eq

end

/-- The two real defects, two rational defects, signed difference and angular polynomial
comparisons for all four nonzero indices. -/
@[expose]
def pairValues (χ : F → ℂ) : Prop :=
  signed χ witness = 48 ∧ defect ℝ χ witness = 64 ∧ defect ℝ χ mate = 64 ∧
  defect ℚ χ witness = 16 ∧ defect ℚ χ mate = 40 ∧
  (∀ w : Fˣ, (angular χ witness w).charpoly = (angular χ mate w).charpoly)

theorem named_values : pairValues phase := by
  have wR : defect ℝ phase witness = 64 := by
    rw [← witness_slots,at_origin]
    exact mark_real true origin origin
  have mR : defect ℝ phase mate = 64 := by
    rw [← mate_slots,at_origin]
    exact mark_real false origin origin
  have wQ : defect ℚ phase witness = 16 := by
    rw [← witness_slots,at_origin]
    exact tilted_mark origin origin
  have mQ : defect ℚ phase mate = 40 := by
    rw [← mate_slots,at_origin]
    exact Flat.flat_mark origin origin
  refine ⟨?_,wR,mR,wQ,mQ,named_match⟩
  rw [signed,wR,wQ]; decide

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
