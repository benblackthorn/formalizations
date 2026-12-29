module

public import Order25GapPairLiteralStatement
public import Order25LabelsSixStatement

public section

/- State the Fourier-spectrum classification and the sharp defect gap of 80 for BH(25,5)
matrices with a row or column translation. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Spectra

open GapData (EMatrix isButson hasRowTranslation hasColumnTranslation
  transposed angular fourier ordinaryEquiv defect signed)
open SixTables (member)

/-- A fifth-root Hadamard table with a nonzero translation on at least one side. -/
@[expose]
def scope (A : EMatrix) : Prop :=
  isButson A ∧ (hasRowTranslation A ∨ hasColumnTranslation A)

/-- A census table whose primary Berezin characteristic polynomial equals the Fourier polynomial. -/
@[expose]
def spectral (A : EMatrix) : Prop := scope A ∧ (angular A 1).charpoly = fourier
/-- A census table whose real defect exceeds its rational defect by 80. -/
@[expose]
def best (A : EMatrix) : Prop := scope A ∧ signed A = 80

/-- Ordinary equivalence of the exponent tables up to an optional transpose. -/
@[expose]
def join (A B : EMatrix) : Prop := ordinaryEquiv A B ∨ ordinaryEquiv (transposed A) B

/-- Number of classes for the relation restricted to tables satisfying the predicate. -/
@[expose]
def count (P : EMatrix → Prop) (R : EMatrix → EMatrix → Prop) : ℕ :=
  Nat.card (Quot (fun a b : {A : EMatrix // P A} => R a.val b.val))

/-- All signed differences of real and rational defects in the census. -/
@[expose]
def gaps : Set ℤ := {z | ∃ A : EMatrix, scope A ∧ signed A=z}
/-- Rational defect in each of the six rows of the Fourier spectrum table, indexed from zero. -/
@[expose]
def rationalAt (n : Fin 6) : ℕ := if n=0 then 96 else if n=5 then 20 else 16
/-- The four middle representatives attain the largest defect difference. -/
abbrev wins (n : Fin 6) : Prop := n=1 ∨ n=2 ∨ n=3 ∨ n=4
/-- Adjoining transpose identifies the two single-cubic rows and leaves the other rows separate. -/
abbrev merge (n m : Fin 6) : Prop := n=m ∨ (n=3 ∧ m=4) ∨ (n=4 ∧ m=3)

/-- The six Fourier spectrum classes, their defects and the sharp gap with both class counts. -/
@[expose]
def claim : Prop :=
  count spectral ordinaryEquiv = 6 ∧
  (∀ A : EMatrix, scope A → ((angular A 1).charpoly = fourier ↔
       ∃ n : Fin 6, ordinaryEquiv A (member n))) ∧
  (∀ n : Fin 6, spectral (member n) ∧
      defect ℝ (member n) = 96 ∧ defect ℚ (member n) = rationalAt n) ∧
  (∀ A : EMatrix, scope A → ∀ n : Fin 6, ordinaryEquiv A (member n) →
      defect ℝ A = 96 ∧ defect ℚ A = rationalAt n) ∧
  IsGreatest gaps 80 ∧
  count best ordinaryEquiv = 4 ∧
  count spectral join = 5 ∧ count best join = 3 ∧
  (∀ A : EMatrix, scope A → (signed A = 80 ↔
       ∃ n : Fin 6, wins n ∧ ordinaryEquiv A (member n))) ∧
  ∀ n m : Fin 6, (ordinaryEquiv (member n) (member m) ↔ n=m) ∧
    (join (member n) (member m) ↔ merge n m)

end LegendrePairs.Order25.FifthCensus.Spectra
end
