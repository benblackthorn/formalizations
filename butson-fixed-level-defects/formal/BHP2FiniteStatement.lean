module

public import BHT11LevelsStatement
public import BHT1TensorStatement
public import Mathlib.Analysis.Real.Sqrt

public section

noncomputable section
namespace BHP2Finite.Printed
open Filter
open scoped Topology
open BHT11Amplify (full rational hadamard)
open BHT11Levels (attainable)
open BHT1TensorStatement (joint cyclic)

/-- The same physical board supplies the level, the two closed phase groups
    and the ordered rational/real defect ratio. -/
@[expose] def realized (k : ℕ) (x : ℝ) : Prop :=
  ∃ (I : Type) (f : Fintype I) (d : DecidableEq I) (_ne : Nonempty I) (A : Matrix I I ℂ),
    letI := f
    letI := d
    let G := joint k A
    let C := cyclic k A G
    (∀ i j, A i j ^ k = 1) ∧ hadamard A ∧ IsLeast (attainable A) k ∧
      Finite ↥G ∧ Finite ↥C ∧
      x = (rational A : ℝ) / (full Complex.ofRealHom A : ℝ)

/-- The sequence may change with the level; each term may change order and seed. -/
@[expose] def atMultiples (m : ℕ) : Prop :=
  ∀ (k : ℕ) [NeZero k], m ∣ k →
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧ ∀ n, realized k (x n)

/-- The unit criterion of Proposition 2 and its prime and level-nine consequences. -/
@[expose] def claim : Prop :=
  (∀ (m : ℕ) [NeZero m] (u : (ZMod m)ˣ),
    (Nat.gcd ((u : ZMod m).val - 1) m : ℝ) < Real.sqrt (m : ℝ) →
    Nat.gcd ((u : ZMod m).val ^ 2 - 1) m < m → atMultiples m) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → atMultiples p) ∧ atMultiples 9

end BHP2Finite.Printed
